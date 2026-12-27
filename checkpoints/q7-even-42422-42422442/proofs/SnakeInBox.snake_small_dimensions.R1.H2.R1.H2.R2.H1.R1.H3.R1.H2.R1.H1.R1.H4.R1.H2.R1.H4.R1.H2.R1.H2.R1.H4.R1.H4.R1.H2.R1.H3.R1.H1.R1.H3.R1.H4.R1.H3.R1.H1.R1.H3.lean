import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1908953) (lf 1153055656166457382) (lf 57349)) (node (lf 10268876937) (lf 954870334661230632) (lf 10268876937) (lf 10268876937)) (node (lf 105015911276715) (lf 8855365009061525962828) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 7231889363602151653384) (lf 2056413) (lf 2056413))) (node (node (lf 40134926016521) (lf 3178765) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229502117) (lf 92368640737296) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 1004399483456716814) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 7010555458514021908492) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 837769590141796380) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 950357389050527782) (lf 14027432077) (lf 14027432077)) (node (lf 16846250155) (lf 801728704534691860) (lf 16846250155) (lf 16846250155))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273753084066) (lf 102266661453876) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 140751650029648) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 1098976176351641650) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1204359) (lf 2072701) (lf 1153019372953288752) (lf 1204359)) (node (lf 12550627475) (lf 900827140072210486) (lf 12550627475) (lf 12550627475)) (node (lf 8389042205) (lf 950356287525617672) (lf 8389042205) (lf 8389042205)) (node (lf 6241820749) (lf 8560145008904202862600) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001391241) (lf 3375385) (lf 92919001391241) (lf 92919001391241)) (node (lf 12282290311) (lf 138548129792016) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877768) (lf 950356288330924052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 9002947933666353479692) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 3359055) (lf 10671497359) (lf 10671497359)) (node (lf 16040468623) (lf 11544018974) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297862) (lf 950363986388828202) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063198040268) (lf 9002812830075578630164) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 46732801155093) (lf 94567664214032) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154611) (lf 12214599734) (lf 16443154611) (lf 16443154611)) (node (lf 729111) (lf 6493884492663606050824) (lf 729111) (lf 729111)) (node (lf 68727329300565) (lf 7010510435711887654948) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630618117) (lf 141304358985967) (lf 9002866889763781591090) (lf 4630618117)) (node (lf 8191075032088930599054) (lf 1335392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 1004380791624548364) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 6124958620587021942796) (lf 1826975) (lf 1826975))) (node (node (lf 2885902347) (lf 3309861) (lf 2885902347) (lf 2885902347)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 122607358967856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227497) (lf 1098966279539032078) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 26939175837705) (lf 3318163) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176328683662) (lf 7822230227550390878248) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395977) (lf 950367285326413872) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 1044925284241702948) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087250813060) (lf 107214463729692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503480342) (lf 116561655005256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827015) (lf 1152999579059339272) (lf 1827015) (lf 1827015)) (node (lf 16443547829) (lf 9002812838871671652388) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 1153052359644790852) (lf 1006706695)) (node (lf 1351843) (lf 1135017070347386952) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 950373879980359692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 855771899526365196) (lf 1925349) (lf 1925349))) (node (node (lf 81000833945388945089052676) (lf 3309873) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 9298113859841822457880) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1004393987374891044) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 9002812826777043746830) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520417976457) (lf 3309929) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 12081004596) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1071972721737187378) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 936842191719497770) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 878300893987373086) (lf 12282159239) (lf 12282159239)) (node (lf 12282405017) (lf 14227865684) (lf 12282405017) (lf 12282405017)) (node (lf 14564368537) (lf 140748226887688) (lf 14564368537) (lf 14564368537)) (node (lf 17114783975) (lf 1153055656032239652) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 90119) (lf 8389615675) (lf 1153018273038991402) (lf 90119)) (node (lf 14563942553) (lf 112163273670732) (lf 14563942553) (lf 14563942553)) (node (lf 138001528610987) (lf 1004379691844468744) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 6567833598545164107784) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 8855193839290336739344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 1004410478573158414) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 8781442889593360089100) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 3260741) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686285) (lf 13690830876) (lf 11879686285) (lf 11879686285)) (node (lf 8117504253868195217548) (lf 1004410480183771174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980467917) (lf 1098966279941685268) (lf 16980467917) (lf 16980467917))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1099005866588143720) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255348851) (lf 936856485370658884) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 1335435) (lf 17249050875) (lf 7674728336952530599984) (lf 1335435)) (node (lf 1302559) (lf 12483584058) (lf 1302559) (lf 1302559)) (node (lf 173731159113756) (lf 1004407179635572744) (lf 173731159113756) (lf 173731159113756)) (node (lf 8389369885) (lf 9002893888271801679880) (lf 8389369885) (lf 8389369885))) (node (node (lf 6198790635083801870468) (lf 3375389) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 8855337954478412857360) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1004410478975811604) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1153055654421626892) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706443) (lf 3539279) (lf 13892706443) (lf 13892706443)) (node (lf 12819193999) (lf 109961766567966) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 1004417077522071594) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135035764260307116) (lf 8781587009179482718228) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 83418980840616371656237060) (lf 107213927677976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148056213) (lf 9298113876334496874550) (lf 12148056213) (lf 12148056213)) (node (lf 974919) (lf 8559919828922833928200) (lf 974919) (lf 974919)) (node (lf 13724904574675183108148) (lf 8560054952304818077732) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9463472261) (lf 141304358887615) (lf 1153055656971763762) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 16107044931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019321196298398) (lf 122606285062156) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457348688) (lf 7674485122781442850828) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3227943) (lf 11476770955) (lf 11476770955)) (node (lf 15637749927) (lf 7822230218754297856024) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443753096) (lf 116011631378500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 7231862345302922264590) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389073414974177288) (lf 3473761) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 167133284016168) (lf 102265856147496) (lf 167133284016168) (lf 167133284016168)) (node (lf 53331750395921) (lf 1044931877553201200) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 765703206855852070) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691192343) (lf 286748) (lf 3691192343) (lf 3691192343)) (node (lf 16577388723) (lf 139651399532616) (lf 16577388723) (lf 16577388723)) (node (lf 1630359) (lf 1153002877594271752) (lf 1630359) (lf 1630359)) (node (lf 134705544077493) (lf 1153025969217847332) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10134560903) (lf 3227907) (lf 1153055658985029712) (lf 10134560903)) (node (lf 1351717) (lf 116561319559252) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1071972719187050508) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1098966279404814348) (lf 1925351) (lf 1925351))) (node (node (lf 9887797112474236461060) (lf 3227955) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10994736881380117200906) (lf 11274616860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249052440094493458500) (lf 950357388916310052) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15638012073) (lf 7674728318260832927758) (lf 15638012073) (lf 15638012073))) (node (node (lf 114909770817677) (lf 3285391) (lf 114909770817677) (lf 114909770817677)) (node (lf 92487031319406406334308386) (lf 12483657786) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1080978823360118984) (lf 1004410481794383934) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1657386792259289136) (lf 801737501433020464) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10330573011789929414664) (lf 10940039198) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499289) (lf 16107044960) (lf 1499289) (lf 1499289)) (node (lf 761931) (lf 7010501413119470108680) (lf 761931) (lf 761931)) (node (lf 16577896681) (lf 7674638259462424887334) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 548883) (lf 16980599019) (lf 8560172049193664806954) (lf 548883)) (node (lf 1946378259) (lf 12080021539) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998078634) (lf 116009215262728) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056395) (lf 8560081958509419560968) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3326223) (lf 110510650499207) (lf 110510650499207)) (node (lf 10847144912192706764834) (lf 100065222246416) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1646665) (lf 1044957718626762766) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7674701295563557027852) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593089371192508422) (lf 3408201) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819243179) (lf 16107044892) (lf 12819243179) (lf 12819243179)) (node (lf 43435743043599) (lf 1044957720237375526) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175112365) (lf 7231862348601457147924) (lf 16175112365) (lf 16175112365))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 138550545711156) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 140753461166163) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 1098992669026058320) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609606975708) (lf 1153029268558086192) (lf 7158066364012550996100)) (node (lf 10551960982613777367054) (lf 1080971125435793466) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 936823495659749384) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297895628) (lf 1153035862943596552) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 7379454317793767399558) (lf 3440927) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26940786663433) (lf 927820694518611984) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 1098994317488193556) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 738678309348737038) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600770206283894702214) (lf 3473749) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583335) (lf 10603986974) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434573) (lf 1071979318270083114) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574823) (lf 1153055654958497812) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235077) (lf 900827138058944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 116560715481146) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777875) (lf 6124958618387998687240) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 7231916400593078714404) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 8560226103384309628990) (lf 10000375941)) (node (lf 10805821592) (lf 16912449603) (lf 10805821592) (lf 10805821592)) (node (lf 1614019) (lf 1004396184787566604) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 6051198665889813790732) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3195179) (lf 13624270987) (lf 13624270987)) (node (lf 128104984289445) (lf 109961363914776) (lf 128104984289445) (lf 128104984289445)) (node (lf 99740291179273090748661770) (lf 127558315409512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404873) (lf 7674611224670521081870) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724190736521) (lf 3162467) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 113260972589096) (lf 11879686289) (lf 11879686289)) (node (lf 62127843385361) (lf 1098994319367241776) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 936839992696242214) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 109964249595932) (lf 10268893331) (lf 10268893331)) (node (lf 12282290327) (lf 131955086458956) (lf 12282290327) (lf 12282290327)) (node (lf 6510288981) (lf 792721504474628104) (lf 6510288981) (lf 6510288981)) (node (lf 8523800631) (lf 1153029267752779812) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 1153055660998295662) (lf 11208351879)) (node (lf 10773348927599102173218) (lf 139651063988320) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377247941) (lf 140751649472524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 7231862344203410636812) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3408183) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772000427) (lf 98967589650460) (lf 15772000427) (lf 15772000427)) (node (lf 12249052438445024641036) (lf 950373881590972452) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7181262891) (lf 8781587005880947834894) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844690577) (lf 3457393) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816485367955) (lf 14228488276) (lf 102816485367955) (lf 102816485367955)) (node (lf 1080978823225868432) (lf 1044957721847988286) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175194289) (lf 1044931881311469616) (lf 16175194289) (lf 16175194289))) (node (node (lf 1261056275853246472) (lf 954870333990141982) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1384601) (lf 139654083887216) (lf 1384601) (lf 1384601)) (node (lf 679963) (lf 8781388844198808289288) (lf 679963) (lf 679963)) (node (lf 2023657) (lf 8560145025396877279270) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1204357) (lf 17114816699) (lf 1153052357899960362) (lf 1204357)) (node (lf 3959676955) (lf 1080971125033140276) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 950350789967396872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 7674647250169005228040) (lf 6510321749) (lf 6510321749))) (node (node (lf 92918464454789) (lf 3178773) (lf 92918464454789) (lf 92918464454789)) (node (lf 12282306727) (lf 113259361976336) (lf 12282306727) (lf 12282306727)) (node (lf 57729259970569) (lf 950349691261059092) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9002893890470824935436) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 3342667) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879637135) (lf 138546787385372) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 140751649685542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980418765) (lf 1153014973027663892) (lf 16980418765) (lf 16980418765))) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (node (lf 7852171285) (lf 109963377180726) (lf 7852171285) (lf 7852171285)) (node (lf 9003002017000365523092) (lf 140753864745076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 140753058922600) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 14093884496544365527102) (lf 9003056039848619868208) (lf 2483101701)) (node (lf 105014166282395) (lf 13691805772) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866551) (lf 1071979315988381704) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 1153052355618258952) (lf 1040479) (lf 1040479))) (node (node (lf 1812045835) (lf 3178789) (lf 1812045835) (lf 1812045835)) (node (lf 57727649128485) (lf 927825091356753944) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 122606687879206) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 855771899660582926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 3359067) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176731369638) (lf 9371900839435329765406) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523123217) (lf 950357389721616432) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584177088541573222) (lf 801730904363253796) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 954846693886673028) (lf 107212987154460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 139650460008506) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777815) (lf 7674485120582419595272) (lf 1777815) (lf 1777815)) (node (lf 16980549861) (lf 9002803831672416895012) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221666949) (lf 141304359002353) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 950363984375562252) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 747685508469276684) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (node (lf 11879653513) (lf 10201333784) (lf 11879653513) (lf 11879653513)) (node (lf 15772278987) (lf 17181179987) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 7674638246268285353998) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015049) (lf 3342691) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686353) (lf 138549740404776) (lf 16174686353) (lf 16174686353)) (node (lf 114912858316945) (lf 950367285460631602) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 140748629737510) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 131954482479132) (lf 10671546515) (lf 10671546515)) (node (lf 135801968418983) (lf 13825212494) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 936836692550746120) (lf 6510288921) (lf 6510288921)) (node (lf 2023655) (lf 1153035864822644772) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 756683904920027152) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 950349690858405902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1153012773467504652) (lf 1990819) (lf 1990819))) (node (node (lf 918813498284261508) (lf 3178813) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15772115115) (lf 131952938975260) (lf 15772115115) (lf 15772115115)) (node (lf 13758980237) (lf 1099000915631702052) (lf 13758980237) (lf 13758980237)) (node (lf 1925291) (lf 1153049057485979662) (lf 1925291) (lf 1925291))) (node (node (lf 7674638256168252850316) (lf 3277173) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 17047060606) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 140751649931332) (lf 1728707) (lf 1728707)) (node (lf 16175145137) (lf 855781796473192498) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805780631) (lf 1144021518340046878) (lf 10805780631) (lf 10805780631)) (node (lf 4228341803) (lf 8855355999663247949896) (lf 4228341803) (lf 4228341803)) (node (lf 104576584825608356753915930) (lf 7010510420318724866056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007257) (lf 9003056034351061729318) (lf 2007257) (lf 2007257)))))) (node (node (node (node (node (lf 90117) (lf 1153056760913527000) (lf 7674638261661448142890) (lf 90117)) (node (lf 14563877013) (lf 107214598930486) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 1080976068271931468) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 7674611221371986198536) (lf 1810587) (lf 1810587))) (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 7527028265980833103888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893181639) (lf 950357387439915022) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 7231916387398939181068) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 11611234469) (lf 12214255644) (lf 11611234469) (lf 11611234469)) (node (lf 14832738501) (lf 950363986120392742) (lf 14832738501) (lf 14832738501)) (node (lf 15772246187) (lf 936836693356052500) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 8929043885775664726162) (lf 837768493180338228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 140752455336016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419117745) (lf 936853186835775550) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1335431) (lf 8389615733) (lf 7674701315354766327856) (lf 1335431)) (node (lf 12550627467) (lf 954870335600754742) (lf 12550627467) (lf 12550627467)) (node (lf 173726729928732) (lf 1004399483054063624) (lf 173726729928732) (lf 173726729928732)) (node (lf 6241820701) (lf 1153025967338799112) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187435657) (lf 3408153) (lf 110511187435657) (lf 110511187435657)) (node (lf 15503646887) (lf 139647641436176) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485861384) (lf 1004399483859370004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 1153035863212032012) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 3408207) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819194023) (lf 98966650126366) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 950367284923760682) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063198040236) (lf 1153019371074240532) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 46732801187861) (lf 10939924496) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 7010393326728413020168) (lf 680007) (lf 680007)) (node (lf 68727329169461) (lf 7674593222366639472676) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483200005) (lf 141304358985919) (lf 1153025970157371442) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 1597536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 950340894631034892) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 6272532573176966791180) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033517067) (lf 3326245) (lf 5033517067) (lf 5033517067)) (node (lf 128104447402149) (lf 11543969816) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 116010423418930) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 140748226936846) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3375457) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 6863008542915004121128) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1004410480854859824) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1071946882005975076) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 100066497314844) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 13422559304) (lf 12819292339) (lf 12819292339)) (node (lf 2023647) (lf 720657313366704136) (lf 2023647) (lf 2023647)) (node (lf 16443416757) (lf 1153019372147982372) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 9003056057440805912656) (lf 2617319431)) (node (lf 1368227) (lf 927853686511222860) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1004417075508805644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 936836692819181580) (lf 1990885) (lf 1990885))) (node (node (lf 9887797105876965343236) (lf 3326257) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1342104577679573002) (lf 94568603435036) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 42336231399437) (lf 950352990869733412) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145161) (lf 7674701296663068655630) (lf 16175145161) (lf 16175145161))) (node (node (lf 97316510998665) (lf 3342697) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284441139) (lf 837769597792239670) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724066449) (lf 1099000916571226162) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657386792662138960) (lf 1044928582776586282) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499317) (lf 131955623329876) (lf 1499317) (lf 1499317)) (node (lf 1777865) (lf 6125057697579801018376) (lf 1777865) (lf 1777865)) (node (lf 17114783927) (lf 8560054953404329705510) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 155655) (lf 8523833403) (lf 1153019372550635562) (lf 155655)) (node (lf 7969714099905612644488) (lf 116561320181844) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 1004380791356112904) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 7010555456314998652936) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3326221) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 810742500590780432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 936826793389326350) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 9002803818478277361676) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794827) (lf 3293509) (lf 43432789794827) (lf 43432789794827)) (node (lf 11611185293) (lf 13825064988) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 950373881725190182) (lf 1695823) (lf 1695823)) (node (lf 16980467885) (lf 140748226986004) (lf 16980467885) (lf 16980467885))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 116560312827956) (lf 3557187621) (lf 3557187621)) (node (lf 121510330671253) (lf 1099005867393450088) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 140750643003460) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597579) (lf 16980599029) (lf 8560172052492199690288) (lf 1597579)) (node (lf 10551960965571011592206) (lf 12482797626) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 950367282642059272) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 8560226073697495678984) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 7600977371862391160848) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 1044951121959649300) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 720657313769357326) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 3375445) (lf 10671480967) (lf 10671480967)) (node (lf 16040583339) (lf 112160789856286) (lf 16040583339) (lf 16040583339)) (node (lf 1712209) (lf 1044951123436044330) (lf 1712209) (lf 1712209)) (node (lf 1135039062795190444) (lf 1153035863748902932) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 99516071190675) (lf 878301993096364056) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443154597) (lf 109963645616186) (lf 16443154597) (lf 16443154597)) (node (lf 581655) (lf 1152998479547695112) (lf 581655) (lf 581655)) (node (lf 112434676543674628493180980) (lf 1153014974101405732) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 10000343173) (lf 140204578889919) (lf 7674728344649111994430) (lf 10000343173)) (node (lf 88521357598865) (lf 16107724912) (lf 88521357598865) (lf 88521357598865)) (node (lf 1597507) (lf 950350790235832332) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 8559928838321111941132) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624254603) (lf 3260711) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 100065759117336) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 116012436684880) (lf 1663051) (lf 1663051)) (node (lf 13282160193960348811304) (lf 7674584203072756809742) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10035389090457605750796) (lf 3490145) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369155862660448272) (lf 9371783751342576058408) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843418129) (lf 1044951123838697520) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 792724804620124198) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080563219) (lf 1335324) (lf 2080563219) (lf 2080563219)) (node (lf 12819292327) (lf 113263388508236) (lf 12819292327) (lf 12819292327)) (node (lf 2023575) (lf 738678308946083848) (lf 2023575) (lf 2023575)) (node (lf 9298262528114529304756) (lf 7674728330355460833316) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 9003083092232709718120) (lf 11208302727)) (node (lf 55528894308389) (lf 1080980471888609364) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713432342661) (lf 1071979316256817164) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 140748226920460) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3277107) (lf 95117487743115) (lf 95117487743115)) (node (lf 10994736881380117200906) (lf 918826688060915740) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344237589254090412032012) (lf 1004400584444756004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 8560172033800502018062) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97317584773257) (lf 3342703) (lf 97317584773257) (lf 97317584773257)) (node (lf 92487031319405306755432466) (lf 13423181896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 941365585509941392) (lf 950373883335802942) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16175194345) (lf 855780696961564720) (lf 16175194345) (lf 16175194345))) (node (node (lf 1261056275853262868) (lf 13087522846) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12148088985) (lf 16912449632) (lf 12148088985) (lf 12148088985)) (node (lf 1007709) (lf 7231862342004387381256) (lf 1007709) (lf 1007709)) (node (lf 2023669) (lf 8560081975002093977638) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980598971) (lf 1153029268155433002) (lf 77978150488493595035746308)) (node (lf 1946378251) (lf 12080930868) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078618) (lf 122606285029384) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1663131) (lf 8781442887394336833544) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3375377) (lf 110511187370119) (lf 110511187370119)) (node (lf 10847144904496058220550) (lf 102264245534736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 1071979316391034894) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 1153025967607234572) (lf 2007269) (lf 2007269))) (node (node (lf 9961593097067773902854) (lf 3424585) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879669903) (lf 16912449564) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 1071972720931880998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517069) (lf 8560027921910960783380) (lf 16980517069) (lf 16980517069))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 139650057355316) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 140753461993582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846348531) (lf 140751448309840) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 1089541) (lf 2089087) (lf 8560226095687728234544) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 13423108168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 1004417075240370184) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 8781695088973470040072) (lf 1826911) (lf 1826911))) (node (node (lf 7379454317793767399556) (lf 3473695) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727649128487) (lf 8855364976076177129488) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 140751649538068) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 765699907113009166) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 16040386703) (lf 131951999451166) (lf 16040386703) (lf 16040386703)) (node (lf 44535523155985) (lf 1098994318964588586) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574799) (lf 747687708834709540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136316053) (lf 918841536568459288) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 12483035194) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 6493893499862860808200) (lf 1827033) (lf 1827033)) (node (lf 16443662517) (lf 7674638258362913259556) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 9445881518900173848766) (lf 1153035866567475262) (lf 11074117765)) (node (lf 10805821584) (lf 16913031292) (lf 10805821584) (lf 10805821584)) (node (lf 1630403) (lf 950356287794053132) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 7231790286609372577804) (lf 827459) (lf 827459))) (node (node (lf 11476885643) (lf 3244331) (lf 11476885643) (lf 11476885643)) (node (lf 11342749833) (lf 112160387203096) (lf 11342749833) (lf 11342749833)) (node (lf 13893214411) (lf 130856850292846) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 8560054940210190172174) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88520417992845) (lf 3195235) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174686381) (lf 116559507521576) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192721) (lf 1099000916437008432) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 1044926383753330726) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 116559171977244) (lf 10671562903) (lf 10671562903)) (node (lf 16577388711) (lf 138552156323916) (lf 16577388711) (lf 16577388711)) (node (lf 5973385289) (lf 801728703729385480) (lf 5973385289) (lf 5973385289)) (node (lf 7986798647) (lf 8560226089090658467876) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 10773348921001831055364) (lf 1135039060579942512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 140752454778892) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 7674584201973245181964) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431499) (lf 100067101294620) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094493409292) (lf 1044951123033391140) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1958123) (lf 9002947934765865107470) (lf 1958123) (lf 1958123))) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133603213615283) (lf 1409120) (lf 133603213615283) (lf 133603213615283)) (node (lf 696403) (lf 1071972722542493758) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 1071953479075741744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122774184073) (lf 1080971123556745246) (lf 84122774184073) (lf 84122774184073)) (node (lf 100067639099544) (lf 139654889193596) (lf 100067639099544) (lf 100067639099544)) (node (lf 1007691) (lf 1153011673687425032) (lf 1007691) (lf 1007691)) (node (lf 17248985321) (lf 1153029267886997542) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1335429) (lf 16846315707) (lf 1153055656434892842) (lf 1335429)) (node (lf 10671579283) (lf 1144021519816441908) (lf 10671579283) (lf 10671579283)) (node (lf 3959857181) (lf 1004393985495842824) (lf 3959857181) (lf 3959857181)) (node (lf 6510321741) (lf 1153019370268934152) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499205) (lf 3227925) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342766215) (lf 116557896908816) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874249) (lf 950350790772703252) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1153029266142167052) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3375437) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040468647) (lf 6715371534432717832222) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967751) (lf 950356289807319082) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980418733) (lf 7674638249566820237332) (lf 16980418733) (lf 16980418733))) (node (node (lf 15944596496389) (lf 1597475) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 112162400469046) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 5239505895649074839560) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 140753461575790) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 14093884494345342271550) (lf 1153049059767681072) (lf 4630585349)) (node (lf 88521357582479) (lf 13826023502) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 1098994316682887176) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 1153055654153191432) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3195173) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 954846689523630104) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 116009886548010) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 882793497424855054) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 3391835) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071953479747289230) (lf 11544100904) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192783) (lf 1004400585250062384) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 855774099891798052) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 954862087250813074) (lf 107213658325020) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578662) (lf 1135009369001033786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728711) (lf 8559928836122088685576) (lf 1728711) (lf 1728711)) (node (lf 16980549845) (lf 1153018272636338212) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221798021) (lf 17249067249) (lf 8781587035567761784900) (lf 13221798021)) (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 55530505183301) (lf 1004407179904008204) (lf 55530505183301) (lf 55530505183301)) (node (lf 876611) (lf 765699906978791436) (lf 876611) (lf 876611))) (node (node (lf 42333143932939) (lf 3178801) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637815465) (lf 131951596797976) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 17181597856) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 8560081961807954444302) (lf 16175145189) (lf 16175145189))) (node (node (lf 114908697059465) (lf 3178857) (lf 114908697059465) (lf 114908697059465)) (node (lf 132503030833297) (lf 139649252048936) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 1004410480989077554) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 792727003643379754) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 138551552344092) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 131955220676686) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 1044923083607834632) (lf 5973286937) (lf 5973286937)) (node (lf 2023607) (lf 9003056033251550101540) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 94567663894544) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 950350790370050062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 7674611223571009454092) (lf 1597603) (lf 1597603))) (node (node (lf 7527046280383705464964) (lf 3244349) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 139649520484380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432133) (lf 140751649669156) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 738678309751390228) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133602945163411) (lf 954873083708735560) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 1044949469739245648) (lf 1990867) (lf 1990867)) (node (lf 17248952529) (lf 936846589766008882) (lf 17248952529) (lf 17248952529))) (node (node (lf 10268893321) (lf 11275624488) (lf 10268893321) (lf 10268893321)) (node (lf 4228341787) (lf 927851480844189768) (lf 4228341787) (lf 4228341787)) (node (lf 1827037) (lf 7674593206973476683784) (lf 1827037) (lf 1827037)) (node (lf 17248887001) (lf 1153049059096592422) (lf 17248887001) (lf 17248887001)))))) (node (node (node (node (node (lf 155653) (lf 2056315) (lf 8560081977201117233194) (lf 155653)) (node (lf 10805780617) (lf 1409187) (lf 10805780617) (lf 10805780617)) (node (lf 138001528610995) (lf 1080977167783559246) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827019) (lf 8560054936911655288840) (lf 1827019) (lf 1827019))) (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 7600815242275805528080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503794375) (lf 950363984509779982) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 7674638245168773726220) (lf 7047258149) (lf 7047258149))) (node (node (lf 17043571204107) (lf 3178821) (lf 17043571204107) (lf 17043571204107)) (node (lf 11611234445) (lf 12482723868) (lf 11611234445) (lf 11611234445)) (node (lf 13758931085) (lf 1004407181648838694) (lf 13758931085) (lf 13758931085)) (node (lf 16980517099) (lf 1044923084413141012) (lf 16980517099) (lf 16980517099))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 109963242962996) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762089264516544363790356) (lf 1071984268823871592) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 1044939577892864062) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1597575) (lf 8389566557) (lf 8560145030894435418160) (lf 1597575)) (node (lf 1946329101) (lf 1135014320695902262) (lf 1946329101) (lf 1946329101)) (node (lf 173731159162932) (lf 950357387037261832) (lf 173731159162932) (lf 173731159162932)) (node (lf 8389369933) (lf 7674728314962298044424) (lf 8389369933) (lf 8389369933))) (node (node (lf 110512261177481) (lf 3424537) (lf 110512261177481) (lf 110512261177481)) (node (lf 15503515783) (lf 7527172381168909221904) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 950357387842568212) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 1153049057351761932) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892722831) (lf 3457359) (lf 13892722831) (lf 13892722831)) (node (lf 11476983951) (lf 100066161770526) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 1004410480452206634) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080992568731861164) (lf 1153029266679037972) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 83417800140907063963435012) (lf 13087408144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 138550679928886) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 7231754255613330292744) (lf 679959) (lf 679959)) (node (lf 64328208916533) (lf 8560036937906308562980) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 4630683653) (lf 141304358953199) (lf 8560172053591711318066) (lf 4630683653)) (node (lf 8191210140627843104910) (lf 16107044899) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 1004384090159480844) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 6493893502061884063756) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3162407) (lf 9597722763) (lf 9597722763)) (node (lf 11879653543) (lf 954857689203769368) (lf 11879653543) (lf 11879653543)) (node (lf 8560262138234951729288) (lf 122607493185586) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040680) (lf 6125057700878335901710) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44533509398541) (lf 3408225) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695639569) (lf 100066832859176) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535388905489) (lf 936845485086998576) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 1098968479770247204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 107214597963804) (lf 2080579607) (lf 2080579607)) (node (lf 12282388647) (lf 131954818023496) (lf 12282388647) (lf 12282388647)) (node (lf 1826967) (lf 6493920521460625080328) (lf 1826967) (lf 1826967)) (node (lf 139104664461525) (lf 8560145024297365651492) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 1153049061915164752) (lf 2617368583)) (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1044951121422778380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1044923083876270092) (lf 1876163) (lf 1876163))) (node (node (lf 9887797112474236461066) (lf 3162419) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1342130966965346338) (lf 10603446300) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388872717) (lf 950356289404665892) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145129) (lf 8560145012202737745934) (lf 16175145129) (lf 16175145129))) (node (node (lf 114908697043081) (lf 3162479) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225610018867) (lf 12215222326) (lf 63225610018867) (lf 63225610018867)) (node (lf 132505178579089) (lf 140751649783858) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792661942320) (lf 1071950180540858410) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1253401) (lf 878301993499017246) (lf 1253401) (lf 1253401)) (node (lf 12282306713) (lf 138552693194836) (lf 12282306713) (lf 12282306713)) (node (lf 14564270233) (lf 6272631650169745866760) (lf 14564270233) (lf 14564270233)) (node (lf 16577781943) (lf 1153014974235623462) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548871) (lf 17114833147) (lf 1153025969620500522) (lf 548871)) (node (lf 1269787) (lf 131954482970736) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 950340894362599432) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3162383) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 11543904272) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 1004417075643023374) (lf 15503777927) (lf 15503777927)) (node (lf 1908965) (lf 1153018271025725452) (lf 1908965) (lf 1908965))) (node (node (lf 43432789794823) (lf 3342661) (lf 43432789794823) (lf 43432789794823)) (node (lf 792728653582860428) (lf 14227767324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028331806735) (lf 1004417077253636134) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772262573) (lf 6493992585651732906004) (lf 15772262573) (lf 15772262573))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 12080382004) (lf 3557187605) (lf 3557187605)) (node (lf 134705007206549) (lf 140753059340392) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 1044949473497514064) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335443) (lf 17249050869) (lf 8781532981377116962864) (lf 1335443)) (node (lf 10551960982613777399830) (lf 13087752250) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 936823494854443016) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353237) (lf 8781587002582412951560) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454313395251101828) (lf 3359007) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 918813495263854608) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 1044957719029415956) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7674512145478718750734) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706439) (lf 3391829) (lf 13892706439) (lf 13892706439)) (node (lf 16040419471) (lf 113260301500446) (lf 16040419471) (lf 16040419471)) (node (lf 44535523156041) (lf 1044957720505810986) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 9003056024455457079316) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 10939990040) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443154581) (lf 112162668904506) (lf 16443154581) (lf 16443154581)) (node (lf 974871) (lf 720654014831771656) (lf 974871) (lf 974871)) (node (lf 13724936101521842143284) (lf 6567833613938326896676) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11074084997) (lf 9445881521099734106334) (lf 8560172060188781084734) (lf 11074084997)) (node (lf 88521290481808) (lf 16912449571) (lf 88521290481808) (lf 88521290481808)) (node (lf 565315) (lf 1004393985764278284) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8781289767206029213708) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 3309863) (lf 10403045515) (lf 10403045515)) (node (lf 11879653541) (lf 102264782405656) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 122609506451536) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960214593576) (lf 8781388847497343172622) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10035389090457605750792) (lf 3514795) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 167133284016144) (lf 109962437656616) (lf 167133284016144) (lf 167133284016144)) (node (lf 62128917192777) (lf 1044957720908464176) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 801732003874881574) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691175955) (lf 548892) (lf 3691175955) (lf 3691175955)) (node (lf 12819292311) (lf 116561923440716) (lf 12819292311) (lf 12819292311)) (node (lf 9076798002143725928598) (lf 747685508200841224) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 8560172045895129923620) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 1153052362060709992) (lf 13355786375)) (node (lf 55528088969221) (lf 1144030866671910996) (lf 55528088969221) (lf 55528088969221)) (node (lf 125908377215173) (lf 1098994316951322636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 6125057699778824273932) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 3309875) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550774955) (lf 954855485616750620) (lf 12550774955) (lf 12550774955)) (node (lf 12248998395249496195084) (lf 950363985986175012) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1925227) (lf 8781532962685419290638) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 3375473) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816619602099) (lf 13691617356) (lf 102816619602099) (lf 102816619602099)) (node (lf 1080978823360118928) (lf 1004417078864248894) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248952559) (lf 882802294725836848) (lf 17248952559) (lf 17248952559))) (node (node (lf 10330573011789929414664) (lf 900827138461597726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482921) (lf 17046683744) (lf 1482921) (lf 1482921)) (node (lf 761883) (lf 7674584199774221926408) (lf 761883) (lf 761883)) (node (lf 17249001705) (lf 9002803832771928522790) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1106053) (lf 17114816755) (lf 8560226092389193351210) (lf 1106053)) (node (lf 3959660571) (lf 12080144436) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 950349690455752712) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056347) (lf 9002803816279254106120) (lf 2056347) (lf 2056347))) (node (node (lf 110512261111943) (lf 3522833) (lf 110512261111943) (lf 110512261111943)) (node (lf 88859811120682653817520134) (lf 109960827043856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 116009215361044) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876165) (lf 7674728317161321299980) (lf 1876165) (lf 1876165))) (node (node (lf 87420906365067) (lf 3457353) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040468651) (lf 17046683676) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 1071979318001647654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980517037) (lf 9002749779680795328532) (lf 16980517037) (lf 16980517037))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 1135006070466150452) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 140753462091886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 1071984265401319528) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 14093884496544902529118) (lf 9002947953457562779696) (lf 872488965)) (node (lf 88521357615255) (lf 13423370312) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325111) (lf 1044951121154342920) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 9003056017858387312648) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3490079) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 1080943082923098128) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 116009483894820) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 792721504877281294) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 3424599) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583311) (lf 138549069316126) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412361) (lf 1099000916034355242) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 765702107344224292) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283269) (lf 1080971123154092056) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 131953878499386) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 7010402333927667777544) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 8560081973902582349860) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 9408965512754617893054) (lf 1153049060707205182) (lf 13221601413)) (node (lf 88521290481808) (lf 17046986878) (lf 88521290481808) (lf 88521290481808)) (node (lf 1663171) (lf 1004399483322499084) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1153002877862707212) (lf 876647) (lf 876647))) (node (node (lf 13624500363) (lf 3260715) (lf 13624500363) (lf 13624500363)) (node (lf 15637749925) (lf 113259898847256) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 134154579869812) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 7010555459613533536270) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059469) (lf 3228003) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879653521) (lf 11275075624) (lf 11879653521) (lf 11879653521)) (node (lf 114912858317001) (lf 140752455073840) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 1071947981517602854) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893319) (lf 116561319460892) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 139651667968076) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 855771899257929736) (lf 5973385241) (lf 5973385241)) (node (lf 2023667) (lf 8781587017975575740452) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 950340894765252622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 8560027917512914272268) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 3506487) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 1409052) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432139) (lf 1044957720103157796) (lf 14027432139) (lf 14027432139)) (node (lf 2056427) (lf 1153035863346249742) (lf 2056427) (lf 2056427))) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133602810945683) (lf 16107536496) (lf 133602810945683) (lf 133602810945683)) (node (lf 679955) (lf 1044951125180874820) (lf 679955) (lf 679955)) (node (lf 17248952553) (lf 1098975076840013872) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893333) (lf 1134996726899245086) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 7600977402648716738632) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 6272640657369000624136) (lf 614427) (lf 614427)) (node (lf 2105589) (lf 8560226090190170095654) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 1597573) (lf 16846250171) (lf 7674647272159237783600) (lf 1597573)) (node (lf 10671579275) (lf 12215148598) (lf 10671579275) (lf 10671579275)) (node (lf 8389091381) (lf 950352988990685192) (lf 8389091381) (lf 8389091381)) (node (lf 8389402717) (lf 7231979435594699227144) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370117) (lf 3277077) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503532199) (lf 9664462864) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485877828) (lf 950352989795991572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8560226075896518934540) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (node (lf 12819243151) (lf 6862945487022662680606) (lf 12819243151) (lf 12819243151)) (node (lf 114912858267791) (lf 1004399485335765034) (lf 114912858267791) (lf 114912858267791)) (node (lf 15369609389) (lf 8560081965106489327636) (lf 15369609389) (lf 15369609389))) (node (node (lf 29139004497941) (lf 89619861569552) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170917) (lf 113261912113206) (lf 12148170917) (lf 12148170917)) (node (lf 729159) (lf 720652915320127496) (lf 729159) (lf 729159)) (node (lf 68727329415253) (lf 6272640672762163413028) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 115457101795695841518534718) (lf 1153052358302613552) (lf 1409392645)) (node (lf 105014166282391) (lf 14228414548) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325179) (lf 1099000913752653832) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 720654015100207116) (lf 1827023) (lf 1827023))) (node (node (lf 5033271307) (lf 3227941) (lf 5033271307) (lf 5033271307)) (node (lf 57727649128457) (lf 1143997876691763224) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 122606956314666) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243913) (lf 936836692953399310) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 44531361898505) (lf 3473755) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176731369614) (lf 954857690277511208) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412305) (lf 950363986791481392) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573198) (lf 882795697656070180) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7822230218758660702340) (lf 11544059932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 112163608428616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023635) (lf 8781289765007005958152) (lf 2023635) (lf 2023635)) (node (lf 16980549813) (lf 7010564478907416199204) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7231862348606289805445) (lf 17249050865) (lf 1153035866970128452) (lf 7231862348606289805445)) (node (lf 352291) (lf 954873085252239432) (lf 352291) (lf 352291)) (node (lf 55531042054213) (lf 950367282910494732) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 792721504743063564) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3211569) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637749897) (lf 138548666662936) (lf 15637749897) (lf 15637749897)) (node (lf 15772246155) (lf 17181696160) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 1153018271159943182) (lf 15638241481) (lf 15638241481))) (node (node (lf 97317584773263) (lf 3211625) (lf 97317584773263) (lf 97317584773263)) (node (lf 132503030800529) (lf 918826689403387944) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858284177) (lf 950373882530496562) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 801734202898137130) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546503) (lf 139651063988252) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 138552290541646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1071944681372106760) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 1153049058962374692) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 22541666230281) (lf 3260681) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692598437) (lf 9663905808) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 1004393985898496014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 8560054939110678544396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891648401546) (lf 3277117) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390292621) (lf 837768490630152220) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 950352991003951142) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 747685509006147604) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133603213598867) (lf 100067638165556) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 1044949469739343952) (lf 1728659) (lf 1728659)) (node (lf 17248952497) (lf 1044932980823097394) (lf 17248952497) (lf 17248952497))) (node (node (lf 88520954912905) (lf 13087604776) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840811) (lf 1080973869248675912) (lf 3959840811) (lf 3959840811)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643)) (node (lf 2105577) (lf 9003083055948826001446) (lf 2105577) (lf 2105577)))))) (node (node (node (node (node (lf 548869) (lf 8523849851) (lf 9002803834970951778346) (lf 548869)) (node (lf 119307817394313) (lf 1597612) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 950336496316022792) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 1153014972222357512) (lf 2056415) (lf 2056415))) (node (node (lf 79791760533807327459983364) (lf 3260685) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 756683908678221840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 1004407180038225934) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 8560081960708442816524) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204103) (lf 3227973) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879686309) (lf 13422362652) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 950367284655325222) (lf 14832738445) (lf 14832738445)) (node (lf 16175161517) (lf 1071944682177413140) (lf 16175161517) (lf 16175161517))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929061901273685835922) (lf 112162266251316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 1071984269629177960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 140750240350270) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204363) (lf 1711436586065756252) (lf 1153025970023153712) (lf 1204363)) (node (lf 10478164980977407000588) (lf 12482723875) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1423205655862738972) (lf 950363984107126792) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3522841) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 900799096754339856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 950363984912433172) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1153052355886694412) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 3490127) (lf 10671480971) (lf 10671480971)) (node (lf 16040419495) (lf 102265185058846) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 950373881993625642) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063197843628) (lf 8560226080294565445652) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 83418980840616371454885892) (lf 107212584484888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 139650191573046) (lf 134702322573461) (lf 134702322573461)) (node (lf 778311) (lf 7674476113383164837896) (lf 778311) (lf 778311)) (node (lf 13724936101522781798452) (lf 1153012775078117412) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4630814725) (lf 141304358953151) (lf 9003056040948131495986) (lf 4630814725)) (node (lf 8191210140627843072142) (lf 16107462768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 116009215295500) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 7010402336126691033100) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10403029131) (lf 3211559) (lf 10403029131) (lf 10403029131)) (node (lf 11342766217) (lf 98966247473176) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443769480) (lf 122608298491966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 6493992582353198022670) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44533509398537) (lf 3440993) (lf 44533509398537) (lf 44533509398537)) (node (lf 167129056083984) (lf 9371765736944066543656) (lf 167129056083984) (lf 167129056083984)) (node (lf 62128917192781) (lf 950373882396278832) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 140748495519780) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910023) (lf 107214866432028) (lf 1677910023) (lf 1677910023)) (node (lf 12282388631) (lf 138551887888456) (lf 12282388631) (lf 12282388631)) (node (lf 2023623) (lf 7674512142180183867400) (lf 2023623) (lf 2023623)) (node (lf 139104664330421) (lf 9002866882067200196644) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 1153052360450097232) (lf 9597689991)) (node (lf 1466531) (lf 1144026468625399884) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 1044957718492545036) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1071944681640542220) (lf 1876131) (lf 1876131))) (node (node (lf 9887797112474035109892) (lf 3195187) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1342130965958639626) (lf 810740295393411100) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 51132458639373) (lf 1004399484933111844) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789159081) (lf 1153025967741452302) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97317584773261) (lf 3211631) (lf 97317584773261) (lf 97317584773261)) (node (lf 92484965266054652776169490) (lf 954863188104085558) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132505178546321) (lf 140752455090226) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488242360368) (lf 140748898172970) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1261021641035644936) (lf 878304192522305566) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499305) (lf 139652204838996) (lf 1499305) (lf 1499305)) (node (lf 1777817) (lf 6493992579054663139336) (lf 1777817) (lf 1777817)) (node (lf 17249001717) (lf 7010555472807673069606) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 155659) (lf 16980599027) (lf 7674728333653995716650) (lf 155659)) (node (lf 2080612379) (lf 139651064365182) (lf 2080612379) (lf 2080612379)) (node (lf 855786745484361882) (lf 1004384089891045384) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728667) (lf 7674638242969750470664) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454791) (lf 3293455) (lf 92918464454791) (lf 92918464454791)) (node (lf 10846928731713944436742) (lf 98965710602256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 1044951121556996110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1153019370537369612) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961376916589078724614) (lf 3375433) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879669927) (lf 786460) (lf 11879669927) (lf 11879669927)) (node (lf 61028197556295) (lf 1044951123167608870) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517093) (lf 6567779561946705330196) (lf 16980517093) (lf 16980517093))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 7852171315) (lf 131953475846196) (lf 7852171315) (lf 7852171315)) (node (lf 134704470204565) (lf 140753059438696) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 1071971071261786192) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1597587) (lf 17249050845) (lf 9002893910262034235440) (lf 1597587)) (node (lf 10551960982613777399822) (lf 918841538850160698) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 950373879711924232) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 9002947931467330224136) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454317793297612932) (lf 3408159) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 8855355968876922372112) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013061) (lf 1071972719723921428) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 9002677718788222386190) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892837519) (lf 3424597) (lf 13892837519) (lf 13892837519)) (node (lf 12819161231) (lf 116558836432926) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 1071972721200316458) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574827) (lf 1153052356423565332) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 113262180548666) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 6051171642093026263048) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549875) (lf 7010555471708161441828) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221568645) (lf 9445881521099733975230) (lf 1153029269497610302) (lf 13221568645)) (node (lf 88521290481808) (lf 16912769148) (lf 88521290481808) (lf 88521290481808)) (node (lf 614467) (lf 950352989259120652) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1152999579327774732) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3162411) (lf 11476787339) (lf 11476787339)) (node (lf 97318121808009) (lf 7822257240352062128152) (lf 97318121808009) (lf 97318121808009)) (node (lf 7181295691) (lf 127557510103144) (lf 7181295691) (lf 7181295691)) (node (lf 16175145191) (lf 7231871352502177021966) (lf 16175145191) (lf 16175145191))) (node (node (lf 10035389090457605734408) (lf 3539297) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879686313) (lf 112161460944936) (lf 11879686313) (lf 11879686313)) (node (lf 53331750363153) (lf 1071979318672736304) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 855775199403425830) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 1597468) (lf 3691241495) (lf 3691241495)) (node (lf 16577454263) (lf 13690994764) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 765699906710355976) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 8781532974780047196196) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 10134610055) (lf 3293443) (lf 1153055660595642472) (lf 10134610055)) (node (lf 10773132748219717271556) (lf 138551552344160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 117111478853765) (lf 1099000914021089292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 6493992581253686394892) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234443) (lf 1080956277062172700) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458444) (lf 950367284521107492) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449960491) (lf 1153029266276384782) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559497) (lf 3408241) (lf 114910844559497) (lf 114910844559497)) (node (lf 133602945179827) (lf 13825835086) (lf 133602945179827) (lf 133602945179827)) (node (lf 1080978823360086160) (lf 1044951124778221630) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175194321) (lf 936845490254381104) (lf 16175194321) (lf 16175194321))) (node (node (lf 1261056275853262856) (lf 918841536971112478) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1482905) (lf 138554572243056) (lf 1482905) (lf 1482905)) (node (lf 680011) (lf 8560027915313891016712) (lf 680011) (lf 680011)) (node (lf 2105591) (lf 1153018272770555942) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 17114816747) (lf 1153035865225297962) (lf 1138821)) (node (lf 2080595987) (lf 13087703092) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 1004392885984198664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956932425629850) (lf 1153018270757289992) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432581) (lf 3391763) (lf 84122371432581) (lf 84122371432581)) (node (lf 10847144912192639614982) (lf 112159850332176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 122606285127700) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876133) (lf 8560172032700990390284) (lf 1876133) (lf 1876133))) (node (node (lf 9731956875) (lf 3539273) (lf 9731956875) (lf 9731956875)) (node (lf 12819243175) (lf 918844280247222300) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 1098994318696153126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16174915757) (lf 1153011674492731412) (lf 16174915757) (lf 16174915757))) (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171301) (lf 102266795671606) (lf 7852171301) (lf 7852171301)) (node (lf 9002984002601856041108) (lf 140753864646772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 1099005863165591656) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1409359877) (lf 14093884496544902398014) (lf 1153035865627951152) (lf 1409359877)) (node (lf 88521357615247) (lf 13691543628) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911309471) (lf 1044957718224109576) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 1153049057083326472) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 3522847) (lf 1006739467) (lf 1006739467)) (node (lf 26940786647049) (lf 10200776728) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 122606553661476) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 801728704132038670) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 3490135) (lf 26939175854093) (lf 26939175854093)) (node (lf 855780697633505422) (lf 139648580960286) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434569) (lf 140751649718314) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 792723705108496420) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 810731505810817156) (lf 1144021517937393688) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161715) (lf 138550948364346) (lf 65425170161715) (lf 65425170161715)) (node (lf 2023641) (lf 7231763262812585050120) (lf 2023641) (lf 2023641)) (node (lf 134706483601589) (lf 8781442902787499622436) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074183301) (lf 17249067261) (lf 1153052359242137662) (lf 11074183301)) (node (lf 10805772432) (lf 17047249022) (lf 10805772432) (lf 10805772432)) (node (lf 1613893) (lf 950357387305697292) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 738678309214519308) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 134155385176180) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 7231916388498450808846) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520417992841) (lf 3309923) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174686377) (lf 131952670539816) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595533) (lf 950363986925699122) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 1098969579281874982) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 13087014940) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 116562057658446) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 882793497022201864) (lf 6510288969) (lf 6510288969)) (node (lf 2089207) (lf 9002947946860493013028) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 83572547584016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 122606285078542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 8781388846397831544844) (lf 1990851) (lf 1990851))) (node (node (lf 774698310208405636) (lf 3522871) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550758539) (lf 116559775957020) (lf 12550758539) (lf 12550758539)) (node (lf 13758980293) (lf 1071972720797663268) (lf 13758980293) (lf 13758980293)) (node (lf 1925323) (lf 8781695092272004923406) (lf 1925323) (lf 1925323))) (node (node (lf 7674638247921714299016) (lf 3228021) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619585683) (lf 16912842876) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745107) (lf 1099000917779185732) (lf 1745107) (lf 1745107)) (node (lf 16175145169) (lf 140749300826160) (lf 16175145169) (lf 16175145169))) (node (node (lf 88520954929289) (lf 1135014319085289502) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341811) (lf 918844281589432392) (lf 4228341811) (lf 4228341811)) (node (lf 1007643) (lf 6494001586253917896712) (lf 1007643) (lf 1007643)) (node (lf 2007273) (lf 1153035864956862502) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1138823) (lf 9372081034555501134010) (lf 9002812845468741419056) (lf 1138823)) (node (lf 12550660251) (lf 13087719478) (lf 12550660251) (lf 12550660251)) (node (lf 8389091357) (lf 1004396184519131144) (lf 8389091357) (lf 8389091357)) (node (lf 6510321693) (lf 7674701293364533772296) (lf 6510321693) (lf 6510321693))) (node (node (lf 110512261111941) (lf 3293461) (lf 110512261111941) (lf 110512261111941)) (node (lf 100616656707719) (lf 131951059927056) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 1004396185324437524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 8781587004781436207116) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 3457357) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040583345) (lf 92369580261406) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967695) (lf 950357389318963242) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980222125) (lf 1153018271562596372) (lf 16980222125) (lf 16980222125))) (node (node (lf 46731190542357) (lf 79169333723152) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170901) (lf 116560447045686) (lf 12148170901) (lf 12148170901)) (node (lf 974937) (lf 6051162634893771505672) (lf 974937) (lf 974937)) (node (lf 64329148440629) (lf 6494001601647080685604) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483134469) (lf 141304358985975) (lf 1153055656837546032) (lf 2483134469)) (node (lf 105014166282383) (lf 14228676692) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 140751649439752) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 6051171644292049518604) (lf 2089183) (lf 2089183))) (node (node (lf 2885804043) (lf 3260709) (lf 2885804043) (lf 2885804043)) (node (lf 11342766245) (lf 86871619387416) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 116010289201200) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 1044923084010487822) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 44533509398543) (lf 3539291) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731336846) (lf 98967321215016) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434513) (lf 1004407182319927344) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 936838893184614436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 13087637532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512780695877238806) (lf 113263120072776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728663) (lf 9002650693891923230728) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 8560090981101837107236) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 141304291885296) (lf 8781695121958818873412) (lf 1105927)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 46734143692805) (lf 1004410478438940684) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 801728703997820940) (lf 1892581) (lf 1892581))) (node (node (lf 9887580933094851559428) (lf 3244337) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634004080183119200394) (lf 950350791846445092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 7674647253467540111374) (lf 15638241449) (lf 15638241449))) (node (node (lf 114909770817679) (lf 3228009) (lf 114909770817679) (lf 114909770817679)) (node (lf 1080961228892078224) (lf 927833888658145320) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 1044951123972915250) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856716849) (lf 855777398426681386) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 107213927727134) (lf 12282224791) (lf 12282224791)) (node (lf 12282405033) (lf 139651802185806) (lf 12282405033) (lf 12282405033)) (node (lf 1777877) (lf 1098966279136378888) (lf 1777877) (lf 1777877)) (node (lf 16577880247) (lf 1153052357497307172) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852274697) (lf 3293449) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 86871082516496) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 950352989393338382) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9002776796880513089548) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3309885) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686315) (lf 12080021532) (lf 11879686315) (lf 11879686315)) (node (lf 14832771277) (lf 1004399485067329574) (lf 14832771277) (lf 14832771277)) (node (lf 16040943787) (lf 792721505279934484) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 7822239241346715402292) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 1071979320820219984) (lf 1744981) (lf 1744981)) (node (lf 16174948529) (lf 1071954578587369522) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805780629) (lf 900827139132686376) (lf 10805780629) (lf 10805780629)) (node (lf 8254873643) (lf 927853679867445324) (lf 8254873643) (lf 8254873643)) (node (lf 1810635) (lf 1153012773199069192) (lf 1810635) (lf 1810635)) (node (lf 2105561) (lf 1153052357631524902) (lf 2105561) (lf 2105561)))))))
set_option maxRecDepth 524288 in
private def p36686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30b61ce836504c21a5c145805300ae30b46d350fb8d2e1c8a876c97b11f530c611f8dd891cf239c876895984c20c0c618805312b143b60c082bf1bf6096c1b283ab075238bc6e3878b030a0daa618cda706ca43ec02b8c2d9b8e089457848e783020aa415f8dfb05aa38ac35188e710ce231c4bbc25b05220a4c1da80651c3e0ca46dc493f8d421d74362490788a2229e282847c90db1134343858108c9139e2ee85948307140c27b861683031a5c87b8e2f223a006401980531b4e016c71280571b8e06047188821044a0d9413081830f0e1e2c70c839d070a0a141fa8303084621b47014183a23a015c6e390f71c5e016c712858100a6369c1128033002e0d940c1827f073a386412f8185034e226443188e506d60ff48848e02830743dc717911d0066014c6d3805b1c4a015c6e381811c6220842c0822506ca098414283031c06097443684e71c3e060c70c818507fa069c1b588990f1325fc47244e787f2108a0c1d11d00320c0c701826107860dfc1fa90ec830308941b28c31185a10a42c08687089a23ec435889b120e25dc0d381a908c611943d581810306176c27384e30f1217e449f887583de21d4453511da23a371c87b8e2f06ca098434b828705120c0c1ce8e031c3209741fe878b030a0dac87888e912f6234a889d11311c9447613083a90d2e0a2259ecb3d0e4e18ac2cc48f9865e36e23fdc6af054e01d403b87fb0fda1732436c0bb04ba23e447e886310da233c44382e701ce1bb437784e11c5a1db4390511b88a211f288cc0770b99445e35486eaa22b25a44bc511392fe23e2888c3311c3d443e1a6910d9106442e4c088dca20f1a6c1309106a21309841fa86f905f5441e1d58284a1db0c2c6d380571b8e09748728365a20e43b41b283f507120984884869b0516006402b90c11b8e0e3470c5109a20e38bc1cc8dc70712015c87d5107a1da0d9413083031c06441c70c83f507120fe470f83c307020dfc3c8818d1c5e0e646e351078606380c87683fd06c943fe19a8db8a1fb25fc46250ed84b637ec15f825d1c060e24130869706060a121b2c38906ca42f470782610d2e0a1414483030032007402b8e031b8e0e641c68e2f1c321e441c183b3078a43c46fd88d110ce231c87682b3220143e6130805b0d3a0a221b2d0fd06060d9287ac29300ca36e21b2c2bf1bf60b5471586a3055243f470190f111a2219c4638293001a0004469886b12aa233c43190f91c3243cc1b2827b04fa0e241c6838f1b8e38bc87a8e250b1e0fc40e050f5920a0e24341865d0dda1bbc71690ff21ea11942bf8dd903fe070287ac4e121ea1c8287fc76d1c6143f687c8e1921fa015c1c68dc6a1fb43e470c838904c20a2c34d838f1c5d232643588c8a1f709844acc697051521c632e887112b143e61c4826121f2371c02b90fd0516198c83b818d071243ea87ed0f91b8e063402b82a90712098487e8e0321fe0afc16a90f31bf638ac1d990f10d4641dc46888d30cee1e1c3c8881b10ce21ac71788c712aa1a0414990b7001a017c6dc865d00621bbc1118e2d066a1052882c72122071bd437b8616a20338ac3f98e30a1ff43f487c8dc7031a0e24130837f076643ce70182a921e543f687c8dc7031a015c1c4826105da0dfc87dc3e5036d43e61cc8e2f21ef1fd471850f5905a38c2879c2bf05aa37ec71586a30522231c43388d121e343bc1858da6a1df02ec17150ed85221a7c353867d0de638b285ec307217943ae463898111a143a60c28366a1cf21b447550e5844a02ec21182e321a623e2871c77d1c6143868698880a1bf114402d869d08f1437618e8db8a1b7114402d869d08f543662ef8596a1af096c14850d5918a0a42869c97f119d4346463898111cd433e0b38dd8a19b179426350cb847e0932864c9411111431e44290c592f6241a860c791070942f6166826121763894860803300a6015c6d38dc70d2e0a141c4839d07563864717825f030a1e2c2c08225034e42f444c50c39c0602ec11280e6a1830b3485fc2610d2e0a1a85ec86311ca0dac1fe83f71c060c4470f50bb84c2016c34e8286a17325ec45e472b90d6255432e47278e4e198439550b784ba019414950b5912642ce4c788aca16337b41ca8dc69e270e5c1cc8f12a15f018c35182929c531134023846508c238a424a85811b8d38a671784951c51424e06a8616922b25cc48a4def85660aac6f74d438c7a424a253c4b5094e173262dcd431a82173262ccc5918b61732856c6fb0ead42ae20b90a9903a206c33e50a78e320924264c21d0061130e26485b509851bf6228858f0d3211f237dc6fd0df6185a852c9450d9b261c49646cb8d9a193436550a3843a035a850c61f044e191484fc8ab130e251284ec4cd09d5249e26d8528909718fc2e6884b0c2d21ce4398926a13718f424184d30aaa148a84cc2ed069e0cf284bc813212b0bb420a50938906149a848c81910a1423e21d8acca11b0cb420a508b915a263c4505089906e104645a894d132d103e2088615081d421e35086ef0e751c660ec821b04911c2638487190cf94216385871b0cf9420e10f824286c70d8c1de50818c6a174430c8646a0ff073c116507d8c6a154c2ec864aa0f7176432140c7818e032c30b507984ba0fe41725077831a0e0a83ac25904e5369683a803f0072369283ace71006a37aa839c05101f1) (ReplayFast.packedGroup 6 0x129c23d48a78d2600346f68033008e010c01f8e251b8e369c228858f114d2cf612c8689072e09c2148cdfb1c1e099c0068ded04b22314148912107120e7c1d08dc7167a43fc701912907f2387c7189131224f38b435386ef224d44c619a87fd1b7238ac35190b6a1ff1be40068ded04b2383c021826f117a25ec47d88851176260446e912f1b4e08948918db9019e0cb471686a706920a4c3ae80091c561a3487f512f81920c1417d5123816e04dc06f4b3d801a37b412c8e0f1b8e010c13788bd12f623ec45d898111ba38bc6fd8c2f07ea44a470186f922461a543468e2505be0d2421184250b021d6411288211b4e0c1459e4291919e23140068ded04b20ecc148828f0caa1a9c00480651c5a36e4173832d1c0544866fd8e0f04ce44841bf83830cc619c43c88e2f001a37b434483f504b244a4701839704e222ec45e898112f6237447d8349084a1d6441082ed0e4544a646788c505ca0b8c32a80090525448e1fa8349084610943ac822510421c8c1828da6a243233c6fd8e0f04ce00346f68259004e0064017817f032206346e38043224644a41c086630ce21e5c3c88e2f0d120e6c13a88bf12d2227489082fb001a37b41cd8043185e30cc1828da7044a069c2bf8581225b3894895c18308f944860068ded04b2233c701912705ca0b9c35380bf1c5a44846dc512987ea00346f68dc7008609641728e03216209bc45d88bd130225ec46e88fb068e108c09982251b4e0bb407b5123801a37b40c68dc70086006401388cf118a37ec70782590c9e1954149800900ca36e489183f5224a380c8588275117622f44c0897b11ba23ec1a38423026608946d3830501ed449612c82e2a24706346e380271c1e099c1c086630f2238bc0068ded073600346f6804304b2193c13a88bd12f623ec44288bb1302237437690ff1c061bbc716912105c543fe0068ded00860bec1828da7044a10a4073834910421384879c7590e410a460068ded04b20ecc1e28dfb05560a421ebc0bb001a37b470f825907ae0fe417143d7917200346f6803f04b20f5c878c2770d121a14433d1011c5d1fa61d083c7031e0e0a1ebc3d71bf6234443388c7117200346f6803f0fd2387a618c7fd1c611fa61c4800d1bda09643f48e2f186241d4326829107660ed470c82670f2241dc8584c31801a37b4157910092cf17742e647e9801a0e5c6f643d7917200346f6803f12ce38ac6188e190fd20f5a85ec4a70dd51fa63fb83971c5d0f5e3578263001a37b412c8c2f186609dc137867f0d121a2c1548e2f1c4a1e44228867d0e0e1bac3f484a707ae01d41534c3192ce38ac45c800d1bda00fc12c8a8b04ee1a24616c7f71c5d2a2e006838b1bd9259e45c800d1bda00fc12c868512bf060413b48e780ee0a9a431c0590df906061c48263001a37b4858838b072e386471783c50f2241da006c181057e003232dc97b12bd0d961118221006100360c082a911ce380c6fd90bd05aa38ac3518365224e218c46d8e0f068e0d243ae8e2d0cb60c2c6d38137001a43fa32dcc2d12cd0d964b3839d11ce380c1b282610d2e196c145805300ae2a2c6d38dc71c3e219612e83f921c9196e4738e030dde38b432d89671bf6060416a8e2b0d460974154830b1b4e02ec0068e1f066a36e403290b7118e4494433817f031a2194891400d830209ec4b3839d1bf60b5471586a3001a239c701825d05520d9413083f921e243cc87288d10766371c433818d20ee231c33b829300be00c24b3cdfb03020b5471586a311ce380c12e82a91c3244a44688867118e0a4485b83b51b72387c8958e191bf6060415488e71c06097485e82d51c561a8c89488d110ce231c14883b51c3e42dc6dc829300be259c467886311b6003470783351c5a1d741a5873b0266142c6188130a25337ec0c082d51c561a8c4738e0305520d941fe91289517239c70182610dde38b434b8a8aa2570cd488f512984ba0b9417186590012003c14990d106d52a2e145833500a62a2a893c25d118a233c149800905cd220e4c08882a247004c01e8dc6a2430fe419a8e1ea1ff43fc70f400da2423864006801704c21a5c1ce828aa24302d44738e0304ba4484463886711a20ff41715121816a448c47390bd1bf6380c12e81810552383c14890b7076a36e470f82d5066a38ac716875d0dde0b9c068c8cf10c6236c1a4400d9bf6060489088e7217a003470c80d111a2219c46388cf10c6236c6fd8e0304ba06041548e0f052242dc1da8db91c3e0b5419a8e2b10d738b413ec75d069103464738e0304ba0ff4878400da246060413c827d016a00ac013801711ce37ec701825d055209846178c33224a0a4414990b7076600346dc837f0706034406683f51036105433887870f22185c17183351c5e234c716886b0dde255432e86810d0e38ac712818321be11f4373862d0e4144960c0827911ce380c12e8261118e219c46890f107ea0fe41bf83c31c3d448e6fd818122431a8c16a8e2aa23f1bbc716486190c2004a88ec137068d2a2e6d38365217a383c6dc8177026e2a2a4d0c22108252566462897f11b60d1a473c9590df2239c1ce8e1907ee387c1d48dc7030a060413c83f505aa38ac15f8dfb0d46096c15490bd1c1e098417d8977065202d406488c71b7205dc6d3886700ca04dc4d0803d10ca004a884c7911c5d239e18188e71c32)) (q (ReplayFast.packedGroup 6 0x100e12c82e984ee06041cb886682cf01440b34275a1a622e207dc00d1bda226c2028e2f0d120bec1fa829104b209d407d82230816100c7018e1f05d2109c13b88b912fe233c83c90b705c5109e0068ded0066011c01f8e251b4e141418480fe880b099c1d08791070509d644d82fb07ea0a44133800d1bda096437a8797081a204c20283831c06387c1c4839f0742371c71780430d1209dc45c88c112fe2504467890b20f238b43b882750612369c21382e284eb00346f68e2f0d121c8c39386950d1a13847128e291c5503ee44d8291001a37b46178c3301f613840c184f91c4a369c3458047084e13740068ded008e1a2c226889b04b20ba413a82770afe230423287799282242a26ec00d1bda0964073888512f622f41748276884f02ec05b8e03062636e213ac2251b8e37641cf81ff037503ee17d83f5052203ec17f8309082a380c6d38275084d0ba6133800d1bda0e241cb9109070509d60068ded007e234c4bd88bd0302437207dc0fb0df2226c1488267001a37b412c830f062a0c4c6fd8e2d1b721a9c03290e30e4a198c33f86950d1a0e0c7128e2b0712011c15782750526057687e88b881f703ec0198e0305f60fd4148841502ba0ba445c897f119e109e0068ded04b20c7c88f82e485d3226c133800d1bda09640c08e2b0d1a1c9433883830fee0e24717868904ed05760068ded04b21de43b88e2b1c5a060437788b912fe233c17240fb81f602d470182fb07ea0a44133800d1bda09640ae87270ef21dc47158e2d0d0a1bbc35082e911a625ec45e89550302001c021865d1b8e1e1c1cf9076830300346f6868504b206020aec29105f6380c1fa84271b4e227c0068ded01f6380c14882fb084e369c01f80b50056226c1fa8267185e3764867815d01ae17fc26e87250cc61a4c34a83831c5e0e7c6e385990f4e43561128af6a19f00346f6825906be0aa416d8e2b05c61a1446990b904e5109e1488167a19e040207dce030522059c6d390cf01f5059e0068ded05f60fd41488259007e02ec0b387270ef21dc47158e2d0d0a43520b3c00d1bda00fc44d82fb07ea0a441338c2f1866208444f84270e4a19c433986f70706185c1cf83a10c5a371c71787a702ce2bda213c89b05f60fd41488267001a37b412c86630cfe0e0c1c4839f04ee371c45e816712f623ec213489f817600346f6803f04b21de43b8870f0e0a38ac716889f21ab1bbc17488d312f622f40c0c27704e6060486a44f989f2141c30b489f801a37b46178c330d161a147128e2b03061de4392489b801a37b40c68dc700860bec1be8371032205fc0178019004e0fd41488259185e30cc8588167225638bc349889f1042204c21388fb12f622f444d8277034e1a2c2bf912c913f00346f6804304b21f2c3fb857f1c56069c342889f04ee2504460512b801a37b402182590d1209dc45e897b11f6108a880c485098d059e1128dd902ce369a86ac2af1bf542de05f8e2d064236e23d3cc2f186615fc2c08e250d2a44aa162c2c5054d0bee148800d1bda0bec13390b707021e44717837f031a371c1cd87a6a16f0f146fd83b305f6099c0068ded21aa38bc860818d1b8e42c40219101001a37b412c86850d460abc85b8276a1ab435486ecc311c5543560068ded078a37ec1d986a3055e2cf485bc8b912fe42da861c18d00a206da85bc00d1bda096486a42fb801a37b41d08e2f0d120e7c6e3804307120a44133825904ee22e44bf88c5119e430c85b90dd070e0ecc1e183c51c3e37ec87a8e0301920bec37f9135862638b46dc86a700ca0a5a87ac3f905ca0b8c32a8009052d437601380191bb2059e0b3830901ed42de861800d1bda09641d08e2f0d120e241cf8dc7008609dc45f8969113a22f44bd8885117225fc4678267185e30cc6d3822521ba37ec85b82af1c560f8c1c38019005e05fc0c781a70afe160471290f50d1e11ec25391298d5619f287ac661226a138423e50dd85220c6c18b830f1c5a387c83c8e02a16f0e7c6e3800d1bda09641d08e2f0d120e240218277117225fc4628291216e437435383151c5943760068ded04b20c4c87a50b79b4e233c462800d1bda096470180bb05ce44a432a83f9216e437470f513581ce02ec37c8e0285f70bf417d50c385220e241cf8dc707421e9c7174979890e00c23d3c7870ce2198c0068ded04b21a240218277117e25a44bc88bd12f622143d387a9104216047188e250efa1c8439184e10a0a0bfc8618da68ff702ec073429184ce00346f68c2f1866383c14882a905560ae46fd8e2b078a1abc153802100ee01d489a87fb070d44de226858108c544d6707800d1bda0a441558dfb05520f1413382b91c561abc15380711b7201d403b8025004230bc61983f50ff60e0c1c4839f0742371c71780430d12448470182f922671a3433e512184b202fc17188d312f622f413b47fb8f2a1fa640085cc85230a443f48e0f05220f141338c2f18660c9c71691210eba38ac71882c90ff544c605f9124a1ff00841c347e99c061fa445c897f119e43fc05f8db906660cbc7168e1f20f31bbc83c51218fd222ec8858348a223089489150ff801a37b412c82e7224a1bbc1fc91111c590a46148897f11721fa60068ded167a38bc13387910fd20e840068ded04b230bc6198693114e09bc13990b10d161a1483b8e251c560f2422880590b1e) (q (ReplayFast.packedGroup 6 0x369a2fdc6030bf623928aec097011a00c28adc98f11dd45663a79154a2af1204499c98f126616ba8aac7dd0fc219f28a9c5f7116916562f08594a2a32654492c9731249453e06e84eea29b01fc0f7514b8c5a20c28a4c19f03d5433e31d8433219d451e41b88c50c8d42368468deca28b190421f9082a28706cc2ca46438bae153432151418246426a89fc54f227b01fc003513b8abe149a89cc807116944d603f81e8a19f201c867907ea25f175c2a78644a25b18b42ca512b824a426a893c61f1151447e0908256a2131cb419e50ff915207144a7822d116f240c45b50f7872e3f0a87ac8b121e30ef4479c97d11e543b630f85d91152438e0f590dd928e43664be88a4a1a31f643ea867ca19f104445a50b7902620c2858c6410876420a714c64108760eb2473c8e71159389640b88150cf938662bd88150f3137ee2bb90d89bdb18fc40c843f10a936e609185229b4f15dc3158594986315dc2ca4c2f88ce1642616c5770b212a2e4a6894a930b06341bf4977881a228a4afd08b03d5255631f84470e96214a059c1dd090e1732058c0b1002a02ca497c63f088e213a326c6db0c9924463d887bf12171d3c3a8867c91fb1ecc3e0867c91ef1d2c42647b990b61f5c31f87af0f72203447b48f986da103a47bc84d11d71cfc3a2867c8ee318e43b848e7931e250a472c1df04851dc63238943131e22b44c68770919f087408a82409197240c47b48c5928622f64c7898c916b18e43e88433106d22ae21b81df210522a62ec8646914f120c263489f930e261244dc0dd00fe3672444c4a3125a21ae4c3891090cf25f449747e98ae617442c390a521011e9e496898711451dc611685ad106d1bf621e884e8ca724b44c388ae8c9b1f5c31f86cf0cfa205c39f884c89f304240a644dd8f5e1ee433e4427929a22d2206c98711550f5e456898f11510eb60e9908284e7011c13942c58c56119c2c9426b811205fe462897f10ed03ee35b86b50b99004613186b711cd001e0bf80111c1e03ec70c800d1bda096413580071bf630c471582b907ae22e445d897f1302233c47288dd075a0dac007912505890eb613580111c1e00346f68c311c560ae41eb88bb1302237445c897f119e001c6fd817f04b2196417282c59c060c9c43540078022383c0068ded055603ec70c80071c3e0ed40bf825907ae22e44bf88c511ca0a3c005836684db1e2445c426b81f62a2c70c417f800e040670f80fb07ee3862008c0071c3e03ec70c83f701f6386487b8e2f0f1600346f68689072209646178c3304d6380c0808dfb04c60c6c18c817f1c5a36e405f82eb11a625ec474895506d20dac1d980110cba1a7c35082c51c5601dc03a87f10fd104061358e0301f6386487b8e2f0f1600346f68391000e387c12c83b506d223ac4b488cb11aa09b46dc83211c5a1bbc353810084db02fc032842705d509ae07d8e1921ee38bc3c5800d1bda0e440038e1f04b20c4c18783151b7237ec71683b500ca1a9c1b490d1052d05fe187831b223e380a080c29700120baa003c101000e380a080c4dd001a37b418883231c1e0aac6fd400789ba00346f68259000e25ec46981011c1e0aac6fd8331065e1032003c4dd01f638640068ded117a25540bf826b062e0c7c6fd8e2d055e1bbc3538e2b185a09641c8878b000e09da135c17f11d222f426e800d1bda383c1558dfb01f638640068ded04b209ac71783910f1609dc002826c84d700346f68259114e257a0bfc8e910d2137407d8e19001a37b412c865104d605fc6e3818504db0ff41b5417f801a37b43448e2f0d16389426e826d0ca6193c12c80590b1e1bf427085051b4e02ec17388d71282222407184f91c1e0c5c18e8dfb1b72019400983ad02fe06fa27cc4dd001a37b4155813711f237ea26ec0fb1c3200346f6825909f237ec1918331065e380c7168db90816234c4bd88bd09b913e607d8e19001a37b41c584f91c0600346f683d7080622e46dc897f066a449a003c0070cb913e607d8e19065638b43538977118a25fc45c80fb1c3200346f684dd87160f5a23ec6f9225d059e1a3910b1175040618f911f001a37b412c831d02cd03f607e80170201119687688bc87b3099c3ca83d921fe0a9a0b3c1671b7106061338180881b38b46dc840b8dde059a1ebc00d1bda09641eb440380ca096420182930c9a1954138827502cd100e12c88c5118e25fc4c088b911a209c4327816687af2cf413788a71c5d0bee03785cc85d325a447e4291901a20c20c0c18d074e43020b3c0bf05cd03ee07d83c51bf60f0c70f83b30522059c0c08e03001a37b412c82e9117225fc462831522690ba60068ded1b8e010c858825921e106060068ded1b8e010c858825908ca25fc45c90f082cf03ec1e28dfb0786387c1d98291001a37b412c816705fe0c247018da708ca25fc1eb4167986630bc14882fb05d238942058e0301f60f146fd83c31c3e0ecc0068ded04b211944bf88b902ce100c0c0868910cd059e0068ded007e369c28281668817016434a84510816103437c81830e5211f437e87250c5a1df441842e981f60f146fd83c31c3e0ecc0068ded04b21a2c02382e91c06100c45c897f08cb231446790f4880700342018dec85d303ec1e28dfb07660a440068ded008e1a2c12c8315062638b46dc86a700ca0a5c462897f11720ba2213c655052d) (ReplayFast.packedGroup 6 0x246649c85f8912f24ec2fc45af926a16ba434c9370b5d134648c84d0830f225c0c3401390d2004a8b5c80b043245aa14ac6a304b60a52321c6350c85473e0e7822d8c7608b28e6c5d90c8b18d4322516587421e440c783c7070530be2ee862b185d20ee31c883a8b2318b42c8498584ce26121ecc6b507b121b6022886c8817097420550c184ce4302848c63f2121249e31e892685170984145428984c20a2223ac45108e911ee228847a8f3315ec3cc41938afa064a142c26105090a1e13082868507098414142a784c60a9a2ccc5770b31164e2bb85928b2f15dc2cb44df88aa137a23bc45108ed11e622884788a4718f4291448f88a6123a292c63d0a49148631e85208a4f18f429345298c7a14a242ac63f10a9213631f884c90a318fc428438584ce0e121c3c267070d0e0e133838286ff099c1bf438184ce0e0283bc26720ed091e32082468483190412050838c82420a121c641048509163208244909f18fc42748538c7e214a21bc43722c9452640691489c331f7470c447d84ca11f238cc6410e31472e0e8820aa30f461c5ba51c98d760aec26190bb1e7d471e02780a8a38b077c22082498c8209228cad19503d5470e24285cca38338c48dfc5630e4d46f611585f50a2946ee241855d098d461e29d9187024a2dba8c8c53b2322461a8dccb6d16de133427451b796ca46d60e4907b8bb218d40f790dd20f546ce43a894ea363178c42e91af8dc6200a8d6c049015146ae2b184c08b2315dc3e28590a33718f424185cc8dfb18fc3eb86fc919f190446751718b023542454c14b0e4d191e5b8814b16ee2dcc32388a9158524b631a91709153067c2e886350ae618a44548945130e24b42c387a316c218d41f190ed232b07245b2464796e62dc48ca814b16ee2dc42e886290c6a191c4a28987125a15cc8cd8586a353020c477c63511dd469e10790cea34b10845b0486b8902427424f886b123923be47788a8a32b068c8ca51a38d221baa8d0c7d710b646728cfc14b16ee10848ca519d8c7e1bf640c86fca3371e8c8cac3ef16c1449e31a9126a30b045408d8030a29718d432351438c760714116507f8a6a462a4c6c7bb2295244e0ca81e690232044407867c91ef25f448948efa1ba079a26ec67d09ba1f5440148ad8bb607ba2fdc44103be190430188ef0bf5216642c880d115923a64c78639131a20da456c63f11ed22964bd88e88297052c5b9483da1b2079a0a5cb3b02962da48ca883d16ea46145bc880d22922b0c10a919b16d622942218b64914b176430f86350392450c45088a5131e25f4456894720fe41ec59085470a76154c5b68b6f22822a328cdc5d90c3e18d4041854d0d8641ec4a3897d1226229425085ab228546165618635224e250c4c7898d2332461241ecb69107a2de48c6c85d101a18fc3eb88f6907b20f48c2cb6507c6463241ec80b10ba2b0c2ec861f0c6a10bc3e881c922862284452898f12fa26344a3883d20f61cb4295918506b2095c3899176a333202c31c842f0fa220da8cbc61f1016085421887718ee216842cf9088a32b052c5b483ef231945de8bb8a8ca327092c0e9864106b204840bd8241011a025c10d84c89b731904241855d1b7146460918b6e875b17841d6518f81b213ba487c921121d463620d8b608b0b15cc2c2518b890212828b1c62722c546260ca912d8bbe44b20a5c14b0c762cec5b9861f23122b0c0e285d91152251c4be88a522854626409814b041e2dcc31d85e72312263c456907f07d22d928c4c61f1286191c32490810bae2dc45b587bb0c5a30bc8a58b6d10ba151c5ba507f8c7645e483f8b79085645228c3c5470a9a14ec5b68b6b21362dba8c2c52b0f0a1c4c3718b6d0a822daa437c013128221ba8c1c61f041e43fe31d90fe875b1f1c1d65181838a07aa2cac5770c5a16528bec35922f945fe051917d8ace05ea8bdc07d03dd45e631d843320fd45de5b680fd01ba152473149038b92082a44ac903112924864c7892083e31aa43ab41e783e216840f3512d8aee44b2617c577185d0b162bb82c492e325cc4b851758fb21b3c40151738b9a200c371848ea2e30724876414b829645be409843d229145b6409843f229116462368590a29318fc42b87d7109d450e0f581ef032a06740cf808316c22dc45b584e78aee18b43e384e68297052c5bc494b886e077c4a5512d8f7644b24a5c21f0c82420c477d11f04910efe2ea9148875b15dc316914282972c8421d814b22ca22ac09083e904ad052e10f8b3b16e6190430f863916ca052c56181c90bb20eb412b8a8d048a01f409781ef16de229429e897d128e41ea1d6cb650392190431c8121049216e42df90ed032a06740cf8b6116e21ef4896414b96ca1f44409821f08260d8459d86410c3e18e40e983ad0492092c0818a8d025e2dbc29e86491286263c477892102960efc2d585190a2a1ccc26691708297187c31c853d0c92253c4818895129625344ba810322da45bc0a580dd16da1c4c5ba87330ecd45be1a282b116ea052406e916ea2e32dd48b7c71316d945b608182b50566053429e812f16dd45ae21890898c7242228b4c7b70f9219f28b3c1b5035e00c28b2c64103be087c124516381ba089a8b0c4d30c2d451e1e283b0a21718d430e8807228d4226844822c91a323448858346a2bf180430184129157190445548e58bc2)))) (q (q (ReplayFast.packedGroup 6 0x1f457a814b16ee18a43238dd916e602c48e6917721ba25ea2fdc28504ad128e3f984be850b2b0c59d8af50c8e0a145b580830fda14ac0a58b770c52128c5b991cd128e43642ed855f16de120447b849f08ae43b48da8b650bf62c840e2907a89472bd40a58ac31676191c5bb8629050a2dac04187ed0bb62dd436184a308ae25f439347ed850a2dac57a814b16ee191c2ef8b73122615045b6862b0fda1b7461647ed8fda2bd43238b73050a2dac489853516de15045b684d316762b0c0418473214237845b490dd224d4286057806700da148a5b4c5df03ce1fd40ca8da692271fb457a864716e62cec561828516d6020c0a58b770c5215dc2ef8ccd1bb246d45b287db214202bc025804f16d23c0a3f6cac3050a2dac2ed8b3b01062bd40a58b770c52191c3f6852b1226157c5b78b7304a212048e6894711ee436424f845721da46d42fd8b6492271fb4142891316d525f6295862b21da25ce5b990d9128e4732251c52b094623dc4a3864516e5244e59d8b750d8614ac56185db01062bd40a58b770c522dcc8e6894711ee12842d5907a8fdb2cec561828516d6020c57a864702962ddc3f6891316e6094429a854116de2db4091862b09a61494291872d0e92122c5bc8807224e250c4a388bd21b2429c23990ec92271fb4561828516d6176c59d808315ea052c5bb86290c8e25cc0ab816b12fa2dcc8e6894711ee436448986bb0942128c23f848108ae2dbc87685ff0a45244e5b585db0106177c3c286f321d243b431587290d26244c2cb50ed8bbe244c2c950e996d6115c0278695093e11e423f848109ee148c5b7497d9586176c59d808315ea052c5bb86290c8e177c42d8b7916e6201c8e68943128e22f447b90d912fa127c22b81e7032a2da60ce859713031f0c5b0497d88fe16a4240883516de1cb429349738106001a3f6c28516d62dd44b98af5050a2cec5618b6b010625f40b0815702962ddc3f68b7304a22da475147ed95ea0a1459d8ac316d6020c4be86470bbe052c4c087f30fda02bc025804f0b2d1fb63f685770bbe01a403685cd21cb18fc42f498196760a145b58b750d862b0c041897d02c23a740ab898116e542be025804f0b2542860f08def80da17324c0cac315ea052c5bb8b6904a125f65b58b75000e25ce2a68b7288e311c4616428595ea052c1428567237d1c8e25589810b990a161428af50c8e177c59d8ac316e625cc371897d00f61c8c8938f991f26251c86c897b16da14bc5b78483097e42ec7a382b906b23dda391c6470bbe25cc371897d00f62dcc2ec8577224e251c86c897b16da1c8c2978b6f03de1fbc0e1919a8e4725f404d807b16763e3439183591edd1c8e15c8f3f03ce0a1c85d869b0e4525f65b98b3b098646ec2338b6f16da14bc6ec91c91f1925ce3238b7302962ddc3148b75224e25144a3891921b225cc393807b12f7177c48982c492e72dcc2ef897b12e63e4a4bdc5470a762db45b78467090613024b9c5df12f50a1657a814b16ee18a456182850a56057c2ae856316de2db45b98251099a47344a2891916d213ba391c1950b2d0a1657a86470bbe052c5028a0712fa094432082850dc61c8c0b587850de625cc3948467185e12fc3d884850cf925ce34986951006171c25f47238dc6177c2bb8b77140e131c8dd85c90b8e121424391730dbb1f0c8d2428595ea191c0a5828502c21c8c393428596ea25f457a814b16ee18a432385df16762b0c5b982512322449c8e08945129224644b889730d761b743b482b71fb20a1c14290bb0756015c2cb497d95ea052c5bb86290c8e177c561897d10b61b8c5b9825116f2449c4038943128a22f448c889f1bde055c048809b21422db4853872d1a862dbc2668b690a5e13ba853ca05140e20e441a842b0fa225940ef8b6496d3089420f892d16d210dc5b250a1985e1e6c4134def898646ec22b846716de2db44c3c4cd0a5e13a24bec97d00f6055c048809b130d263e0ed8030930f2dd457a814b16ee18a45618a05140e2dcc128885f2322111c4b28981838641ea391c62b08ce30bc284869309aa1c8a4bfc921123525f65ba8af502962ddc31486470bbe2b0c5b982512322449c4a2891912f71ff44b9c4c32376115c23391b892d718dc8de49698c6a43b212ec25d21c9259632090a692c718d4850464d90b619323f4c6190fd1255e31e913a92a718d489742738d1609ca059c641016525461588dee929b097c8744941856a42ba49ac25d21dd08be31d822e851f096c147464b8c6a192a1b4c25f06d10dae12f836a86cf097c1b3429384b60a4a14bc25b052d0b9e12e82e685c7097417142e584ba0b92175c25d05d51186226846088c71134231427184b209c213bc25904ed145631b85148b0f15cc2c345838ae6160a324c6350c9120de31c8836846718ec119422b8c7608aa118c63b046120e631c8838906b18e441a45198c6e1462289c6370a25145e31b851684df09641374869929a21a2009c97b002521ee4bd887a923f260449a48bb930222ea48ec973123d16be4be85ae912f261c44b4187930e061a48cc987123924064c7891889a32404268493d920225aa49dc90112c52436480890c911f2504447487f928221fa44ec969113919764bf865c90c325fc430493992fe2592446c97f111919764a8865c926f255c32e493592a619722fcc93d0bf1) (ReplayFast.packedGroup 6 0x33e2824c38b209149ce176830ca4e30bb420b42f585ea19f2465c8cb133149be24c8f8aa1e31f448788992a4db38f46d681411d6949ae2a98648a4d306740f548e991d2250a0e0c07d03cd06ee0e080190375499e2a480dd12c54996097909aa4c72dc428c491d8bc61b8c25f46538ba624722c3c22d0ca6161a4b4c19d12d149860678030a4bf04bc294525d833e24b287dc6f921f5496e0e29259833e25a292bd1e30a3149560d081eaa4a74204928d1d11285493e027911aa49b115430b524b8e964242924c0810299491e4a788950299491630c8644a487239c8404411882220ea920c5cb049148fe1508030a47b10b491dc219128642cc8e751539326454a370c2190862202c3b846d98db21b8433e52398d2648de379867ca46b134c190852092e704244b98516a4670be420a523182120522917c109045548b603e91b4a4571a5423c5229841e45e2913c8b70b4a08aa912c20f0459488e24785cca44342cc4908b6f96de08aa84fd09f2295487e0848ebca43b1c4c3878478a437206442a52198906148290bc6dd128947c68f884e8a42b2a2c32452138faa1e62908c5b70b96082a907c109045d48362408b64a41718642e8854108b246f2904c11f006146fe8df8586a40f1a5423d5205824e04ac01851738206155c269917292af1d344ab5203853601e2900c8e70c89467e42b880d15eb1f5c42640ff81fe0fc48cf8af4a3ff0de43cc4e9581ba3a528fec7d123491b7e36f867c96ef134c2944b758d3a446a5b9cf8d1ea20abc79f4b71924a25225b7c5ab0a292db62978b6496d7115c2624ac38ac613040bb846b01da00c2546c42d0432473a4b9c5f50455244e241856c8c8f103411340ff96e603fc5b78646850b171c29440ff92262dc4142862d15862bd407f8a8d16e62dd42a98981128e25142ec87bb0bbe25cc61684570dba2db46178b6b00fe47f236ec0dd09d50a1656180ff151a2dcc5ba855316ee1c9c36e8b6b00fe2bd430f82848dbb244c5b88c2f12262dc436e8af492272dcc8ff8b6f122547fe5b980ff151a2dd42a989129113116431088890b0947f647b90d9211547ee3968834a3f3015423c48698c7207243e88869132e20d25b7c52b01fe2a342a785490a7a2dac5b68b6f0906134c8fbc74d0a414546289915110690a161428b72a3eb23dc24f51f389de47c62f98826a3df1eec616492f901a24ba8f6c6e90dbe11e28f5c067015547a622391e79032213a8f2c84f109a10ac39682310a2e478e49288b2a3c3201c41a51df8d761312275c627081a246411385f509d547762f98834a3b70bdc20a51d9813e475623784c0a3a342cc45e9153a2a645e28dbc7e30886213a8bac21f049145a601381b6a14b1d54292508b8bbe44b43dd8195185a07a422b85ab093d2de6241852296c345d44088830964311fc28c4a0789ae1422142c28515860f9c8db4a058902145248fc6c5123e25724c7c4470491135626a86168e8307844c7435d824a149207fc6470a560a145b9908b06ba1d045b685410a5e2dac5b780a501fe04940bd40ff8c8e2dcc3a08b6d0a822dac2958285014a422c37384c30a5e2dbc1ae82511b72048c26d817700aa03fa3a0c28521160d745b986470a562b0c8528b6b0a6a2dbc8ea8af523a201ec3a0871316ed1d0630f84d30bb228145038b79229606540cf819d12862dc45b090b31642148c29285b509121d048b48da69643040c0918b2123af0714107822aa3a3187c2ec817b0206048c59081c523a147563238b73214a2dac29a8b6f09a6422c2958251024645ce3a68524a14b0a148458b730c8e14ac56180a50dce130c22b846716e218642ec9081128a1b348b985848b0742942c151d38c3e47468a5820f230f250c859822aa1172dcc8c3864696f318742ec8b790206048c59081c5041e07a4845822a87af0f5c1154b798a4a1cb43a48b79100e452c4a18947117a436441a85ad03d14726462914aa38316148dfc6cd128a452a498c2450b96185442a487190e20d1a48ec4590b0a13a448e8930a37b161436691bb928a1912439c5130ec621cc4ba51b983b200c28d2c807106d466e2239148a32b1764325519181ae00c28bbc4d30a4145ce0cf8af4a277133428a512f8bea1452877c68520e943b68528586a1d307640c94913850a0fb45b08ac30bb218640d089130c89238e22088e2926f21bc49b50e38f4e07a2471c299067d21c643888e2a14f016c34e828aa14342cc4a1864a96d320344264b65899a144a4c0c61f2399244e4a390d9050a2b0c1f391948c8f2b0c5b985d915860a144898af5158626048e690e3050a2b0c0ce86469303187c5b9435f86be038a4bec121086d25ee269852292e7177c0ca819d130230c2489c1c907ce2d92454c4f50c2d1fb60e483be8c8f0fb45b045fb885645221afc01311090a1657a86470bbe0a1454685fb06be14ac5b9854f22ee154c29e8b6b08ce2dd45b786e30e47120c25f435f8bf62cec5618285151a01f457a814b16ee18a432385770bbe1fb41af872316d602c44548b6d01fa03746ce48a98bb618ac2ab8b7316de4734240894711ee436424f845721d91c8e546807d0ac22dcc5b680fd236a03745b28d9d18921f6c391435f8bf62cec5618285151a01f457a814b16ee18a43238b7506be22a41a28dd1016225cc4bd47ed8bf62cec5618285151a)) (q (ReplayFast.packedGroup 6 0x4aec1384c518eba1a843634c45896234a43af8147069530f609980f8981f349420582e720f232240048d6926ae0cbc6844c09983e12e46964b4b85ce02d407c8a8982660d1a002c6890d0a1a2c328864f0cfe0e240198003000a00e40218a8905ce234c4528b4b195235dc1d38d5b07fa0daa5a5c50508f22d2c4318d8b262a30f25a5cc0f097232b258ec25911be236c85c90d304e609bc1388003008619fc3278689060a0b9c544cd25193e34d4282858f24f50bf6147935107122a243ac834911be42e413782fd04e12a261c48a8904e2230445d877911ba18f41a483470ebe04cc631856f0ada13ec24884e118be011c2304a898d0a1a246338c6f0fe631ca17ec68918de1a14633868b18be00e40218c0926be3112147c5c10b8617142d9828f15122c7417e831118b12c761c4935115120a3c58e830926792c769ad88b921a643f462886ef08160b9c0049357163a0c7418b8c7c963b321c18c8d0495130a3c9a8838918aa34fc5a58d1d18b622e487e90d31512353c198833519fe100c6404a898dde102c1738c8100120cbc9ab8cfe851f1824303842b212a4d441c48ca326c20bf49ad88b921fa2a241878313189a3104032828e95130ecc1a78b1d15114d866518b4b860a315258ec63f0c8210bc2168b36963710c458d4a898c7e190458e8a891695328e9a8838926c2315468e83f918b622e487e90d320f2353c17282e30caa002405f829319020ccc67f4c5b84b217042e185c50b6609cc1378b3d18b6010c6a9850510c6328a9adc25904e609bc138803900861a14344935b0612317c6048c4526be31ba9b0c34f18a20fe45a4535f8b1e4ca2628c30918a14d760328292a6b70c2463352e7a5ce22e29acc6a90c7a18fc379876b0ead4d5e3538292a6ab1d6499653538e1a19f29a8d33b07de19041288cb6a69f01945aec6a305252a262198b42950f083c30f8226950b18f45af853316b92a0e31e8a85150e2a0c29d871715114cee9a3933aa69b0e7420b534b928649162e89244a693190412953478c820fbc128534596b24d0e20f8b48a6832d545a8852f169d4cfe0338130950718f45438a850a5e2a0a99ec5c10b8617142d98c5518d60c7c62c533b861631221ddc03f04dd0ee61dd85ad07714ce62f185e7015d07ce0f9927c81c3010423090c701c14cde01f9074a66b120429a8514a66714ec28b53318f220e0a977c04902a24bba5fac54717e94cbe298853717ed2fd629d854d17e94cb63798720a65701a40f99308a3df177c31691eea65312e4347804f08f548c62999230a64f1a343498802a64b175c29a8644a647175c97153218bae192a98fcad1185e2b4a98ec59d0b561914473822ca63714ec3998995106a167c2d4864516e2144a4cac995132e249454585130b3a191298cc5e1012e06c410553178bae15344745315809e1a3c25c8478a6271be434b83030e494c461c383b0a61f25c44a44f9f8c5a18bc88d40f7803600a407b4df79bee0ae415982bd1bc537de7cf82bb055e37da7cfcf9f1bcd4c3600c80f8a617376c7a982ad1e814c2602580aea60f06e41d85305802a00840dc53038a0215b2980c2af05663eba729c043008e00fc729500d87fa403297fc0dd029d4a860d192a09f3f0ad47cf52fd80a206fa97dc51725f317a4322485190a2214c3f08e24a5ef186c32252f58c36151c32252f380aa4bba978c13b1d854bbe06280f8a5db098c13082dea5d7015c02d8592a4a349448a552e98856460a973d0d305c94b9623289448da71b4c3a38784a5c718743224647915e03743138646a5bf30b496f8c30a5c330c4616818d25bf01640db52dd8c02180c20a4b83883e2e0a208c433082248a296dc29d0d714b663a5885310a216dc3f086010b2630c434c8e24a5af1c6496a824912ca184c2458522a5ab17240ee852325a7136c01852d18a4e14942e4861304910b162ee82c4a59f1bdc26f52cd8bba131a965c05100aa164a8c2d2ab23094b2614d8336a30b4614963d2ab048e09140ee84c8a58b455442952c3822e0474018428b80a60a2a8acc84f22b2214293cc54f24f14b062ec914aa57f40dc0a08ea2a57b198c1c052bb8d8e24ec46152b98a7623a28ddc91923754ade40588e8a56b3da41fe8f5aa567087c12252b18b7217242625243a486473a08fc48b023e148a957c68520ea05741495283a55e0e3494152af9e020e5479c52ad91ce4732885c7d122154aae10d81d904854aa63d187e8a37f18648df50e9843643a2953c1c512d14a962e8861f115e42cc20686cd1286089c2c284e50c894a8e1c783bca5431744311854901ba19144b189450bea11924b0c87f12c14a7e0e48968a53b086c30b529b8a3e15b294cc04901f14a5e2979295899a145a949c2ed081d4a463088850a51f08841c1528d8f2e0e0a8dcc1dd23714a2e0908246a513067478552878e5a21328abc63722ad4a161079142a4af495c119528387163bea940c81710a949fe85c8884a4fb06240f1495f838a257c8a1527b80b2446a93cc07f20f543de41d88c50c89412635686ab0b99119648c84ee885311942144d639ac60e3c87b4d63a0923f8267cccf91ac523a6474864499f30e3c67c428b8d2e0c2c1454f81839207aa6b1cd631f0149de22c8584a4eb02fc1714d6387163d1267cc3971e7133ae67c8d63072e33aa67cc38f0716) (q (ReplayFast.packedGroup 6 0xbb4140830c8dbf1b5c36f48c5a24e23148cc4c378c82093a473c64911ce08ba611c5eb0bee43fa60dcb5b163e10cc5a2490780aa1a544834b43953a2f3c2a28bc28e871d1c3a1867c800b001407f4b1b96362d0a4a0c25b128109b6136836a982f306c6708cf5056a305a60dcc2318360abc61b4c23855a0aec6884c0b9816308a029c053217d33fe2e8925099a71a440298286998f09d41dd4cb98dde0b92656c78b06d5319e01f8c66995321ec4694ca38432450a64fc63f0dca217a649c69105ae01341434c138596304a631c089189321fc4604633844a160457b4005800a0d449a48c63063a31dc00283512692318c18f8311197a334c205800506a20d4c319830926920c1c31f885f0f7a0e2446990b91892335c65b8c098d123022648c6090c0e4252631cc630c6718cc66e4c638c6600141a9860921ca0f8c84b8c39198d18ce319800495130bc41778c6315120a9a646c39f1861302e6058c37056e33d2605c2b91815322619b86b30ead321e177803099031acc1534c7d807a4442639c4cd100e4c6a622c4bd015900169a38005188a18fc32083e30892331a637c1ff04a131ae01f80b718cf2d2c13b4c638cda0a940184c2399ce308c15d8d4c98bf1abc1534c5b80d6019c19d40058c12181c1768417000a0e741f7864104a2330465b82b919ba1ff46684c458c12181c215909518893136177923e988b0f8c61c4c41821231da61cc63f0c8230e435283ff87fe2cda61cc63f0c822c945d38c3388622e5a60fc40b04ea09da609c6af181f01ac1534c0b857a305a604c03f04ed23fe86488fe97f714348434bf587fa0972541ca8317ea338415c8d1097eb0acc1558cf49507339c6a682af19fd24e685c83ba85fb04cc127428f892215a2002c9391506001406c8389069e0c34177828f0c820fac128428f8c7a190465b8cc1077622ec46e834702660504147933f05f924e6541800501b218f431f8641163e2d6c5a88939061a0d441a98a8126922d5c084873318ee0c84669493985da24e25afc5d717812d2e93f80de963b1824303863f0c8249c42244a838c12181c541839d24e12a26012867c950b201c3b84a8384f224e65a48b550c7e2d6c3208b1f232e2ba239ec43116b51a96219842f164d18ce320835104a516ce031935687ff10b45dc42fd8c8204cc1298c12851f1904099813704a631da060c64102d6094a002d35126760e24147800507fe00e413788b9117643f446e80c105fa31ac9ac86a518cd0bf699d9351051e00141ff8389007209bc45c90fd1176237418280c180f60d0c12c830d0c661cf49ac82df01820bf409d8c91128231f217ec6f326b218f431f834b0eb21d5c34f82fd12821d846868501197205a42b640c1a6b201ec31e85c10b6603041a58759127203cc0a98155098e33345fa932f16bd24e65418938818304cc0a380c11273190431e80c50262017c379863f0eae1a7c1498d0d0a024a6a39ec63d068e0d2409981470eb22c72319c63d0c8218cc0628071151204c2319c73d0c66324a39ec63d0c7e1bcc35987570eb21dbc1a5813b028e3232319c13b068d0ffe002828f06864d4499d83890e7a0c3449c8d31187218cc1ff8c9308063454024863d150a361c3428271117623741a487590ec22c769818d7e950b01ac16580ad097a35fc09f8a8287ff18f432083fe927318f43209359150a34b461b893907fe324249cd3590806344419889391ae2236c1fc90d322612a163428271117222ec86988dd150a307c58e8c0b080644c460d83f9066230a258ec3490eb21d84003850102aa4a6a542c68504e222ec46e863d0c8224e458e8a8507ff03141ff4a858d0a09c445d88dd150a0d2258ec63d0a021dbc0b2856c950b1d846948c8d0806343249cc6f30c7a18fc35980c10ead1cf6002935107120c14635935918ce1a1413888b921fa1a96352832718991a96351829300ca0cb4620463382c2334a17ecd1126ba3242002c2fd060a0012060c759069100161c49351051e0bf458e80051172230487e90d312721de443f8b4b18121a2c02380c10c661cf424b8a850a021a92542cd290dde102c83c82e7191a35b40049357065e343239ec63d0c82118427086a50e7a04cc09d8147191a0314098805f00e24d5c686473d869602243af80091a521ce637782e68d4b18f42b4873d0eb204cc1a5463380f618f42e085b30922130426285010eee15b4099816902aa02240308c7681833024023868b163a18cc2488c55018118ce3528461150a1d7c319850101e61ce2542c6a50c7a0d2c099873d0e7214e42a78c050e2e2ffa39ec63d0a0215aa39cc63d0c821ce2352c63d0c821384319834b026615ac35287399a5230cc377840b05ce323405a933e8d4b18f42a485330a8a2fea319c63d0c821d643af85691a5230cc377840b05ce323405a83ff82a24cfa060cc090922118c23085730c4213843198c0f0dde102c17282e701860304352875f09de246c1ff89008d4b18cc2e085b306961a942958a85097d1a96277891b12422404405873d0e721a9428a4a858c7a15242998a850dce3012607cc1f1a5a12f4694875f0696152416e8a849813303c3778d24969700141c480550a0a1a5423c849118aa2d2a002c38904de00141384b4b8d2a0154282847918121bbc45c90d3169530266968c4518113156342875d0d42) (ReplayFast.packedGroup 6 0x512e2398592a3b3134c8ec4b778e5a11fc5bb535782524d5a4b9d44b0a7a25caa26c10912e6512e2d58518a0070fe4801544981021282a23c4d30aaa4862a22c43d22b14be645990b3124a250c97c8514a8872134427872d08564bec11785ed0bea19145b88516a88317b43224b6f899a04245b7543f845625cc2f689211286473297dc8b3216624944a192fa92af120c4ab51f58a6a47d499254238a9a508a715ce2b1fa60ab47fa509f8c3e427c543543d8a762efaa1dc351282950e620d8bb8a86f106c5da533f8a8e4cfaa1ac3fd1ec5476e1b291daa867473c5a254318e662c2aa14d429171950be0ca8226a85b0894276542b833e482a4eac4e313a950a620d8bb2a84f30c42cc85dd21bd50962a685471779508e29a8bdaa8431a5488d541f9e8e0aac7ac541d80ae06faa0dd0fd052533d602c8cf4a8331534325541789024c844a1892116d9505621a9362a4ef37847a382ad1eb106ae0d59276a7b70d44176833680bb17940d8805ca4e70d44939436d86da4f6aa09c2b10b6548fe7c988491f05078604881e1247d50461338265081d255e0928956922b24544a4540f88362edaa06c2251cd5502e08f8364a81310845c9540788422e2aa02c4810a5a127aa01c33d280301c415353ff8d2a1a4c61653fd88422e329fdc42117094fe62108b80925324a445b822aa74b171c2db86e727494fde20f8bb292f715644bd53f582e601ec9f9c22503d14fc60818178a7df10b487f53ed8ac6119c28442fb80e60bea87fc61d21fd4fae2978baea65f187499753e982f205f408b8067006147c631291f0a4ef088493b5207a40e14228edd1db00614f9e21e93c8a7cb1edc3cc53e38aca05e29f0c68504ed4f7e21e92928ca30dac3288276a7bb1a2c13b449d890212729edc4352525017623790af25964bac02e520d8a5a48329ecc90b27614f5e03d820aa7ab119c2ee8979012213029e9c2dd1f1947d68fa8946a7a318748a553cf8e964ec228dc51b0b994f360e2822aa7973ddc6f082b71e8d2dae23f8b6aa7930bb496e53c78a5e44ea619c43318654ede26693b6a78b3a3470b81351db94f0e21a829906ae0cfa3f2c7e523851f8e3ef85cc88731f8c21c921aa7831a5423a53bf919222129dec29905bd463e8c7830c8e071c0c26f53bb8a6642729dcc10710c14ede2998514a44f248c4949227112d4ed61e385cca49710f4925497988a625e2278c8270be613c28f9c919113e47ca0a6c89302994ece4418878a7631f8c2218854a75f225c45753ad88ae13a29d5c7e30886214a9d4c80710122ee2135c94100c609aa87ac38d21e94e9e2ae8d42a74b029426353a3899a248448085a316c94e863058528a73f03ec15353818cbe4e029cec3310a511c9e17f8726a73722f441d4b7580b62dd29ccc0b11bc14e5e1d4939580ae0a229c9c18d07094e463f287df21091c9633386750e4913ce1308265061913b627685e909e54e3e08e829b06754e3613c830ca7174e1c34a8617103a1c829c4c18d073e0e0a9c3c6950dee1c829c2c69705114e0e37c8720a70319a439052f19bc24bc47bb537f85360b7a9bec1090a294dee03380a8a6f30c2c3935113a226108a9bbc1c5245d4dd67cd8f770eba3e629b9c3090e4d4dc614c8336a6df1a4c34a8598a6db198c3388720a6d701ec0bd52098a5e4bda08cc11924114da61798414a6cf1a6c14451539162454a9b2c48b0a514d8e176833ca6c318f42418966a6bf0bb419c535b8e9a149a9abc12d00614d463098522a6931c1c33e4c4d867e313419e534780f641ea8ecc55b23b14cfe2978bda9227131448984c29a2b120c68a45838a8211642c18644a67b103c1e28338a6771d5442a8611266b149429484830ae14a0699692810e412aa62a08aa8a65f4604981d0dd258145ae0e2916aa50f1f3494352d388a615e42e652bb81d603bc01851cb8bc206b48e5529b8ef61ddc81d523f823a0a8491f527786e249da93dc5b10b7e082a93bc1d1032549c60ea8078a4d304742439202920716d4481523f890e01e2907c067009202b2558c54b0a8e14c455849d58ae6188444b49d393a6275401849c3938a270c01851d98e9a48624f2c129124d278e4f189e5006127d64fa89f7006146f621d92b296f304942ae8b78a263077c2208246a223188493b4c5585723152872c61f24a122260e492688aeb174c44444d18bba47620c3c575030d113e22784d09adb18fc6b64cf58d3233d20f9c06903e509ce12c8272a17f174430c91bc8b2317742c8508786e638627f5c5270a4a122c9694fa58c8615344a489710ed1259e2bb89669bfb14d424085129b1701b4254848e9b0f087c32088130c5e185a6bfc7d1106d35de26693349adb15e422985e70fae17326b4c80b2635356e2b18d3e859f0b3c1434d318ace34fa4a8cdf71a6225447d282b71bf9353e21888370b5a08b2203c4070c2d161e311858694c710c49074a5b8a5624743898a5994b214bc2a08a5a94b3298c29a8a589a9b186c29784cd25ca491269fc45108a6028c2f284c09a6b159c0544d319bee38447da82ad1fd524762288453123934b62ef85929a53179c2bc84530fb6075c2e64d25834206744ea45878346083c2c34d1d9472116451f4d158232136c2914d1190b62bd2686d32d0e421bd44264d098a961d92391c55b0e4533d62c7847a99c3))))) (q (q (q (ReplayFast.packedGroup 6 0x1840e381e8aa3b087c30b551b8c2a091298ec7d723d14a46948931ca46303745b78893246154662ef8c2caa2f1f0ca2f49138dd2244aa8ac01f01f1544e22b84ecaa23188c0cf8226a777189c06e93baaa1f459c618550d8c5a185a90bd48f0a92485aa85c1d3087645d2a84c40f082a0884998550785da53e2a82c4592051540e09091bca7db086487f53d5aa02184c3018563058a4fb4503818b291a03b49ea9166aa03184c301856308d603c428454ff8bc6131a27ec4fd25e50ebe34d83af081e4b741d2879121f24cdaa7ec69b075d53ee1d18984a89b1a0ca2654f9843e206421f8414a9771a9c37794ba9c5753e47d182b51c5553e613482bb1c553bde77b8eed093236f2807ce3920da12648304e03a01e12647014da580763692a7bc68d0e4153d6223812f10aa184430a85290b920922a79c30d01fd53c69028329255553be6b68a56a9db04d40f454eb8ada30bc2b7527fa4fe039aa74c57b0709539e0e98240a9cb397409a8dd0a603431c0734fe7a6023f9aa71c2a703f603ea355c26304ca0cea253c6ab2092129ca70c5df08f5257e2ea820f0346257aa6fc21d04814da6018836526d1537633e90a90f660dcc90954db8592317a104c20903f217320acc20100960b640ac937aa9b31ccc29f88071a1225b4a6bc921117a2d94a6ac5a91069534e2a38648a99f087ca67508d843e20643eb908ca9a3135433e54cf8876425aa66c103226124be3eb892e8c9b193440a8d10a9970ccc21b54c988864522920c5d70a9a1da44ba8a8b283147d69208854a23f175c24091f490a7077c32cc243223e0922327c7d710a509b6327865904da09da9b7d36f0b3230c428285dd23f1531e347847aa98b16e41e88fc08ca3234c85c88a50ca15216a4282889ebf0fdc1fe8f5ea9871ff47bb4fc180220a9c03a85cc9e43007c00b80ac9e2b0c0c6494f0f9e1e0e541cb838b1e413c3e787838d07323f02787cf0f071e3c52a60c1391cb91e367bb8ec3026e39aa12cc78d0f2a0ec206dc39b04b21a1c13b8581089a22e445f88c110c222743bc81a701b621b2624c03b18920222a5fc0bf0816044444788d6a97b005c1778286a9770a4c00482e6a29b176c8a65399826601fc9cc54b984360902a5bc12f04ae44c25b7c9212166083c5b74a07814617943158467058a158c02e84c1035a25e40768a06834b06140d24fc3855a0adc7f74f239e463c5c1c68fc29e470e541c58f22a96b12142625077874e41daa59c4d90a5152c64a194af8e66145a8c3c20f230e1922a56c011054e1abc26243d7a13e16841eb54ab841e490a624cc4904e50f5e10783d7150d52a630f8a87081a251432452e58c4a4b92473c20f11cd4b96266852f25ca1922a53c2e321d6435aa52c04d29471a4414454a18afa15dc0df549fa93e40ec3ad9036a93f1d7c3ae9064a72b1e441c042338432073c2168232875f0ebc9ca549d80c200d409a8088a937081405454998a7a478aa4bc21f10324232a4ac225034d524e6658ccd0c2d145e49088bd0a2d4cde69687ca9e2300f411280de9ce30eac9b34e5385724cda728ce531e2239440228e709e2300f40208f10a92303ec91143c18fa20f02a47c61b0a9219222f4c96d12ea248454586490c9617a42ce8512a91b062c0db548b8aee15ec3e5548982420d4412481770e32077495d45a38b46143c44b45178a32145c2d491dca8ff0ddc1e2803104f60b7a494c53d124a250ca3f8928845f14f4a3d88b3128608baa43c8191099521600c8015070619ac153544d89321182a20c13328a62f0c2a88be8a16f18b43dd90b6a7b3187c8a552fb901a215c3aa8af4a4fb38949ec423197721ccc5da422f846208bc2d09440924b2484859944c916722cc97d89250b3a1462494c6490c9617a449451e38c3a1922897c53d214344bc4a191e280df01bc93e44718f7e177c2384ca3a142328a934c0a524d147fe3ef91fea70f13dc9c351118ba64442907c151241d422e316908a9513098c54452d583b24b52435c52d10d54c76142885294c710c410c81090a7a298a97cc6d51005298e531931d25f1520e3dd8c2ea9031ba426254798f221f2a8fdc47f0b5247ec29453b9820a4ee2a30c61d0bb2251c86c8945113e209c1cc91809a9f086445e90b31016353a9bec1cf28c1478e084853d28f2192c2f685e90b3a08bc8f1937c92531684494547f8bda1922494c1091252145aa21c7d728e1495e3eb91e58eaa51c24b9c1090a7a51e4324842b1286215485989210e5a25ca2fac84f0856042429e94430b4216748f285f524ad51f68e8946aa8f714f489754798a7a19248978942a8ef1b5424284bea8eb1d4c29453a58bc61b8c40193a507e551ce29e81090bae254c240894325f224844b55471887a486aa37c74b1a213e963618fa4a8db4e14186546b92861922a34d0dd03d1519e34987caa8cb39240a08ed8a8c715f42bd838285ef0bdc06b543d89a64d92a11d43d28462f12a1ec54d287942262a9922c984717640e284330fa2494461185ed211151863e89088a8bf177c6d3545d8dc6130a997c5d9265d516e90a8996a8b3020c8da512f924242cc0848231045e16ac89754578b0240a268ac55d1a29515626b80d6a49b15e4926539ba736250aa29d453152a154c5e254538a9e153454f5451824a513e2ac852589a614928b0c63d22c1) (ReplayFast.packedGroup 6 0x43fc5078629143e083c21990e523a2308c92185d7128655f46ad8a60a1ff282c107844b14ae433c50f4a03867a0bb45014a0b8a2227aa225c511089627aa4f0c9b90842277c1b689e0889718fc2258d29133628fc4e7925b135d266e228801d005e177c3158c2d2ae21afe3158d2c8897273c28887d70c7e112caa885df143e26bc51f81cf24b1112e3148a3b0dfa216c5058649128624843eb94710e5a17a409986371ada356c0e18a1f1336292c51a84810bae37f42f789330f9e1d8c35f844aa17f10f440c863f08aa15e49e48616941714ec52545118a22540a4d4c9d10bb2356c4d345119476092c2888819249a18ac4be862913524f9c4df49a99a7e251c86c8a0b27ce26a26c8c19f1f01282e2ec8a0b1f024f9c5014a0b833e4f9c50545119c36092c31484550af2361c51d86730cda1d5c42f89cf135e294c52b8a4b1a7e1764403853b0e66250c98d90671b22145c288815f10d210dc50f4e1b8e2e03fa69fd1272af931063eb885b23d129d60e281090a7a22cca1f49258c3e083c29e810911662494aa74a719c360e346e44a6f8a66487a531c2d5272d266612581d3133127fe97a8b7124192666223928a925f092c94548718496549a35ec07f0d7a178c51a436386c6560a35ec45108a601ec03f9481146917d603f807d13fd0d8e52183630d7a28ec8cf872d10ae20343eb85f5125e27aa1b1ca3b0d7a290c29e836310e226bc5318a530c3a1b84698899913d5298e5218363135e176435e8a3b0a7a21c422891ef147e18649228a63128627ac45e91991333287cab785e3146a26644e745838ba2160a52dcf5f1ef121c64db8a710a7a21c44ee4a1b84324dda438c2151302106c4a28a1b081a21c48b1841f14ce283e53a871f141d21c62288195033e557c53648398a6a14ec4e8957513b11af641c8a5b14ad112e51d853508961cb46fe87630eca133c36186bd10e1296e1b189af1486273c20f8a53229210ac8c1844714dd26662288535133247bcabf483986c628ec228880b148626bc4d285d9107227ac6208a1f0fa210bc4e786292572442c5258a5314b655d48f78999146931063208a4303be55bc96985e3146a14d44cc89ce94d3250c9044999947e067c85f8d1d083e294c45bc71f01fd20e61b189af148610c410c85d921fe450c85988b71286266451d88392102192c52d957686c728ec5348363134a31044f581d329de290c29e86291a63516c8cc4c41948614f421690a094d30d8c2f38a3b005600944d28a1f1a5255bc4f5813104a631022cdc59b112d27d6900922493af114400e802f005600944f891ef13e918a669889d70c52188c5344a6188a229748f78a609a631874abd436394761144521958114a647bc51f85730ba218649a58a351a7e356c698852b1472292c2668d69248a53bc52b8943128e070c0eb9149101a0fbc42b915b12424a1c50f842b142e16a41b1534b94861144ac08a5323de28fc30c934b216622f4ac3958513d5561e2f3956f03a6287c8cc94eea697290c29a934b147d561654686e1143e075ca77558394a6560620f89ceaaff107c529557da64a19244d8852b0a7624744da557b8c3e18644ed557983a635b252dca3b0a6a14ac52d891d14c155de2288a6b23de29caabac567123949be9378f989073202c399883894d3114453455738e663c1a537c9b903ca114400e802f23de215c4f881b9033e09447854a6994de47bc53449db88a20074017802b004a274c8f789da93830f8c4e04445888a45224aac7d710b62552ab8c7c3036d4b4e2ef87db25a5557e2ef955e8b2717842c9524d8c82087c926555b8bc2556aa52c2d7294955be3ed864103be4b4a323c20f0c8e489283fc5d720fd55b604d817caad718b461653498e224d2249ec6930cf9236649e88d88d031a0424c8044aad30b4c73850e38ba6438c88855678ed62542ab2c1371b395016738880288070aac201490f9b9e0ff46e94515890211642669405121e14525b0cb6108a247ba8d2d3d10b3e46925b0c5df16c1558e2ec910aa57b4af414455618e66535a465c42f0fa2232c8cc555d8482184c6dc48cb91965572aafc7c30b2d55760e48362a11b10fc0e9821f211a0922aadc1b30b2d55660e9824b216148c62999230aaaf074c0908240aaab087c8a2843f0b96525c1225553825e46f2a48c1bb1e154ebe0cf9110a26b176c89a423384324ebc119524f8d32493a457d11929210ef606e87d12452073c21988af116210344798a87071a0ef283bc79120ed41ce0629072a89b00eca265551804a00bc0f192d2aa9f08ac4a185a10c8922b604188ac90d71164435554d9e660ae47a9554b856e3ccaaa4c2b91f41551e2ec8888aa8b1764aa1c1c922f52d868f787bb0c5a1a545b05541840607d42e645758106067c2ba522d8a9248b20a6c109124a0532a9fc877010954f62e683d3273d54ee1fa8386a26f17846164045808a44da141c05707520a0aa9cc06903f602a2656c185195905760ae85b2859f01341675537809e48aaa9ac5c7100554ce3ea83828f9719c43e55531892202aaa97c77b1ecd54b69028964aa570d3c18655299c5a126482d5527824244c2a92c25704a6074c8ba5523a372173228cc4810a721462a90c80b1071547e3eb885b0c9a200a8eed1dd1bf916160cf8584a7374e6c89352878c6a2db494385ae838f)) (q (ReplayFast.packedGroup 6 0x4844d589c50ce617a49cd47e78a5e25f410f95030fce10ac3f6c61b08a2092c32489cf135e251c2ec865921b222242dc8a170fda28fc3e185971373065449647e78856087c29784512ab204844d58249138a070c33989bf100e496451291ef144519ce396873317460d64501466d8a2e51aa2f4c52f0c36167c2d4864516e22d921b1c1eb14720d8c2f48a2c8be3208439045e9845e17c4339866d0fae28ec297845108a651c439687e70bce505c2f48a350ec6028c8ef47e78a5e186c22884530c92505c2f48943128e1d8c49090d90d762db42d5859d135e28d42f187e68ce719b451d8363146245bc539852f0fae18fca38919d0e5a505c52f85e30ce655444ec8421141a0db450c46738bc6114422980a30ffa1312336ca4b0ce619b43ab8a3b13d60d8c4dc852f0c3619244a18921252a040c5168a5723a2287c4e9d43b01fd26e651d873314ad247621a933c8be327ac51d836303d608bcaba8a59123a18dc51689ed137228d451c8a57143e12042eb81cf08661f449048943216624cc2f891ce937355d44dc81c50bb228d451c84810c3648244a190b3124225ac08193c313fa020c83d49b987d226ba48eca392aea296451d872d282e55d451a45f58bae48344908a68845f07ac1b18a3b005600944d285f50262274c48e89d713721cb4117892913cd08be3968a3b0a7a278c3eb885b23ce10ac11789ef13ee4a545b8949893c71cb451d853d125227bc4fb89f9100e26fa4dcca531372278c4f389f913db1f5c42d948693c727b429e91e313c6250a4f6ca2f2342299a4f1cb6f139d277e1a99414937314f44dc90a1085603fc1a9833d05da28b24dcc9b913cd275e29e810913de279c4fb91a113f2201c4df872d1373277c1a989b8937f186c266899529ae20d44a1859f0c8926e6176801d005e00ac0129415067a278c21591fd132e2a2ca4c491d93a600940158131134a28ec2288453123a15ac2f186e3098a01ec4df81091042275c4f789b901ba35324dfc8210a7a26fc4f789d70c3617444dc864501ba253c44a8148937f26fc38a8a08937f48c438a89be923b14f448e89ed0212094c75e49ed9042114400e802b13de275c4f6845901f23a544dc49d3947626944e989c10ada009401581311476269429e86730cda27cc77a88570eae3bc439989f913e2299a4f9c9f314ca27c61298a6e93a704244f549c18cca19cc39045f583d6270441c85f51476269429e8451003a114c0158a3914a6186c8f78a3f01f2273c2e880dd0c8a25144a78919112a4eec68e8a350bc6274c37184c500f60524081843b13c354948de49d394ae28ec339866d0ada1d5c52587331d3d270641c85f522da294a2fac8210cca19cc2fa87209367217c7c949b18fea3e422faca3b06c626945168c410c3a14f422884530cda00943248943128a248445e89190bea287c51c8a5723fa133440394d7085603fc39682ed06a60cf419c8103054e35dc3728a350bc61314160918e9353178c26245f58c8228ec4d2853d003a0094ab784371a52178c081856b01560f9c00385f5136635dc4d8499b899a13ba225c61b18e507ae22589a5089607ac4cd8253135126d63e889a6935328ec4da8109135126d6012844b0056266c0988a3b107226a44e089b518ee34a450f49c18fae20643148972936b26a451d853d214210cc52b49a993d6266e41c84550af2361c52989cf0842093e1f78a1683d726bc0f5844b1072093c4cd82571155266e2ec8a3b0a7a18a4322894721b20074017899b0372112c01280ab1072093c4d487590ade26d40e489d3138245344e849d3a27a29724e0c94721b236424dac01d005e00ac0128a211386288c03f819f1b8d26a600e802f03720094055802b135228844e18a2300fe067c12b8dc29353176429e86290c8a251c86c89430c6e0074017802b004a07244d489d313a227642b98481188224cc3e889dc935307242ec8f81033e453452e41eb83d6112c12b41eb849e178cab788390bb228ec29e8451003a00bc229802b004a18a44cd8645128e43640f589b513860724aa289a9137526d62f185d908a2114c0cf8a230392551450089a98dd21f9e262807b03dd07ae85881c303d5093e41c844b14760074017802b004a04c4314899b049e06e44d485e3136a1f9c4dc89f1033e3c2c5308c9710ae1f5c4fb89e12aa11f9e2ec853d0c5219144a190b308a20074017802b004a042453a81c528f648bc75d8eab0e5a10ac10789d313b216043998ec11d8627743f3921a9353176429e8645128642cc00e802f0372093c01280ab135207149179473041e27424d4c9ed137227c403f89a8936f1ccc3e88834936b158448e49a9833e370a225c44b1071269e39991dc90730d8c516451188564892225c9a907d21444128801d089600bc4cd81b9141626a451d86730cda20e42b28757136a27744d389d90e66270478349b5936e29b44da925b14d529b63998f07135e067c51f49b7936e496c5364839941626a451d801d005e266c0dc862919fe20e44d38f03138334944e04cff9a7e25144a3840d21b226bc51f85d1041e0714a88819f23a607a406c810300f605d2530c9f9147619cc33687572ae627ca507c6c3231526a62258a3b003a00bc01580250c52282c507883913ba270c21987d114c2201c47485d7135129863148cff13b5283e505844b1476) (q (ReplayFast.packedGroup 6 0x30740a08c7f00c202dc430899f0ac605da36cc5790afa08fc961824c852b160458641a584d2346c62781bd0712022c67181e5052a327401e8225073a0eac68f8d33030a06943c58899113a1e24443887d06d6448c1fb8c7f1a422d8460e81411e2200241978085056233f214ac1bd01160ea467141bd8afa15ec306860f037a29cc20b41bd8db215f40458ce30aee5074627857b0afa0e1468f81bd1a420fdc64e8225071a2bf20dec57b0afa0e1468f82691a36022c67181bd07661b6462783cb19fa0a540268057183a32741588225071a2bc413d8ae6852b313c1348d1b0116338c9c28a6905a634ac60e8141006a0a520dec1bd0db2313a534c2d529451b66045828b19c506f60458ce3037a3074141c04d05a64e120dec0d90af615f41c28d1f04d2022c67181bd19fa1b6415f8a6900ae51b41414a698116338c15f82691a36036464e822515e22b9ca3682bd002a317c69548cd8aee15f4a0e46d98116338c15f8a68837b00d41348d1b028215ec2be83851a3e022c67185770db20e345348c9d00ae0fc40de46d984d2346c158807b0116338c2bb85bb0b621b644668b7521b62ace27d84c6919b34ac35182691a360ac40318d2309320224a0d88768db3022c67185770d221b6416a87f7272e348c5a08ab31a651b660458ce304c215ec2bc857716ea436c85390f90e1a1b6214ac2691a360ac4031808b19c615dc14a88cd10fe0224248849921b6348a539c38307861052134c08b19c60c1c1344a698116338c1c6838f193a53f469942698116338c134910701160b3467142698116338c6998269059a022c1418ce284d3022c6718577193a0b3485d8d230b0209a46958cd321aa313a134cc9d0116338c16690bb1a4616041348c1d0aee16ec2d886bb093213145bd42698116338c1348697059d09a6045830719c5022e0458a691939022e5fb808b04d229cc0ab8cba98e7013ca104a7384d2010c5398d2b0d0a0e6c13b88c10ef2022c6398c771a46011424a8d2702da32ea63bc08b01fe183c30585790afa013c6568cfd04c601ac95d919098e72fe4134c04314e634ac342839b04ee22e487e808b04d2348c63b8cfd195a0b646394cad94e634ac045804f118624ec2bb8d1b0d2a11ec24884b30d8e1d846934c7394e634ac35182af18e64d7463f4c738116013c6394c778116013c163806b16c202a2363c685055e1a8c363426981fe010c5398d2b0d0a0e6c13b88c10ef222fc44e88b921fa022c134858110da01142488c7705520b641638cfd0d464d7463f8cad23d601241864cad81160b1c16c8a7304d227e465d4c7789c215dc54d80b11e4207940d480dd2532313a534c08b009629a2639cb6126f529be24880b0811729cc60e8d2b0116126c6568d26811734ac60e8039057631dc461893b0d0a022c69786a10d91022e6958d1d0266307401c82bb18ee230443f8a6f1a36183c2df8c7318fe01840458cbb03ca095418f824898e729bc68d8d2b183a00e415d8c77117243f46394d1d983a00e45378d1b057631dc460887f1a3a349c45c90fd195a02240308c7318fd347624d808900c2018c63f831919f929be60e8039056e31dc45d88dd1a3a349c0a38a6f1a5e1d7c1a54a6f983a34746938039056e31dc461893b118221fc5378d2b0d0a1d8424d86c714da1a8c63f833319f929be60e8d1d1a4e051c01c82b718ee230443f85770d5229bc131801b19fa018c0448491092e531c6914d1d983a34746568d249a3b307468e8d2594e634aa68ec2b7007231dc460887f14da31fc461893b117243f43428c511a5e0ccc4a08cfc99ff1a343bb86ea995b15dc24884991a4613ec9e04c77a0ea1a243428d330fee34aa639c321063234bc2d98cfc989b1aa45374bf986a203fa5fbcd330fea34da5b0c20519752ace2c08c9c94e71ff469b4a6f8af615e4346923694db018409d808894d7182c2bb85fd240e11da534ccbb0aee15f40fe81b894cf153c2a98bf894cb29942a58547154d2996552855317ed2986248922a88131bbc2044a5f8dde02ec204c5b321d60b9a203c409080d29763ef912887030fb41f3838088c712642314429885209da52cc5cb2989169e40c944481b7010c06d45a38b4e168a51dc43f292d28c601e9494945f187c8c347ed8ba21fb2512c85d16c1288e30d922c8b0b17542c245838c36160a510c30321f50e4e1c98cac943301ec6d244fd82aa13f2022c68700891c0e026956880a70c2c02940d581aa1c0a238c62b08e128362b393a494171aac6264a098bb6422a31bc6372745194e31086529407175ca0c4a018bb246024fcc20505bd27d630f89f493ef074c98c918493e7206c8ff49f180aa241c28292cd2455234637788d105c927be315944a93db27b44f78fb305663f4a4f7c2af055640ca4f6cff51fd20ae47d147cb8cc21f2a4f3c52f1565278e13280170056033c96349d78922123a4d5c6ef07fa0b92473c61f11cd24be8a285cb1bd9226e3aa94f4907f111c3aa812f252253d441f91f486bf02dc086835e8027065c0094839803a0094055802b01f226bc51c89cf134a226c51a4673a0e219cc83047ed833e46fa3f3c1d3125d19ce2c08f2e86c7172c32c422f8842294a0f5ca4306c607ac41c8a57043e42fc07f41eb907207ac1178363147228ec339852f043e540c21d87ec8ce71f9c4be95590876) (ReplayFast.packedGroup 6 0x16f4181865121761ae46838d190eea288441686331a2d0a1e134800b011618342bb85fd19be0ae415b8d0f18324ca468386f9050e13842728d0b0eee53dc3fe87f710610a1e1c48cdf193600f4345827711821de443687f71a2d09a61438367049a002c0458389110e197c357822511fe00f430685bd04d20c941918855114a33dc6798c790eba04dc8879122914b16fc15483250c1e0c8c124857b0afa0ae46478d6f224622944428a892172013c13b868b1ae909a61d9893d078a0f2c674826919d924f61d982b9078a0f2c6af8d6f04d30fdc13448ff91fe0ae415b8c3491ff305415e8cf2910f0a1c307836705520934005808b0c1a16f42df83250646215412483e3054e01ac4438865044a2292432c57b0afa0bb44329310914b2bcc57d843315c5221e67682b7184d2196132857b0af20bc449e42878016022c143865184ca15ec2bc86f90d2e19f2143c3670552002c04585770d5e0a1c15e83ab1b12089418190bb15ee16046ba428786ce0aa4005808b050e08941d58c3b0606108e2bb90bb15ee160461542878cbe0aa4005808b04ca15e42be828686cf0aa4005808b04ca15e42be83670846197c3578cab057a3034143c04d00d6321c14344238016022c1b382a904ca15ec2bc8423181a0af465586910df219f2211c2650af215f4026806b00621a5ca5e436784ca15ec2bc8c99057232ac35786f922650936005808b049a0d9c64c842305561942211c24d05c20d9c64c842318ea0e2413788bb11ba4472328c3271935108e005832d01150d9e005808b065a0d9a1ddc2ab0ca10e863fa83b086cf002c045822507420eec211824d05c2002c0459123110a42e41328c4d06ce25643598cdf0572343a1b3c38906ce21921ddc3a1049a0b84005808b0712108c891888521720eec432c32719bd108e1938c7a8743002c0458265189a002c045824d05c209944328389055609bc45f82e91176237446090c9117243f488e8c8f0d460cac30785bf04920e842118ae5085a435a432cc79224622144648c4d19e61b66159934e849b002c045832b0499195e86488ec849b0e74005808b04ca1bfc32b83890b7a16fc196832707ba1b646818c9b1a0231ec01e822507ee093489146d98c1a183c20988650db2329418183f7076a2d8a432cc851ade0e84392c2b3277e4d3a36cc2250db2320c1fb83b516011b66112803d2246221c86482e911c2108c88e83f70566357a32bc57b0af21aa4348867c8743329c63e8c8486cf4f8413b86891b110b8601f803d193109762bb85bb0b6250849e0804f098d002e1b3825d001602ec170834301b215ec2bc8ca5044a0e846ae81451e22432447086f30cae0c3414082610cfa31343598d5f1a021d84159834a8caf26f46b28c4d0eda357c3b08af88743002c1c48ca504ba21946ab8225007a02ec06c86571e22221486282e10ede1b641d0856309c213ec6ac87251abe5134612816d19851c9635483ed19fd0e8617083430742357c6268261061a1c921d0c8c921720e241d093e119d10e86379857b0af2098434b867d0d663404159934f07411b6637983430af615e453d899d061a09e41408c4d0cfa29e46af86b30566340232bc13707430cd464143698ede4cb212ec36904ba002c05d83a11ac232946808739007a089446988d711924324a098f112246309466181331906019c36c43a1873a0da612e80bb05c20d0c1c48369193233dc432873919da235c19d90c91e2232d4099823f04a50da61a180d905c209741c4800b0cae0c342bb83a106d2229415582b9056e345c6878c19044a4ca457b85811a0d22961c480bb0af615f41dd8b3b11720f7c869838707ea0b8a32bc0bb1ac2340467487390556331a1b4c00b01760e246528caf0e720e741d088d3193232c485c8c08852f1a2413b425d80160e241b4829707ea097214bc2250712219401e80bb052e35846ab873911ae4324891832f19050da60058ca506cf0b841a180d9073a53ca14bc57b0afa0f141c3400b87fa036417082970686002c64d826306ce1acc2bd857901fe53cc140923686cf0ff414b836918ea04dc05d82e321a6236c1b38cae86d30ff414b80bb0016326c1718c9521a6236c0388333195e0b841a180d906ce04cc0a08c0d0db253ca1b3c34d0eba32ac3fe8cb2852f0e2412e424d91fe108a005c3fd071209741c483fd01760b8c46988a51192002c1da828d05c20d0c6538297195e504c6068c95040a0cec11f824c852f0e241fe80bb05c6234c45288c900160ecc4cf8133028204dc6068c75192a0814865400b86ce0da40058657052d267e1fe82e311ae223c306860f05c20d8420b833518ea0194087822908922124659424d82ae09324acc57b0af248e24a6c23f04a1226635390d68ca30acc679426d84da1944175487d8726439c46a82e28db30134169949a834b1d649bc408b834a022c6718295861603fa134d113129906f6a0982b112b106960de808b19c6069412fc27f01fd06962bb857d034a06e46278c9d044a06f41348d1b0116338c2bb83ab1a660a546918b7521b6097c99484b305a634ac69390bb0ec21c5c588425f8aee022c6718c9d189e08940de839d1a3e0eac69982951a462dd427090db0f16061412f803d034a09a468d838904c230740a080e9110a2204452836b07ee348443e86d9197521f61348d1b189e)))) (q (q (ReplayFast.packedGroup 6 0x2f3420c88b715912c8630086110a112b862a98d30959f23145f34ac9883e2f9220ccb0d08322ec2562c74b07de11a61708d10883311a41f4841881db03b426b8223022e0bda20cc469158a0fbc5648b2f1c52556421d95250c3e040c0978bd72ab22a6c5f18553159e10ec0e9821f0c82179c3eb94710e5a0cb432484191286518c4908b210b992b3e5f18be729621922564cbcd0e262b22562c46907d211a45e68b9f158a2b261f78ac8958b2b148b78be6958b187c3e892510822175c3968bc10e26511c5f1873317ad269e29481ea850b134c3aa828528e111a65868bb108d22b144d34ac9a80e2f92562c94b07c62e2c9538b2e957714ec28b40138336004a4d3cbcd08d22b3c6158ae108422b241b68ac488d3269c55d8ad708d22ec2561c7d710a911a65e68b9f161a2ce410f861f224e251c47b90d917ca10ec32c8ac3043e10ec32c85cb0b9216e451e8a3f17ce1f8441f8ded18822f5c3a78be311fa421c4858b670a76551450791b515362f0403d856308d21302561c1d903ba17242dc9127128e43644a188bd0fa2201c41a8ac316cf0fb45a94ac38e5a28fc51e81c90bb255140f78a9b00f6020c090945117822f5c561873306b22f8a59cc251161a309c59c8c3b165e07242ec91d317ce040c3f08819147e28f43eb88550e9e23f48438b6701fd30ee5979127128e43640e485d923a62d4c081954503de2a6c03d80831782158c5fc817a967310ac21e8b38984f308c5974ba981e633849a94b7f8b9245d259cd18316712d9e84c871d12152aee5868abb134e2d9c5d4842116fd2d9e893894721b2551c5c54abb934e2aec57084211591269e5e68b0d1856269c38f8b66934f2ec438989a717ce45b42fd8b2e934f449c4a18c230fa2204c45e89210c5e28f451f8be3165e087c21d86590b7216fc2e481dd03b2361c8b091db09962f5c61389a702062f044f0846b013646aa615c71f1589309e3999332984b40c424c8e168bf717ec8c14b6ba76e2dac2ce91ba96d74edc5b5909c983b201c3e881cf086622d44c88993113e23cc951882690d345442f78868941f176c0418a0e983328a460aca4f083e272a606c64107060dfca3187972a39194657f8ac7170e2e345c2942b1715068632881a1156d30265c08b91083e2bfa5fbc54126412dee21d874d25a12d8e301841696c33c341cc8fb8968f320419b4b418e1e1c4c8f790d100b246c49154b3b9026105a58dc49904d52c0616186af28012bf63a183388a43114c22a852103d52bee1b889a095f3114c22a81eb0abe47da368c7470da21e12319c5b52a6916663198027002e18b496f85990bba48aa3a1c74d03d61d0a4fac54113e92bde2bb950c95e70adc81d437b86f60f72578d41f1eed2bbe90292c695d7150c573c45909d91666316859895c7012c0db4a7b8686051c09d94648fc31d443f0947094f3372c1578dcc94e707142ec89f494b7154c923907c9443073c51749bd804e4c324cfc40f251a10524ceca5b1ebe0fe47ae484f8fae0b84427495986e61e6249ec62b2a310b46301860107960b42078c6130c0603c42ac81230a12013c0ba48998a8e1d8a3dcc7b91131106640c8418914b22f454591a48297052c57848998bc61f5c42d91ae8df716f437d90d0874b0e949b34887910e04fc0a38dac910f374409e8eb490cb3dbc6ec81411cc50b461e2841882ff1a5c18382cf09f60b42042c08502fe16ca168c30721b642ec16884c6902f1a1415d907484d70ad4135440981760ab420447c98f5e1e62135c03504d51de62ef85cc879b0f342e6469b8f9230c2211c815102e242c96243bb84c6099419c42e187760b8420f842284d353f413446518346067456b4633802e45a2211c2e1077620649fc440183fe3c3a1ddc2e110320d2c57f43a18a6a51621b3c54d28b10d2e20e8b0483430684586434784324fba170c2e1101a2c4a170c2e1101a2064a0742e1901a2e42143c61f24f109f68ae820a84d343e434d9336849b077c0908248847f15f4a7440b1847e057c129400b81620d2c005808b049a0d1c1d0424d86ce0e24134834b05c20a1c13788c31276093413e8d731ade1a1449f427d849a16f4306885504fa02c4134834b0016022c2bd857d0802108c1d9829d07760e1c1d04423853a2cec151860f0b7e0c945a3824905da2c6a200c269069609f4005808b0df209942bd85790afa19f434983b1228e0e1c1f683bb85da2cea13ec367071209a41a582e1050e09bc45d88dd049a16ec2de86b90776344c13e8d0e87770d9c1c4826906960b84143826f117243f412683bb1132435c3518d84877709a41a5800b01160ecc1f6886516750d9e3fe80b0868f15ec2be840107860e1a058c24d071209a41a582e1050e09bc45d88dd1b260d241a3875d0ebe04cc0a08d8d1b0230fc66d82dd097a08140584287869633ec1a5824d19ee0d9c679875d193209a407f8287044a2bbc3bd871719e2097457584e519dd0a1e07f834b049a33dc1b38cf30eba326417082690016022c2dd85bd044a0a1c63c83df064a1ae44324287826e0a1a1b3c36706970fb4134800b01160c0c59d4287a24644341a54269849a002c04585bb0b7a0aa4134828705620eec32883030d72324c61f8c0d044a1fd42118c3a87770a1c1dd82ab06cf1ff467d4287850e09a464d82a9049a002c04585770b76) (q (ReplayFast.packedGroup 6 0x39ee73d8e4d02863bc2631c0390576126c63188169cf704f409a8e9e9c873b4473d813d1c853b4609a81431da1477e2a38a96a1770c0c85d51dd838a17648e94d218c3634821e9c3d107a51ca634b830b0e5103de84280f6a3b7279c55a51bf80d6179ca7151bb835e139a8d7c07713e1118e01d8462a35726a42b451a58b6a171c99351a38a6615245ec42078eaa07ac1328206990b1f5c642519f90221e648425193809a0a228c8c5df0f62200a68dc1d929712da622984551a3529ae00c837e8e1312e402786eb14d64cac25340fd8342194207bc0f70e1203f246cc71b16d11cee46c873a97f723645fd518b82c24a624fac5d713e915c62488570a30f02bc6f7c0691bdd44f6031913c98a301343b984bd0ade02b4628943ca30b177c2f190daa2d30684563515b83a609228acd19f063e452288bc691222d29962a88a64a25302ec89451518bce0fca3bcc5770ef1081e195842283ef081c0fb85cca29b0e743cc51478c82548a074d1b904910396072800301d1450e40187db07e544f601a8088a277434ca5d510f8d5e200488744bb80d601240b284baa23b124423c4961893225823fdc03f0ff500060008292903f02ec40f80e698a3019c88e4773897a1dca557c20126110b2e03582cb155d31161028256962f00e45a588169553139424b8b168ee71dcc55446c785721a1435186c712b6257487e88bb0526000483a496180761a0c536896118a10f4e1e985cc897754e405684ab097654f2557c04902ca3112552caa514cf152453349e793ce2aba899c00901110b3e34b8307059d038605b813901c144a6020930108c144760ad80ac95531aa416b91a2954b2a942a38aa881c31254272868301c12a96557854d1549444634a91f8a20f441c4404ca994da32a493a510f8fe23f02886c0b7026a037a2b5c4910ad5441e8698934a1ff2fb42198ba0a1f701249bd50f5a8622c52875cb05162a10bc58150d78a862ab286aca7715a2020456050cb80c252fa218cb0508622c5285fc4431745248e2188bb6903f438439c47018e02207a44bc4cd0e6614c431c889712462644a6a8512a16329fc06e8b2aa14f0ac47d350a38ab2134ca0591609fd710d49ed82a31fd542868968b8a968f0bbc5a3833ca12b0d6c07993e2a12310cc9be4d03868a340a845c1a322212ea63998ba8a10f421c54080831529421e03f807d169941f61188bae85eb42a417a48698a6e21a283dc18925bd21a62ed87d110d1418686c888890d31ccc24088689feb1d049b0465983b2086c32c4feb886a4a4c1bc90849ebf4a4c1b982ed06a61c4457e4f2f8abe2dea55dc73315753c8646982e6979b188c3138bcc9e0f0a7457e4d918e5a0d446c842f585ea10524fbc24b13ed26fe29789be9d8314847f54ebb8cca464a5bdc12f16f5118e341846297f71d6c5fd4a598b7e29625b7c53316dd19962298664902f00e440b4959903625623e4c7d50f91161631185849ca71a1472949ef8bc227ba39fc7450e7e1d240f5867c9d574bb4a3f44a78cbe129a74ad41123b538ae248939893ff175c4ff4e2980f638aa6e3c26529e1369693694e5027655926c9c979098d364694982ed06e2344419e4d8786a64d7a6c2c1371b8135de17093ce9a17111c2114c279c56001a502c1b103ae11040ff8c268a3b14742e64677899a281213ec1d30496233c13e46658cca19dc6854d759c4a21524d3c45308aa269a211c42322b12d063dd912d0e0a2d026b9d21d23dd23ae42d87d70db61f0c3d888eb08d1046608c93a68db7177c3df86db100535860f5863d25a5357e2eb914a8f4f0bb43d34a058a5a28124f7c1b113dd3576207928f0829356e1bf8e189ab31ec43df8d3e9aaf421c69fc90b28e134de3eb889a96ff10ec0978b7f0a4534ce2ef87c32a1d34be21d91bd024e04ac9e4950e9a5715dc238862b21525342693c1ad0362481226ac7d921a242a426a4d1f8a5e347c94b4d2588de165a691c24b2aad34862a094589a3f2dc43244d1d90ae20344c64d1b8a4607aa236c46d0b2d18be1318265066d0a4631788570521345e2b1947689af03cc08a84d705e6428a4bdc12316fe25ea28ac5d30a5a1452689c1eb2585344608e92c3257609fc9394d0f8fb21f549a44d0b8e86115492f81ea9a0f183c1244d038a8a020497f47238dc6178c39144118fa21042680c34f271933fe13c82ed2a5533f6097852499ef08940a74cef843e10ec84a4ced825e542a429c44110a5338e10f843b0cb1337e240852d124244ea66dc71d26a51e9ea01935e877f188c1df87a70b09334e38c8382998f111c65d92ab03d62bba65dc447113604bc2e5824696d32da43859154995f10fc8484cad888e0cf2655cf4b1ee20ad46e84ca780923c8407c4c9d804207449114c9b85c251ba485c75503d6242a649ce2515e928ee3eb8a3a991f0fa45d14c8783464aa2642c5e31005320e091944e92f7048c4bd4a0f8a6e283a63fc72d18fb4d8c07f411b823601e24f0c819087a425c11091da849b10fc4f041e183be093409081e12a0225925d4c53125292b261a88ba8922f2b245d84875941e020c43a89168c8f073c91484330fa243d43234c7b861239aa63cce8d1c9e04fc7514c77802a545263ad3350ad9313e86c9542987704bc8984c2b833a44d2613d2ab240a091a5b3c61f24d52ce638a80fe8833) (ReplayFast.packedGroup 6 0x478407f872d06a24d8a328cb8f11122e8a2ffcb9311122e9a0a5c0c312fa0d6c0a59437171d052e429861312fa0c3406185ff0296106c328881b87ce2d22328c97d083628a4516819d224e250c490861f12d223bc2d5808317562de40f08baf20fa2db45d6414b8186214c3099127128e436447b894307ce052c59f881b17122de438f8651170a50940418a08903725f45c0880b1426285c29d873329ae283c5c381e1170917fe604850f883610845db435ba8722e4a186c0c3158e106c566871501862b1c13fc42115b9084e20d8acc83df1ccc29d866c82272eac20f8bc6818703fc08994cf01fe044ca83850f224e251c86c85d9022603fc1ad82571156030c21d8ce30cca33bc17691bd06a650442dc81c303ba2bbc38b881b04fe3d7c9a4830d053a054497994ad210e07ba061c35b04ae143c8938945113e250c08983f501fe0e2430f863510be336421d865919de0bb48de9411100a3d9c902803304fe3d1c2ff82e30426030c48045ff91a6235485c82e904ee1094344882686b7044c07f85ff06b610ec67181210cca196467782ed2822077440d833d257633843a145ff8226087c07f86410876338ca81885302420d4417693c9282216fc0ee93db067a320414e8cff215a03bc0b48c9c8a1f26bc4d6811301fe226c2ff825714362b7c2878ad70f86177c6974a1baa0e03fa287c89b0bfe42044a28919128622f44a385d10ae629dc12b8add02260f8c56589af135a0fd407f861f0c6a1f444038835211e338c1768aef237a070c13f812f0b5e2b5428787330a7a2b6c1a98717231e2b4a44dc1130e2b533c07f45ff81fe044c2ff85df0f860fd484782ed2792323420745ff95ba2b5c8408943117a044c1f180ff2a0e2b2c4d789ad022603fc56f87d1100e20d421d8d908b4b1fb45d8411381fe226c1f18acf02262e5c946925a8227466c529912d032a044c4968ba68227231408983ed1689044e8cd8a53225a06bc0da88c5143a481438a8ba31016449c10a91ef08a2177c3168577128622f4114811315221c7c50d8d1f173a48ac2c88b790bfe4e9c30985a50165294e10a9127128a1b3420689430c3e18d45298d150ae654442c2880b118a2404271871f17353456529925d174d2b3e1f1889b0f7a03fc38a861f15b62b3c88786430ba2345456b4acf928622f490e919b15bd25569058bac913703fc88885d911360f8c5678bb7172e496c3e185df12aa2ee4885842b1a4a0fb45a44d25839228a45169127128e43642ec892d2a8a06540f78a93186201ec04186031756159ca444acf92aa107c7154a53959e2e7a44dd11107c6294c5da8bb71a4a1f5c44d8baf24b61f0c2ef83ed0a762e5c89389451232187c9268c2f125a2eb40ca84cd275a165a692cb97224e250c45e861f17724ea43e889b723c22ebc396812f07da2e5c9268b49274e42245494a5387c6444407f861f083e2fbc5d288c517e61f5c223889b0cb22f7429d914117ca294c550908907da2d62529c3ed02420d445d28a5316b23494a2c8bc6a28349745d25111959a107c56e510f8c864502886d20b173143ee5f7841f176938ae5d288c517e535d614e83271ae9347e298956089770b1c25d4d178592443a64ecb6925a92dae5b492d694cb04cc5324a59806a44324b0c2bd12c1282e2f18d16934f1f548c8415182a243ea448c5c514b121d628291108ccb19ec33247c9901e1f2237dc61b16d513562de84d486bf04241af45db8bb621d22e1c9a7141516b62be8c9c83c311040f045a58b861bea227c1e51c55071e30d8d1e82ff05fc5ba41138aa6449c4a78895128e43644a188bd0bb2187c31a834500fa296c97f814f016e08940f481c70b4a16b448088350e5e1ccc089844f1121481609781eb2409207640e9232a2c30364972411fa7e6053a078c4d30ab2047c8b0821d043603c4018528f875a2f8a946d18912594a2e1aa92c8a2834bd48a051c9a392466293cc56706b249e49f45287832e066c49b49838d661e12452c983114a262a93cc5672ad949b609293a6a2832b4c8a08ad09b7309447c34d57aab22a8a5afc5d116bd34fe3eb8d3f0f66355a68ac6490a8e4c7a2ffcdb91a2a17fc6994d258bc615dc3e180b31a4a12b28a0cb670c8a29dc29d914115a9497e3e185df1005496e5cb925d176149365cb8b4906ce2eaa0f6c1ed21ba1912923c54f0a922ef2692c1b50bba3492236c5dd08d9337e66f891a99a710dc6694c07980e002c610486b8ba621aa91cc195225a06826c2cd851b5548de1578dfea2d315fc0cf9168a4634bbc735421984322c1287ac137028a3bd285ad0f51621286e5ea9199173513e650d90b509f148b603580ae9913322419e52238ea64b6a90fc5d5033e07a227cc53f09f12d1e6c581f6895b18bc5a38030891f4124256848ea43b2b348cc8acaa40f083c5934e2f9d4238bc0a090349a7b23fc69e52018c1e0bea871c08321c547fe6e88f7105763cda39ecf6b1cc205046ea46a5963e1cf45a443ff8d4a0ffc5d3492392462fca619cb3508662e92491c92316691a9661986a49feb34547fa4aefa5562bba352c6a5164947e68d38a90a3ef1f8421e83bb28e21f7466d50e1a1c20b8a55cc733157147d608183cf8a7e52ba1e6c3cf079921ae310886aa3d737447b684991ee147a609f81451b353bc60a18e449da32c2c53e85331611))) (q (ReplayFast.packedGroup 6 0x248444a85a50dc60b145c385ad81ba052403d86fa8b4b030c6768b890aee542c081843b043e19942f381d30c822e1433b8b8709ab18ac23880ff09aa22bc6c345198186542c095810319da10ec3ac85e700ba074c320861f0a322e445f28a4d14a22f740d1853d0fd219b43d2879f0e5a1cdc39a872b11a6237c07f82e505da0d4c6c3808b07d24e7c15486e5123e0d248024519a80e030ca85812b020633b421d85e703a619048408c8712862e2429e85170e5a146407f8d8719de18341f8939e86a313440f7805d01860d446ab8bb886a3030c1a89559151e16462108aa086a30174061861f176e2a4c403824b10e204841ac87e71d762e5c8bf842b0a561f445d585d711d107be26881ef061a0d44264d40917e50d461a88b8f08d310845f743518186542c0818ced16ce154c4a194af171210845ee430d80ba09fa0f7c4d100ba030c30f827f043e542c6768d2302062a6455181ef153d09fe9fc8bb680bb030c26485a5018611a42f2835103a61904268827f0c5a01742c885770dc644b40a5885d061a1c1426e45a581861324234835107ea146426885a50836302450b87b88b4b187c20d8b8b0ba21692234c4d112f2190406181d306a2134432885190bc20fd42ff885b08d21f5c6b686db0e8a1d2439f88eb0b5a356a2ffc61f125e175c2ff465189a20d4428c8c9b0ca125ee2b38eba92f3106c509492f88362e12488d20b170d22662a991de9113107c550450fa0a60fe480b43518a1e0d4241fc53d17b5206e3fe89508a1f13448cd850e86a30d4430f84d10a32106c5478b8f17262b845be46518c3e2d7c2ffc41b0b4b2e4c8e48b7c8a330fa4061450f87ea106c60444d187de030a1a8c0c313320d4208dc03112f2046a264c41b088b0fbc509435184fe030c0e9824b0c3e0fbc438841b16fa2e3c5c991990fa210bc4058997262e2a2c5c2835117120f3e091955c86a335a429d84cd248a2e1ca418b8a861b00bc22891ef037d09fe061841f08360fbc5c84243a07a38e415b8fde83bf074c0ef4213a81a3c2a0efc24124e213220a5c7d92385030e18685d90296030c13f81de8297030c0ef814b04ae22ac2ff40c38486084c0ef814b04ae030c1a885d9224e251c86c8889143a287c1e78b41159d0f3e0dd9289084221745d243518426077c0a582570186106c566835115ba217491c90b729210d4621081de8487052c12b88ab0426077c12185a50a1d084e1a881df042606742ec814b0186449c4a2894721b222243288a910aa603fc1e78421174a47bc38f84570dba2e6a1e7c1df0426449c0a583510bb2251c86c888901fe030c20d8b9704ae06ec94494cf10bd0d460a582571156077c109819d224e106c4a38a9321b2070440d421383be052c12b8a7715be2b6c5b38943042622f490e91bd020604bc1e78ad48487052c0ef8257042722ac10941df8186077c64d824283bf030c0a5825706a22df412181df049a24bc2228103228a17243968a8f158e449c4a390d92a8a2cfc4a189211426285c65d8cc712222e24a75851909a22e12222cac7039249645c541df8486030c0ef8ac686a3052c12b88ab0486030c2228c088487030c5c9883f06a210ec061814b04ae2a3c563912712862e4c41f835111322e3c4a390d916fa551459f821f0392284c50b92ab048616e492c8b8b15de0d5c44d860125964b7c85787f511df37847bb81411cd5226e67780fe913346f4081812f079e2e2241fc0c3158e449c4a1814b04ae22ac41f8b8f158e284c604885d11363c2c51281ba907f2a3ca5b913123ea2e2238bc07d068a296a251c2f3133d068638b80f8829720fc251814b0342176413fd1270836251c86c8889172e45b456741a18296128c0d08d1d04fd0686251814b0c3e068456b85d1042645b46208add15b61e8c876910e907f25f40a584a30bff111428744a38296030c2ff821f094620fc5c444a38186052c2ff8c41171e1f5c6f6872d158e449c4a4897109462e1c44c86bb0a8e23bc5be843f128a24644a189210c3e071c50489ff099a2d940818b8b170a13a423f92b322ea177c22b92b102da12fa251c0c311de2df40a587d70bfe37b43968c41171e10fc98e821f05c21904251897b1711128e56391271286248429d8a09171615dc2ef862b0c2e132c6fe8513170a11fc2b18c2f08ce128a504d25d158d23be4be85ff81862b1c0a581df98121114477414b83be282463f9127128e43642ec8889143a287c0ce85ff0296030c42e8b41173e1fb43cd8713141a44345cd4c7f818628240ef88ef0bfd28260a580c3158e106c5668f2f0bfe2b7c0618ac703be2b2c20d8acd0fa2052c56a8ce30386172c4d789ad168248e456b85730ba21fa4840879b128646c48ab8ad08bff077c2ff8a090bb2449c4a390d911122b3e2108ba494a710ec19e4a0984fe17fe06181df0bfe052c5638b9316fa2e442ec9127100e1f448858943085604841ac88bd18fe20d22ffc35104261764893841b128e41845cb4351958e2e4c5be88c51701077e0ef8ce306a116960ce841b0c3e1f6c2d283e723622d248d48baa8b4b1e6c3dd85a486a30d4459c814a86a3143c0618c0882970c342ec80c3224e251c86c814b0bfe0d4420d888908422e5c38a8ba486a304848938943117a030c5be87d1118a2e0421d8351172223be5be892d113706540cf90a086a3) (q (ReplayFast.packedGroup 6 0x114222aca130842272a229c79b080111461289282869f4f7c07f41eb9396284c016801b036e26b4210895f149e44b451e41e7869e03fa017cf230fea3c3a015c4f301fd009600e826524c1007601281eb0056156433d801d005e114a015c45103ce47bc5218629005600940f5863d08aa292c51c89cf147e151c02e924513d6251436689c314ae51f450f8d2916f226bc9d78a3488a714845b441e7938200ae57c8025948626940f3866503ce15e451a854f08a601fc015801d004a02ac0f582551bb2155c41c457983d611443914453805626ba0f3c02b03ce26ba127c4951c41079e4d281e7139e0654228819f033a28fcaaf8a1683cf093c22989d9137601f40f390d9128e290c31485d90aa61912229c24f13fa01f4489424f805607ac31e801d0af2114c012824f00f602ac2f186e90f4a14ac52186290bb219144a390d903d2070c0e485cd0fb6287a127c24f0d7a244e521862900ba09344f5424f8056095c4ec802b03d611442298a430c521764935894721b23e044e2891313a2178c12784c092270074017807f226a370c0e18d610371093e2aa8912845f204c6ae402b849e00ac11789ce805711448f781eb0c7a34a4521802b13d6287c51f89ff13874bec0f5402b948618a441081eb0c7a34a400e802f00560094abc805d138627744ed85d1239233b44e349ffa4a6295a176c2ed01fd23e621a88f893ef159ca2e49f3839249524eac72d24d9206e40d84d4937f100467c49a19c6e0ab47fd44798c5a20b438f8479226d267ea4f903d20da1d84833499980f609324bdc521067925e640389be914b187440388a5104d255630e827c927b176497145858d9a1034a8889d50b09128604184a08aeb150c3618574925f1ec44f9491f88ce282a475c7c3127914860928d12823304640f5855d0a4122be4578aa5154e435c55a40f98052006c07c84f291d3178487c92eb26ce44da467c5eb212122be5338a6517fa151460148378baa1bea3f3d3c51b0a04ec0a08e4e8f73365c6bc858119651e962298451097d104e11190a906ca00c4209837d05e904b6094812d22cd052e2f1814a8f3f532c21c47498c3a34c20f7c55103dd1d1640c836508291cfe385908521a24be20f6c61d0bb207b239bca6b25791cd680690428df71bec8cc41a18052006c0d084f28df7313c4c946db871a4082328c6511776106c5ca465188422e0a185c6130c060c2c2844351a3fe0d446e582bd1e8117fe09281eb1a2116b61d494268a333bf41598f0489ab146426a8fc3214d1696a31833d066e1acc6408fc1004254ca28cc4d51be60aac6ff44d59c2e3f0c7dd44a3a2aa479a111c223004e128a268c79527111326010838289174c0c5004445839e10cc878913884ff00ac13f43cf8566373213fc01f002e009c13f4351a3fe0ae415b8dda861b189441342c5a5c2268496f427fa8224da213ec5d9038a46cc960424d8bb20714a3492c0849308949724243838a30aa118c6f30ead061e0cc818683df0d14924411b928e43644a2840d128642cc107819f038a475ca76951081874c3c3b140b388422f4a02ec0b30186046c02e81ef1882295c52a82c507de2d045c98be725421c4c5ea41ef80ba046c09981ef147609320f7c1ef0e2a0176059805d177208c45d88d1d00ba030c1f7827e846301740598bb9233601745db8c8709a22e0208dc0c30166046c118916d1aad08c608d80b300ba466c5dc411b818602cc02e8231211a046a118ca9313322ee208dc0c3058a293c210844481e3068c90540b381e21c5405940f1816620cc162843b282102ce02e8a2910660b14059811b176247bc3dd912d08ae06540788bab185e485c5d640f180ba28a441982c502362ec4896819523de115c059861f12a6153c4a286dd01e1046e08d80b30186074c02e90811286251445e840d046213445c081a3025e49945d69163041a17dc124842b088220dc3e88b96846301745148833058a2eac2688b810346482c078c0f101fd077e2158d7e823702cc02e8a2910660b14061861f175e14f432489451232046c5d891ef08ae4eec5d694831756447c04083f11691046e059805d175e28a441982c5018617442688b81034603fc1f48b9702362ed438992a11759046e30f853d0c92250c45e805d145220cc16289b70bee499c078c71f175902ce02e8a2910660b1451680c303a6187c54980f109a2092c46783f123de44b40d681b113ee348c87c8d270062457430980b3175e122c9ce81de816720cc12581d3119e0fa45cb87d1145228b44fb842b225a06b48ae81b100620fc45a485770bce09f408d897b01660cc418b82310fde090a13ec833175635cc2eb8535046243da078c2c50e2a030c2f384d1058a01740e9861f145a2a4c5d88b81049621c40d18d23172e180c3078615043609f40df92fd061a0f3c078895517550c363e8821b0ba2092c5168baf061a2eaca808bad2412250c3f39279117a10ac83e883a861b482c9928bad12861c4c49088bd136a2ed2162c4d109920d4426881ef0186179c30f8665061a542c67681030a32349c2d28bdd0a7a19b4324872d1286253c490889509aa1b8c16285ad17a513560618ced17ba15dca8581030876087c33285e703a619045e3867709aa2f4a2d2c30d0a32108406186652a16349c0818ced0bce187c5c4853d0c9219b44a1894f0e5a) (ReplayFast.packedGroup 6 0x2a6441f8a9e97e32fa45e7944715312f2e4d7947096ff1d645bf4a9995322f6429f8a9c9533154c29d8a9897071ec46174b7fa67e14ec5e54a0f8e960d4c19e470f87960cea382c1ad006113763eb921a86b30d642f186e30ace1b44387870509b924f6545893c936b1764651497d899a194a438c05d15fd21a68888ab6903b00e413745b994f6519409a8e8489af2c3c5d9841f17d507865f881e100ba135c2ac84d316fe4fda26bc1e100ba2fc49fb8e1b09ae04840f0805d17b22fc45f68807084e098410f843b01da55644be9175103a03a456c8ba10b721d5c02d804d10d21aa4a5a8bc289af2e0c70d842703c201745f6887117e2098420f842117662e3426b825f13ba3e6c1258ce290e31cb43998c8317b1078670d81e10e5a320c85a4643875206fa0f0ce1b084e2c3c0f0854d0a762c1c8958b0a83c32fc4587861d162a386c213826103c22c0c3e891e1132e2a2c321893d248a2c1c55b8a07161907865c18e1b084e2c3c58a8bf10c3a21c4833826103c20f9c5838ae9222e1b0c83248718ab2158c5858b070c86250c4a38921117a23dc4da8b0310e20f9c55b8a0f15d12fc645b87d98fb22c4a5ddc9ff100509064ee8240972b2c3402e8be09707386c552c8b710bd29ae02e942894cb27fc3bc48cb865603a245acb03162a2adc57f88cb160922c635c867c8fb301745f547d587520e74874458785de035a23cc073006111a63ea87d90f49109e2138b8f162250dc2138b8f162211a42138b8f16222fc440988b517461f445f4805d1666083c0e79179086622c486c88f32a8e2b6c23c898d17c617449518586916b2c441f48adb17d2017445a92e9166522d62138b1107d2204c02e8b33116a18b43dd85df058922d656d81c5162249645f1442796222fc407f8b33084e2fa410783e31746308c2199243251e2b6a213cbef162203fc5998bf1116a265c2139229083e29ac5d148b597e22fbc40380ff166622d45528ba281ff2994588401d803a03fa07cc0f901fd104e20980fe86170c2c07f41a1834203fa111c22301fd09fe13f80fe9487290c07f44ad895a03fa51dca3b01fd28a651480fe96d3425407f42f585ea03fa4efc9df01fd1e9e3d380fe96bf361c07f4b49a7b603fa5a0cd0101fd135e26b80fe942f285c07f4a13942603fa2ffc5ff01fd2c7663d80fe91b3236407f49e193c203fa504ca0901fd27ae4f580fe95f3463c07f49c7938e03fa577d35f01fd2b86a3680fe959f49cc07f4ac9a82a03fa55ad3c901fd2ac694980fe8b87170c07f49c5938a03fa4e1c9c301fd2ab667080fe95572c7407f4a89951203fa553cc9101fd20ae84b80fe901f426407f470d8e1a03fa385c70b01fd0c1e18380fe84f709ec07f4301860203fa184c30901fd0c1618280fe81eb03d407f4303860603fa17fc2ff01fd0bc617880fe85df0bbc07f427984f203fa383c70701fd0d4e1a980fe8e3b1c7407f471b8e3603fa388c71101fd0a0614080fe81d703ac07f40ef81de03fa179c2f301fd0076407882b00391e963d280fe954b2c4420f8a6a81e703cc07f4a6b86da2ed200ec71b00390db61b680fe88f32e3c23c88570e3f2fbc2108b1088f32fa4533885f01fe29ac58881eb14ce187c5f88aa517c60fa489681b1035a1c6c5d1871f28fa104423c8bd10e5a046499f4aa58ba243946474a6b81fe2a7c5888bf117d22e3c1f48ba30e3e0ef45e84a6796222ccc532c05d17d12976a6f80308e7f43f489d401d803a1cfa209c01d0825296e00e9356825b007409644a3803a128a52bc01d24f9292e00e8d74948700748fb4a3f803a2bba51ec01d1fe912b600e84ac947700748cf40f7803a03da26ec01d09b9214600e8850947300748514a35803a451a074c01d01d128b600e8c92945300747f542f5803a0bd250fc01d1a15281600e8a04943b0074a964a17803a343a509c01d19b5283600e8d329417007469548d9803a23624f0c01d13c1282600e8ac883c300740f049ff803a4342211c01d084527f600e8a5c93d700749a449e7803a4f524eec01d2371276e00e8dc693b30074a8f45a7803a169a326c01d0c99274600e8e94939f0074a6e49c7803a3aaa4e2c01d2721270e00e92ba8e8300743a046df803a1b7a1b2c01d06c9270600e92d8937f00749634811803a204247ec01d11f926ee00e9166935f00748aa49a5803a38924b2c01d2151244e00e89649073007485547a5803a421233ec01d0cf900c600e80308e8b00743a2472383a21732366cc0b1f811af60db81bb00b255aa33dc4910dd51996a118bc317b214dc5f446298d2651e22bcd45328822a722abcd4122e23282279d009202e1d7c80c44559d523a6c2c08e5488a7406c78c8581202511461928172876b11441da84530a6614f46014453a3b6114655884510a7614fc556445195622aac2a98bfe876b30144f3854918010e46874920483d707ac22a8a4e83d7114450e8a1314820984016801b04ce272c02e89e9039e07ac1da8a3d037e17440d1839109e629548a4842b08a6161a279c9cb0ba2017487289e8876b07ac509826104ce1eec4df439180ba27a40e7826104c6099c8968f011dfa3bec51e8391076a17442c341eb9396290402e89e908a22874509802d0036098c13381b7247209440f58f01076a3bf2228ca1314820984016801b04ce0fa44e581b700ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a742158d1d153629f464781a314fe083c0e7822d254a22dc54b417f82fe23541f18a8e82ff323c53f8a9d14fa187c4668a9b1546268c548817f28fa1044550872d144a15e246ac3e914fa323c53f8a9d254e29da466ca9d11aa2a3c4668a77191e29f49538a7e919b2a74840894321662a8c53e8c8f14fe48a446648d5953a174430c8aa307c62a449288c8f14fd23361f48a908e5f296c9b280308cbb1cbc32e425584aa3782327c85b0c9d222e52d8ec091133b44647805d23462f3a436c74d025e149a39dcc3317e51436286873a85f3099417c8bca856b0ad47ce484d935e2132435c86b1fc60ab4702486b85760abc6fa47b98f723fc41568e208f730aec65d46438c863f1232bc2b51e65190e7d082b51bd118366498b548b63491c5a145579fba3e9c15a8df287ab07ac4ff83e9189d0d2e1a58ca5072a33a21a5c38d07163262167c88915250a0e20e8421160906a6033803082ff01748fc8a7e808b05fc022857716ea386c0228577120e0b3c13c83ab073a0a0c2bb804516ea138430681a91942314c69c803d2176089404580bb07fa039c32b839283530b3c1d582830c1a011413c839d0aee2dd4130857b0016310c62b84fb2176284c04583fd0726439c46a89ab18d21aa43598c65189606a41598b56859f011402d857716ea16ec2d890f914d20b4c5594283808a016c2bb857d0c8505fe0bf80448353002c3b08c6082ff15dc2dd85b102fd011614183a905060eac14a828306961244130857b0afa16ec2de85bf0b620b3c26284c10aae0c1c603860d0352310c62e8c53008a31343bb9313120a31a404590fd21a61bbca0989ab05ca312c62b907907ea0e1c1ea8c58835318341c48577001600d46508d41008a0894484890d113a222c51881a9001e09e4788807d15d91836636800b1aa1155e141860d060e155a306c34310d50b3e14182cf0c1a1ee42ab886b90d6002c63647b98aee2c32306c283059e183c30685770f7221ac4368303269a245a436c283059e1ee4435857706962f342fe860f0c1a20c442e885726262e545f38be1165e1b849a68bb090d7155c0058c430b0231722b0c0d700610a0e14185608f7332c41128c6c8ac316c42dd84c5119a0a2c3fb87fd0aee31c43dc8cb3044a2c321a5c561119a0a5445b85770af61584a33834b0606022c2708577188e332466a8c95017621b22b0c2610af6284c55e85610ac612442dd85b107de1b5443584c486972af42b18253116e183458c8d0115fe226c1a58b129a03017467fd3fd17d52c661f7825690d7095c66485770afa013443581b9199e32543418295199213846238303011608948944abd8c1617f414a85089573189c3128b18941f2ae455e49e3873e4e4a488c3c5181d22be1d88f0f01f922b615286b890e315f40c581828eff420c4f189dc8e2714ac1da8d43115d0f5e6f780a886b30ed4a4941c38efe53ca07ec0fd1c362e1a0a4c10323b903f65c680fd10e22c8a07ecaff06b20524081874d01fa523c4a190b30c36083c0e18b7d24522a348e78b93170210ac1768a0e838735dc5c986e113be2e020a4c22901fa523c4a788950a9204cc57f825301ba477451783d702922b1c0e181cf032a01ec5be820b0bca0f945c28081167d0d6607e948f12862e245b78afe81fb2e3457f8c9b1726342c5be80fd17220d6467f8ac686b334045478b8d15fe01745918c9b1726342c5be861f224e47740e28947020643641f38b3f04fa22b403d917d170903f65c68a8f03d628941ac871307d22e2c5c280fd1221342e02e8b2303d643948d385d1172228945c54d01971a2bfc02e825119fe2ce45c84cff99362e4c57f805d1646469c677c3e916f90d5e1ab896499c310d49b84cdf83d62892337c61b29a50d6642e83588bb70fa42ed43578cde0d5a66dc11d251508460e488ac830f08440c34b83808e4f72268c26317050f261e484d098a3099c3c8867c846718ec1194a3b8e3628ea435c2d718a1176e16391be85eb504417a45338a6e176a28ac53308b214540a0813b19be427228ac515026e21aa3bec77d29e52d8e3008b628227044c5834cbb855e37e2600c13318010d5e335865f06ae3c1a651c42116b1260e35789829803421c86a40b381662c225ffcb0708422f1a505c4211645221e0338024907f20fc4438e3d028a3ad2443c13f298116e64438f6f1d7a04ec6ec400d8b7200345058c011b65279e2dc80071802279c6d945b98b722ffa2c8c59114f90dee0678265004a1d041bd4c9d9b9a37441558dca992701745744b83818a01c40184a7b86ca105a505c9e714f600324f3ca7b23d1247e48f8b8313ce282a648cba100ba2c0a647ca9d00ba29f2384c68f0e1132363aa84dc990735bc6b885cc98ff1f5c6ac4c7b85665522627d151100502be24880ae98833f3c24c8df0985f269442a4c2ba062125481b4c05803e01dc51a4c038282037a4bccb1516262c2458789791615300609f81391b4116e609e85b897ff51940a38ef096972d2c83a49f3a39a43744f9486d808221b42c0890d1116039c5fec41917c12fc66ca875d1b1d146e31e851a91531cfc45c44ff89fe22a21cdc39b1e051c3e387833c955f012c55782011a692a660528c0e907f3dbc73181371d7915e654c883f0af12a6654c8a9d0a962fa254cc5490a8e2a7a41fcbf1107e511c44c8bd0907f) (ReplayFast.packedGroup 6 0x5fc07780eb161e2fdc26a89430fee1fc41f488bd1ac62c0c00891fd28c628d455e43af81662ce458486e3160e0e941a9876b0eee0c141d78ca525de329c62d8c5f13a63022134c0b3074a1b8c5838ae9156e020c1a9876b0eee09a41d7c0070a822c3a134cca5009248b2059cb39193613246048e1b03d6285c07e80b3161e2c4c58a861b100e09a42f383e910062c0c3cd8c1d104e2b944c5955919da222490a42699672302417687110e0e0e941a98269075d132659c80fd00660d4c60482ed29e603642108beb00ba2cd42648add033a17648c08977150d132659c80fd08422fac02e8b3519362fcc70d80b30e221c1c0f58a170066179c1f48803174a1cec0e783bd13ea16445ff80a30ace32521eacca315d10e9637282a900660d4c07e81eb0eb22ce4383871118120fc41fa82ed06ae53cc13483d507160e541d2902121863c7a1eacfdd1f563f7c37786a105ca234c32d86cb0d8a124434188751fa10e961288f9b1f32000c7b34269806603f40f587470e86269c0dd8f2318a2038e6508c9880071a1449f895b12ba434c45d8739000643ba068c3c509920a9a042c2ed181100ce59c8711052a0c0c068938500ae013401990f9010a0d4c1348b3918120fd438880d1074a381c6d580e30ede0ebe48e83f2874b0d4c1348b3918120fd470d80fd15521ddc3b783a504a2095c0af8a52874b0d4c1348c9b01fa05fc4fb926f17fd09a6099825711dd021659c8711052a0c0c068938500ae013400c870706a603f413483af010a05040a392bf1caa1ddc1c683d5074a3a3a1d7cf1f0db60e64564903e84d337245388399159238ea042c5e703ca2ce470d81eb142e1c4414a830301a230241fa938500ae0134019801921f21c1c1a980fd15521ddc3b783e907aa522c99883af16c62aac134866b1f820cec058890313522ffc80780851ff612647f94aa9a8ba2aa47518e9b092e2ffa554c0e31e32404c80b82251551038e05d893511ae432478880e31e4a139479540d187e20aa41a981eb0eb230241fa835704a23d9c7bb8e6b01a224d264ac35301fa51743688863192932be8608f22994b0c14907833a99430e5c1ca8f3099333f841cc8f1686af10ec1768357113532566288f228d9b15ec33586cd12a1324e584805d179d32360ea9118894732bc21f84a329f12bb657689ec98e314a48d54c6d853a0cda36dc6db1e3d31a65e1805d160d319602e8bd898c3087c21d841498bb07440184c578a0253ca629c4892445313e5748b5b08222d12482c90503d5313657f805d1719312e68d831d2555310e99495172629000635190b91192000487748b19a2e0f8c1e583c515623022055c04901561b9c8d64629892233d2042c2b100c602122d3c43d2822169a1d3c3a70c5116f62de88b098672ecc9f58bac98132c646044c0787da03f22d8c5b102fd300e5f58aa10a9e2f1a5fdc441147d293671a8a4d1fb52f362a5854917d12e5605d803518052dc65b88bf68353012406281a8971f2fec2054b4b85a6464a5a1c32d0656091a4f9c03f16951bfe30c85d113e5078612881e104ad128e37f84a296330a0ca078b128ccf199c33a872095f71f6c9da4aed984e05ac5b943a5874a0064564c3e908092ace55983fe957b2c54581843315c92ace875805d19222fb42178bb294a329447e24aa397ba2f4c5f585f5178d093e1278e1f20961264828424f849e387424d904c849f125c1274a9795ba2cd45d28beb18462fca549cac1163e2d6c5aa8c2316891f163da87c50cf9147631e851c94a33fc41559024949b0ab47fc439b9f220e6c79f48b18b7615ec45844db89b600c2518d1ef14430f9c87c49ab83fe430a228c30f08a1233e1f290c28bdb51f42f688ce91970cb44654923956e017456c421984320854903421984322b92382c1b10e091a3e34790bc922f0f24908490d935e215247dcb310a8e2caa23cc0fd171d041e5f48a9f17b624a45994105a1d203a423c8a3480272fac5f785531626017459a801317ba0424083801317ba2fbc5898beb00ba2cd4492873317e61cb49d883e305c1004e5f58b1300ba2cd430f8013178e254c4a390d9020a2e941f48add04861ee61f18b90820b2fac589861f00262f1c4a989432166017459a820f2452473c5468bf3085632345db401397d62fbc2a98b1300ba2cd4107813304a6187c0098add0bca04145f9885f28fa2d9c7c98ba5128a253c2aa81d707ca103444a8bd316b2458c06e87b9032a4f5c0a7410794422e92082c01315ba2c4c1f78b910836495c5db401397d62fbc2a98b1300ba2cd41078133149a294453989810856250c4a290b3081a475c0818105020e426c5e99163033a004c47d890d0fae4cea486c05d166a2fcc8cb842492132fac5f98b35038a2c4c107890906a6248c2198ba5121a26044a190b3245e475c5ee81030e9a2b22486c5490a9e14f45e98bc723b22f72484cb13250a42cc4a1912717d5034e0699092876b15b41da4831804215f40c4939e876b0ed47c9401d803a20c2482c267003600b498348d580123122466c8cd1f8e0e3c7de48cd872e0e2c82047b9868a05fa321c7b90c850b061608c0e8bff10f4a08881915f61f8431f836d11360bb4558841506e6183ca21890b050223345fc85ff159e0cdc4e1829b0fae09442f38fc0919b206444d82528b2316440bf8a912292)) (q (ReplayFast.packedGroup 6 0x4342f784cf0b5e1f343e987cf233a215c5f789f507de34fc56d867f250e2802221c42708862c448a48bef07c627d6210847893bf2c445f481130bae109c2998b3327b2250c85989df1746109c21c93b1101a43ea4f7cbe90226175c213853316661cb45888be927b2250c85989df1746109c3968439176a2c449d8880d083e2fba4efcb11041e109c54691cf176a10ac26e49d3a20e2e5241ec83d132526ce3ba8032934f413c24b90529303098c130897792a20b7c08c496386a2046232bd30b0576195a4aed2770231256e282802a86e70dcc207493f8bc65382022c577008a436a48accb7072e335a481c9031e8a0e6477d4903872e0e5478443b5825e0ed2459c38907e522bea388acf0e9e123217bc03106ca270c17b48ad962a01745f640a38146044a322c4c3022516ae7cc8f93092a3e2a2d0c18f03120e92053c0a7022508ae107861f116608ac2d085ab24c61912453c32529e522262ee809b23a921763f089ea9007154436dc4d30d97486408946c58fc210f421c87a68ccb0bb440c843d1562336c20a81910e8a270c33246bf8d722692306c91520fd14ce8cd860d07ea14cc327c3ef181114ce35f8c911a6e193c8cd80ff0c1a0fd449181c90b62248c089853302311afe8cd860d0d4b0fd41f18c088ccb09eca79465b9c420fe4702464f98ca2c2a306ca1b1766017450d8b048b630fb46044579a9e6123634b872088df079c08c444f86420cb480143e587ca0462200c3ed02310ebe1f88118822728cc2278b9908020ebc0894401889e2e646348b29160e044c5628bc908020fbc019444f87d2044a200d1a710ba2f1a089cad1160e31a4594811308022eac5e19183232e10ac8a48bc888032b445e185d918d22ca4583861f08022f249288b9907c64a9c5c24401a2de044e5688113178e2c1c6348b2908422e142008bc9234e0db45cc4401960e2f0c6348b29178e10845c29183085628cc3f084dd1a7e1cb43aa8bbf14ea2a543318a3317f22824556916117790ebe20090b318d22c1c5949229075e2f22200c943178a2f0c6348b071652187c8408b670c922f0454a8665284a15dc1f7862b13de100445b8bc688032e1458391a7083a2f245d582e114710ebe6348b071652073c912842b22922f1c1f793fa84870f9c08c41e98d861544a24414987da337a08cc14915822ba43068b1f041e2d544fd8119158a2d5c0f489432166090c8a4842b088650ca121cb5915d2052420041e9a10219bc5b38a0316a62d3c5408a07169904660a48ac103d20fa45ad814915822ba43068b1f041e2d544fd8b45189e306c8d390e50bda1cb49218b590bae2d4c51291ef225a2d345ab846f08ce06b408c8b7e83d3183458f8b5515d22d6c0a48ac113f60fa45a28c4f234e17b4929872d16b212342bc414995d22d543068b1f230610ac0f48b4f029227ec12191490fae2d648f2934284872c7c8ee8103230607941078a930d4a090c1f18b3e848717640ce842124ce2d645148a8083d305240f28ae90c1a2c7c5aa861f03d22d5c893918323ba251c215810321b2426c5a6854d075e452454983e3167e067412194a9049a1afc54043af829207a45ab8b5515d2183458f91dd0206426c5a6854d09a6079412885b10ab22a04227885f050a0eba2d8d0a5136507a60a4860d163e2ba45aa917323b905265aa8b5103d214ec5ab93410c1a2c7c574861f041e132454081490c1a07941288b6883d32d543068b1f15d2187c1078b5109922a040f28251038a29cc4c0842b1286251c85990d923ae040c2d88b4d0cb60d4c0f48b4f0bea1cb43278c1b13be1a920f4c56526d607a232dcb510b622d34574860d163e2d544c0894721b22514206861f041e132454081e504a2071432d8b4f03d21afc5439511032a06745a99517167d1afe03d860d163e2ba45aa8981128642cc8eb810303ca094406c8bf902e507a62ec861f223e487c0f4845716a6065435f465b9302250c85991d702062514206861f041e2d442648a8109c2196c2b480d917f205e22d8c60d163e2ba45aa8981128642cc8eb8103128e43644a2840d0c3e083c2648a8103ca09440e285d90b62158c5a78bf90cb603649fa465b841e2a1ca8892e5032a2d4c8968b588b6318340f2825115022c7c5748b551302250c85991d7020607145fc8a810c3e4d1c0bd44c9838a14f4956922e891b28945a94401958210841f78b3e87ab0bb45bc84350c22184c20a43afa68a2ba21b1c44706c621521d2c7f5115d0e6e1f68c9a84d32c2c29f8b1081671234456402f80660d4c05982ed0eda1c443ba877b0efa386c64d80fd03d61fd43ff802f07e20d5c1288cf921860e6c134937f05be0a744f5837d13860e940628131114e16c21d2c25106a6326c2dc817e84d34bbc163833a805f0d4c05982ed00661db448e87ff0efa386c07e83f304d20814977820103f60cec0178c0f28c603ec64b8395196d09a61a980b305da00cc3b6891d07e61fd40f58a170eea217407e83d51036302c00883510802518c10440b38066217460440339c3600cc1a980b329e603f459c82ed163102ce05986cf0dc600cc07e81eb01b209a42108b3917d62f1c5e9805d0a822cd42eb820f01e21ddc4f5896317ca1ec41ca83991fad09a658482690bce02cc3718b0719362c541d28ae900660d4c07e81eb16722c4c1d7807b0102) (q (ReplayFast.packedGroup 6 0x3cc02887210d2653dc0b2815501ee1d54642856881ef1a5457a91a50c2231c2028d4f30cc219a433a86710de603dc02881b909e60cf4656843d04aa28b40b281690a5610ac3fe896307e20fb41c092831369095637984f3067603dc33486750ce227ac22194f3142629d437b835d04aa05846098c0f055214c400142558de606e433a86690cc228b427980f702f61bcc37b835d037232b419e833b0cd219d433889eb088653cc07580ef142618fc53a88470a62094400385e704aa00c414d8c8d0232351c15b8cf084ab008412a44f383721bd437994f314ee13cc4bb832f158513ce334867529e603dc092815302aa19c44f5844314261ff41da41b981ee1bcc33a94f3037213cc9c789c289e703dc383844309e606e437b86f30ce219d4334866129e6046428386eb16f2284c3d289c30a62217c62d8007206e0adc7ec45078de619c433a8669133e1e9442f44f38e0e19c433a86690f4a03dc37994f302aa0cec0b28169037219d44e1829b0232217c9e541b981ee19c433a866929e6008400c857d0f4a1c1c22181b906ca13cc8818a130c7a217c2988d8302d23372279c1b9004219d41fa94f30cd219c43d2870700a203dc53a86f309e605a40b2815506760a9c154871329e6141c42f856909223b0c7bb8f471ece3784785804319511c4e099850b10be3b0c7cd8f6721963782279c0f70dee1bcc1ae94f30cea00840dc850707ea19a433887a50e0e03dc221813314ea1bcc389833b054e0aa442f853109e640dc46890668e2753cc28386750cd219c43d2870701ee110c0a9885f076b14c47c941b9a9e619a433a86710f4a1c1c07b844314ea1bcc1da85070e2611241ff833d02aa04940dc47138886006401081d902421fb419d816910be536c4cf43b58afa29d437a86f7076a1124320929c876b53cc38386690cea19c43d280f714ea1bcc19e8155024a04841ff84430fe606e642f853120a5014653a81b90afa062c0c680512206001455583b480a319d4338866929e606e428387a50042014437a818d14f618c40d78a70837319d437994f300a203dc290833b0e26270c03b80750c7e01443eb877903720fbc97e47138ce219d433487a50de653cc028867501ee148419d86f70e261c1c17b829b0232316c37a8c6110be31bc9e547f381e653ca389c70729e6014453a80f70de619d44bd84490c82148419d844310be270c62d829b023229c41f793050aee22c44cf81692795000e7b78f8f1f1a3d840018f3e84ab0fc415340f78e1a53cc38386750ce219a407b8a750dea1bcc4de825510be2b0c21e83870e2629dc839832f12ee1fcc1d88a708e2753cc38386750ce219a407b825510be1bd43798ac3088e094c63b817f14ea1bdc19d8c750e260a9c2dc8f3f1ede3e3c7b082a91826000c7c642558e0e05fc37b86f304aa31d43898ef5206e3e4c09d8c451c61095633494f318ee29d412a82a70e0e19d437a86f30dda1984979832f10a2109c1da8389103a0fd463082531f163d1c7b392e717052076559902720ae0faca6d875d04ae3e621dac6f50ce235745384255a9e626f453a86f30ce20cec19c8255020641cc21583831e462bfc626847904a63e6c7bb875f1646239c5c64255871253cc379833b14ee0ce433886750cd213544f58a1302320fac4a683b504aa13547a38f671f363d64454881c94ef1c349774a758de624741f18a7094e738dc5798fdc94e319c433a86690f4a302252ec2dd0231294e0528af10231292e4ee8b42849f093c32249a99352044a524c619238126d65c08b8d158e26d45914a478646292a522cdc11dde126477c4a39a05212648194a33806a0394442887b14663f9440f8ffe94670ac489e4a2987ea278a512c07f010605fc1aa8118898b1314089453196fe2f3c2988bd894370f4ca6d4a0992462afa2d6c3ab0b59280e7058e81026a3b52136c0bf04d92806a7e89fb8d2616424fbc179107e05fa4fac77b10bd27be19494f293bf2b0c42f417382e6277a228c451064a277e6d2817e93471a8c15792ae931b27743f6491f8ace044a3f6cd1b14b91f361f18ba4852f0e5c14b471f9d7204d4730469b8932044a2fdc08b07f235aa2f7d0cd022516469c194f2812b025408944838906044a167c43b156105fe0bf82cf14fa2a742c88a77191e17ec53f42cf94fa0b3c53e8a9d1346164453b8c8f14fe17bc0ca819f033a2a6c54791830856177c2ffcd3f156a1a6a2f7ca7d154217bc210836d151d17be53e859114ee2a744968a908b230fa42c883ef151d16be2218a9e8a670cb419094f28887109c2218857088603fc267cb33084e20344c69149099e2f8a221ca670a66110c1f78ada899f2c442138be9041e10ac92190be888716bc21384cf17c62fbc588842108f2110c5f49183085616162ef87c30fae4a049ff869522be0e7c6fd44cf9622083c31d8bef08862f442ea84cf17d225143f688230b0916be87d8b108a671c7c23c444389c22c4422185af17f9110e2998443084e18fc523891e8b5f14cc58880ff1666110c2b18be9084e174445b8bef084211e407983e31746073c5fc91d30bfe4fc2299cb11116e43ea267cbe9084e42049e88be31a3a2fba221c9ef17d2044c2eb84270a6618d45238b11148a292459993d91286251c859892121b2277c2218ba3039e2a348e98bb50eaa2f6c240810b1bfa) (ReplayFast.packedGroup 6 0x2a9c2bb828913a20a846f783e70fea39c44ae428986da0bb421a8ab106ee0fa42ef92dd25be1efc1288aa70aee0f1c21a941112ca0a8c3ed83e70fca046414487f5230e49da2ccc43515620ddc1b683e9225a177c3dd86bc8a4316ec9d044e78842004a1ebc41b18990d66374811285ef324c595426b9672004a0e6cc9116490286050817e830f07340c3414394ce109c42b8be917de18742d787d7162243ec09ec81912e647945ed4139827a368c09c8db4827b04f40a18e4682ef1ebc0f587a482933b8c74881351c3d008e00e826100b61a740228b7521be3e7c01185ad21f244b42348a3102ee53ec3e481490f49052e501814b02760504723414b9b4604dc6da4149857e16b453487bb146244b4a7d81490bba09ac389814a84d712442e285c10c7a30e455594ff0ada34146148c83052a04cc1358c5882ef2dd402d869d1f3e16b453490f90292098489690df003a0c0c0bb85c50b821814304863d29fe2cec2b6818d24d2148417b417780b61a747cf8b750f7616b4534826108d244b401190df0bba00740bb84a50e26259a069c0d31ee505de2ee8261220228ec1d192e0801b003407cc17702fd034e6ee81411ccd008e5ba83ad00b61a747cf83f111d10076027801d10c61a64896911a803b007463982010b29007637a9315009e1c2c38d8c732a6e3e7c2bb85dd09660d64002801d00460fb41eb4023804603e416c91c6803b2ce40528443023200741318a371482151c576401d8122139c3e391bb000a17742bb89c31376007441480d317f253ca1acd537095212cc027871b1f3e31cc98a87bb03d617742bb8b3918620d644e2871f014a28f48a1882908861664a468531146a4b3c63794928e3f07ac38f83598bba30c40f58b390e361c2c1f980a506b241ec532471f938a2ce41ac89670b321d021acc6050c0e182431e8c3706b11c4e83d942687af27fc1eb46f5809e1a747cf8b750b5a2d2a375cdd110ca050c72e469b864a1f9a24dce03092a126c7004497a02a404424b8e048987130c089869b0dd628e470746eb892a126c706469b89861a6c08946d3864a25da368c3f103c108e611a82388d3740cc708849720551996a7389228c9b11444bb46198e3e37522dfc4fb284115a6832849920b908e611b8239122515262df8d068a8b15143fe8fd88a8b0ab43fe8ff688672e4c2198b7c88db2c2c29d8b0e885f2c242a48b0e8833153c2a28bce87ab130c34d4013802605fc58987d9166a083c5f5841917e6293c1ea8bdd085e2e9454b873b21ca490c2f685d717ca14bc2368112885f2c4c5f587d9166a0f8c2178b9087ab2c4c009817f08322fcc5f587d9166a187c3708bb7024a15a408993a70e5a10441ea8ba48ad32c4c20c8bf317d61f6459a85d721ca2e943dc8b130fb22cd420c8bf317d6175c872842f1749004e20c8bf317d61f6459a81330026242456e83e9174a1cec2f6912f180615245ee91d917a511b65038bd288332c4c20c8b910fb22cd45f592a715ba15a42368ac5002617965fc817e8ad3106421e8c0888db2c4c5f5841917221f6459a846d174a4a9c56e86190bca0b8430f863f149e2b145618bef00261cb43aa817f17ba14ec11586490206250c8598a8d0ad22eda30ccb1317d611b45d287d9166a187c08985d72296250c8598a8d176e083c8e7842b039e474c081841917224a9c56e863f149e2b142f3801302fe2fe42b4cab105da19942d244f380f605ca236cb1317d610645c887d9166a10be95383e915b910663e68b130fb22cd40e7841917d6293c1f78add230610ac2168bb709ba1f8469f874f11fa24b492c819508da2f9220cc113085e1f342708b1317d6187c2eb914b128642cc3ec8b35149e073c5468bb71a7e0fbc2388add24b21062217cb1317d6044c30f85d72296250c85987d9166a083c1f18ba5151a473c5db842b09ba1cb43aa8aa287830fb457f405185e201421dace751c7e1b6473643a18bca044a1c0c76b0c9909565868b03161618641d041a187c600ca07bcbb317da10bc1e040b394a231ec7f340ab81ee1c44055803329e6068402883ef13fe273c12b86cf0e8e02cc12a40ab806653cc07b8e1b18ee0fbc26b8257015609561f68119235a0d42055c17f01561ddc37286e3022630042a7800681ef15a460c80f704aa0144388856909e653cc43a811300660ed43c2838102c216aa279c0330dc61b442f18c1909e515a607b80330e22095402886d30dc61b444e78263282226042b48a528da703dc01987111c36095402881130da6273c51b94110ad229042a08f928da753cc4c186d30e8e046465284d48ad353cc0a981610d561dac19889768a0f269c71144f391fa2eea1dac76b0d9e1a34019800500a223f432689ff0cfa25642bd83e31a2e0cec19c812108910e063a5874700a225dc4c0833107c6285c4f588fd049e25645594255a9e6059407b856710ea1ddc089816906b903de221805129e603cc07594f70e42199c34a80f7231605a40a989770986267c08983310702046414d89c30e320fc412840f780a253cc07987210d2a53dc12a816501ee15741ae811287031b0c539435da4de378207bd4f301e60144a7b87210d2a4e0407b825502ca05543ab8ec31eee3e6c6f08f9912c23e2a12ac44303733ddc7c987611f3103de02894f301e653dc22180f7133e1d541da40f7a9e6)))) (q (q (ReplayFast.packedGroup 6 0x4840bd46e787d22e5a371c6e307de22dc60446e397662eb41f78b8101462c140788bb10dc647bc60446e3803a302236ece1b01fd1b561bb85cc8d7b074c31b4657958a03fa31bc4470242091a310c35301fd18161b984be8beb120c29345e9820605ca2f1c9dd00620ddc90145dd81f205f409082508b5f156409280f8884f04bc8e2434787de213a0dacc2d004633e209ecdef015103fe07f813c8287120c291413d8b5e109c3eb81b517de2fa4599813d176a17745d18143068e2b6a2eecb3317d206d45f7861d07d22b6c2ec81c52582251c86c83e722f62d5a09ecbe9036a2fbc30e8427027a2cca0a1c1b517de109c0a186fd176a10741f78478826704cca9840ad826602b22b5c1330ad515c60998570898f04cc26340a9826602a22b6c1330ad904c6099813084af04cc53742538266094a0bfc13304ad05f60be817e82eb05d40bf417982f205fa0bdc17b02fd12de25b817e896b12d40bf409b813605fa2ccc91f02fd0296052817e812302440bf40a3814605fa079c0f302fd15962b2817e8ab315640bf455f8abe05fa0aac15502fd057e0af817e82d305a40bf417182e205fa0a9c15302fd05ae0b5817e82b7056c0bf416d82da05fa0b7c16f02fd058e0b1817e82cb05940bf4099813205fa092c12502fd0486090817e811f023c0bf435586aa05fa08ec11d02fd048e091817e822b04540bf40eb81d605fa077c0ef02fd05860b0817e811b02340bf424b849605fa04bc09702fd045e08b817e82af055c0bf45858c4a47ca055cb39015515162a28e288adf0994525456980f6195a2b3c2651195158e18784508abb17445244001855e00022adc61b130d145631085148aaf09943bf4555a8221d1208dc5d5023503b602e80ec8a7b0e7c4d544eb8c362ae2267c35329e512463488a62815b124405644c7892215ba23ac49108e911ee248847a88ef124423b4113898e044a25fc4bf022513062608112897b155408944b98ab6044a258c4b1022512ce259811288cf119c089446b88d6044a25bc563022512d62ae8112895f12d4089409b8136044a255c4ab022512a62548112894b129408944898dce044a243c6e3022502960528112813f027c08944858daa044a238c4b90225110e25e8112878f12bc08943a3896e044a048c0910225024e0498112813b0274089437b8bba044a1bbc48702250dce2428112858b178c089428983d619f213fc7df06f50926296897c8443098c52341c7891251d20dac4cf10ae109a096c2ed082d04a62b48e30820f155c4d082bb246d03b630f828901da06d400982c5041e041c213812906ee1cb43a6874706e60e8c12484cd0a5e071c2fa85e9132a1924081811323c2250c2ee856714aa42cc4908637025a2d9440282ed085611fc20a827f169222241108a990dc6364a1d1c0ed020e386c2134377825203b40da82c5020e083c00982890c3e0ddc1b983a30856460c542812d14aa2b7c85989430c924c942978113140e09221d1c289036a004c16280ed020e0ddc1b9842706a6187c70d82490a5e51ac10784cd0a5e48840818c7c86ef04a407681b5058a041c2138353041e004c144861f12ae049408985d727b2250c859812d085631f2096ca85239e2e9a094c0ed036a0b140838427041e004c144861f02fe04a42158a85225e2e9c1b991cf0e9a42cc4a18649291e254c29586db17a904a60bf80ed036a0b14083842700260a2430f812906e614f40848649145e250c0e78b6f1c362e6a094c17f025a1cb4a08842706a60bb45588b5f25ba0cf409480710c7a15dc2ef8a0d005e4bac52d818f06fa03ec4f5412da822109c1a9801312520dcc3a684210bbe11e417687c3156a0cf40968c3086e72f7c8d38b9c820f10f48d0844309ba1cb43aa8106858b03b459991a101da2ccc1a989e9051207340da8013166e1f442ef82ed058a282489385d9253e250c8858b23117a10ac3e1871123c22ac455a8373185a30c4396837115fa01641d1833d015613443be42c5836a004c1f78a0a836b03b468e8b39084d03b614481b501da0b148f7912d08ae065402c88b72456008c1e38bd506ee2e6a1e3c66f0a8e2514a5486dd01b22b3c0bf43778bda104444c89d516fd0b160da80ed041e177c144861f00260b141f787c306ee2e9c5658a8508562ad46188195265d0dde10790cf15be460c2158ab5137230c2162c013036a03b41078289084208aa124cbd5234e2e6a115cb7d219e2e4a076c5df103210f468e87d728222b0c0098c7f0e5a092421091e5002610f440c863f0eb2187c5c489730a7608ac0bf810301da2e1c97280d9115d03b6a0885770c5603b46d382c50e0a32345a44249887a504468e87591a7e11c42c241b5851207344f483c7002606d43eb837723ca2c8c5968d3f08e20fbc17b8a09049224b20dac3c7002627a414481cd0bbe1d6431a8b3709ce217c3e8880716460fbc3e182511412336489385d90392250c885893305da22f4215847f25ba47844db8ab1185a30c43968b2d06e24e1c0da89e50e5d0f1e8f7912d08ae065445b82f711f6008c337894509d6036456790b086ef34742734289886a50442cc801306da0bb455892dd06ee177c1f4825125be31fc14492eb215e4b2c01794f3159e217c0f3817f1bc2108408c807d158d0a261b685df086a0bb496e8ab106ee0fa496f82510fb6) (ReplayFast.packedGroup 6 0x4ad402986971cba4e5c05d887d1dfd080e1ce81090e6e0fe41e18f6a81af157c07f408b997e3304154820301160f141ce801121f20fcc2ed85e723d61312045cf6901ae042404583f707963daa06bc203055209b455882ed01ad09b61e58ab08407080c7b883510a463bfc79b8395008601ac65f8cc10552303c640866b1ee609b413a83870032063c99c80fa84eb3cdc1fa82ed1eb64f8413a8cb884db3bfc79b839500863da40c2808b07ea2ac4191832f1eb609b475a408b9ed20aa4084808b07ee0c8c7b5420384c632fc66082a904060d44035820100961d9c60783f3073e4ce407d883103e628fc90291bd0646022a3b3c2a90406148e1e283cb1ed2148c2f446f595620422101c203078a0f2c7b48f6b0a472ac42914203a72e197c1d490f90022303c1f991eb040613120d5c08b01af0cbc06b4137907e1dec3c640d784c60a540b9806b181e01345708a7b06ca184440980d7006206ac05480af02f212dc2cc938081171f3419786f50212022c1fe8eb281171bd43e68aab02124ad409b890f057a0ff47b1808b1a2d04de0848c13286a0ae41988109026e0ff40298f34826f1d9c7b28e5b0eba04dc07f952f02f11d9e1fe81088deb1f341988109256a3d747bf832f1d6e1d9c05f86f50f72102c15286af1ba6397c46b8f7d026e43243ae81791e2203fc5578f008f9b26743e3c40f02111ee66628cc30dea374c0358c1319023df47bf8b8f09763dea37accc519861bd23b3cf69198a330c1e58c0f1ba6046437ac2bd1a2e3df223ec325021211f47be86f506463de223ec47d0ece046223ec6af1d6e3da423e8e5f026e05e43d7c4430eee1a3433d47679ed2374c0b982b706023ce237ac42b133a0c3c1fb8f690856267437a829902320ae41818f388deb0fdc7b4842b133a0c9c7bf875d01fe0c941fa82630dea046415e82b91ba63ce40268c0f137e1ad41ff86e310b2004a37acf69064e3dfc3ae82a90692237c85c82c7057e374c40b8f388dc70fd420f8b0321d610b442a951b15c917a67c28f3b05723daa291c3f7021114461fc82ff1b9d127e24184b509810ef63998b6c850f121c07f427d890a18120f4c759068a1b0c0f484c716ee1d9a0cdc4bf003a044a0cbc7db0b99046e04d8091122504265d983bd03ca2c1430f805d164e094410c91dd02060a1c0cb810901fe0d4c37a8baf099209f2084c197050e2ecc58283bd00ba2c9c8ee810303ca094489385d90eb2127c7c9819b023604245d88baf0906149c29186e309a6217c5d6912d032a144224fc197050e2ecc58283bd00ba2c9c8ee81030a8e14ec5d68baf04df134c0a1419b850e2ecc58283bd00ba2c9c8ee810303ca094430f87ae832f0a1c1de8bb3160a017459391dd0206449c4a7889503ca094430f8a2b144e17a40cb819d033e066c5c08bb1093e1ee45d6826f0f5f179413ec27d02f509be2a681e5227e4ee46818257117209bc13c8f3e893f2c141de85e90336065c1438bb300ba2c9c8ee81e504a228ac51380ff06a6127c89f854f2772095c7b788db05520d2224fcb0501fe0d4c1de82871766017459391dd02060794128817901e62eb42a08f6f069a236c869927508fa3d82143cb050f5e0a1c24f85e997660174593861f077a093451285e8893f0ef40ce8b8117660174593849f0c3e09f603d827c8bd32ecc02e8b270c3e0ef42ec81e5133217a23dcc3bd032a0674a8b8b80850f0ef45d98b0500ba2c9c0e282870f5f14ac5d98b05077a017459391dd0206449c4a289190c3e1ebc3dc86e302122ebc24184bd0a522eb4265914e8f731ebc1de8bb3160a017459391830856187c25b84b5175a2ebc8a4801308424b945c0849f044a26623d7c3bd17662c1402e8b2723062acc0e2896907c62e023bfc427025e4d4223bc04f08ed031e0638c3c8efb04943734221935e088231bc1210c6e111c49840ad80d602b21decbb3077a2b32371c72d0eaa24a45d74511960a086493343bd87d21b8c5cb8b0500ba2c9c0e783ef170214445dc91a721ca0ef400985d7175a1df49298bfc8efb119c8f745118c3e1b8c56282e10fae03fc4b98b67175e250c3aa90b30a222b0a3a2cdef0b9a02b425446e7890612d429345d5993603fa24fc6e3159a17545d985d917621f0c24f8baf160a449c02e894504a21794092891902e605ec2f480d901e614ac0ca8bad2a2637ea24fc6e3159a2ecc2ec849f175a48244a289190dce1cee22b855a8dcf1f0c2ef8597032a1cec3718acd176624b45824535928a24642ad449f8dc62b345d985d911d6115c23385350902127c47b89472329127e24f80830801175658285e50dc62b340cf85d50bd32b345d9805d0dce2c9c12880d90bd2477239dc3e3172d1c7e2cc86448e0b166407f46e780ba427c59346e3960a2ecc02e8b270dce0fa45d9805d164e187c371852b0c92250c859922508562acc8a4864e8dc72ecc02e8b270c3e1c1437185e501f203640798bad0e3e2ebc6198649128642cc1f49225156610ac8a492e500251c7e2f3871f128642cc912842b07d22acc3aa90a50c222b0a38fcbf70cde120c07f848702251c4e3a680fe8dcf073c37347058dc617945d98103024a0484593870507d22e5c0e78b05145e14ac61980f302f91c160908b27020607fc5d983e907de2e5c60481cf225a2c148e985d117611bd6241935a8dd3)) (q (ReplayFast.packedGroup 6 0xd441c9834329e600f479f80371f1209cc45c90d321fa1a2c0238f61071a0b8c45b80f505d23e3c42f923f10920fe434f82e52242017c32a8ebd06660a4c7a842e986a23cfc01b8f89072609cc45c90d305d63d82171c2e306a23cfc01b8f89072609cc45c90d31ec20ba47c782eb8e7e102c83c8f511d7a0cbc7c142e986a20e4c1a194f3007a3cfc1c6803705d230f402487fd07a90ba61a88393068653cc79f8f61016a03148928ebd07f2100c7c183311ea10b8e1a88f3f006e3e2413bc16704e5000e1a8839306a6002c13b8f930eda000a13bc7751f2504d67c683511e7e00dc7c4804707263d847a88b730e7e22e4877403786a20e4c01b827702ea148c09a41758a0a53ca09ac03705b60c2417188d7219209dc270803706a23cfc1c98f61199a398c3fd822502323c0c3848dd9026a05d475e42e384ee0e4c7b085051cc602ec17382e30dde0fe428c8f8e84ef00dc98a8dd907260d4479f8f6104ee0c2473181351d7a0c647a8840906423e3a13bc03707260d44a79803d033701548f6403787260d4479f8f8d0d0a00dc0058f6f29e600f448386950a0a015488e85b918aa09c47c98f8f117e1db49969115003a4bb40cd403786a23cfc7c6868507263d841a980ff0abe0c247318695017600fc37585b904ee22e445f90d305d20bac1fc8f83006e31cc6ec8135063a3af201bc3931ec20d4473180bb1e7e3e34342803f04ee22e486988bf05d20bac01b8267222a10940cdcf9306f615fc1a88f3f1f1a1a14410870b105a066c7c883730f561e1c33e442587263d841a880bb1e7e1a1401f82771172434c45f82e905d60fd4461893b01fe4cb40098c0909ae3e3c20f83ef0d42102c63388690e2e1b22175c2eb084a1bb42f846eb8612398c1a88f8d06a603fc2af8f3f0d0a332c66684e1116e11ac7c9885f058a1f5c1bb869f087a0d4479f803f07263d8405d810900262c6420f927f04ed1a7e1c98f611f0615542edc3f902110dde1bb8def022516e61a88f3f072e0e547c888631e05157e361846e86a30c1c1a845238f023e4a28cc31f1f050f567c68dd907aa3e221a8c03d052a0b4c1a8439386060d2617f83051e7e398c0058f6f13ee0d4401e853307263e3c45d88dd06921d749e943939ca64f4a0bac2ad06323d4209ac103026a05d21c6c389072e0e2c1ca8f911ef63c0c467907686a321940be420382fa029404c911c830b301c42f4053891203fa01ec00b023100de7b083fd1ef5002e1548351001601ec2dc80370d3e0ac47a8814700a605f201bc03d04060424005808b0b72124477f803706a23d2c031825b0a463d6c15480531002397405d82250a323da45b1838d030a2bfc12f83ab1eea30c41c985bf11da3db4226886e8a33022c00585b909223bfc1ce87f715fe0e647ba42038a463d6c00585b905520fd410192b4807b022c00585b9092201ec154852306a20ac47a48efd0eee014c07f81731cb20d1405d82251e22274c44083f921a63d3c39c83351ea9002e154800b00a6157a005c08b007a148ca7994a5055212441ce800b18861f342ed88010dd6146422146eb8a4653cc04587fd0e6d176e3b9833513ed00f637580ff0552148c1a8808b1b9e176c6e883450922370c02981731b3a02ec01e822501be220486989350e720fe46ee83351ba91bae15483510dd61d9c2ed80530dc51d9e04587750ecd1dae62d80ae8ecf1bac1a88af10552022c029876b1c364c5439bc52301163d9c7358f931f363e2c24884e50082084c40f46eb8eee022a371cd9d1ba205f40a28dd88a47148c1a883030bb51a7ea61808a8bd31bac0be45db993a16e62dc82ad05623cda2dcc3512a963d2a064c0c91879148e291855f86a22bc43fe808a8a473c540454519a94a001402687f107de12ee6f780ae801732fc0058c4686a3022c165835118260f8ca52435185960aa41a8805302e511f61b68108879701240eb8741015203aa165c08b08fa0b2c1a881a918260f141e587cc86a3022c23e82a90d5e0cbca0083c50f990b2e045847d29e60b2c1a8447d81161abc1548325060a05cc3d789f686a31ff49e5426d8f9230220d4c5b902f5022e04581ab08fa55341a882a904da53cc0d482b9196e3cd465a84bb1e7e1d8407f8e1b25de3ac45c78f430d660cc4286c9110f9906a60d594f305520d44045847d2a9a33446678f6309763e340d483cb0662303c7ca832f0d3e1bbc3af8ebf0a1a102a0d4c1ab06a2022c23e954d29e6334466784bb1f1a3d8c7a0826305521f342f48911079e0fe43598f0502120cf47ca839503521d7c1b8847888fb0acc1558f40879f0634100839f15c509b619182a904da06ac2f482ed02120fdc23e426d83560d44154891106460f1433586b50d6617a419282ed070e042495586e307fe004c40688548357148c13682a906061f341e581aa84db022c291826c84d709ac07f426d84da1c0c1e7804d0552014c34b9385272e0e2428c83030abe0acc7328f631efa02ec1fe887c8abf3d3472c8f490f16061411283fd22260daa291c08b05520e74068826d009a4e121e7cf5705663e5a068c39d078a0344a42426d84da0af41e740d18cc6197c068426d9ea60ac46ed408b85523dc40458cab1e960abc79b804d04da0e749c2426d9ee2022c6558f4b055e3cdc3818f7505520c0c1364275967203fa136cf691eb6) (q (ReplayFast.packedGroup 6 0x31340ee8337067a0fb464040f780f2047c59880f7036a179409081c502c2084c64882110bca0134a7982ed09ad084e08f8b3100f207944a584d6842301e4009811f166207941d9841f0212338c21d81dd03b212b20e2c1b50bca03dc01e41b581ee01e408f8b3103ca05fc0da811902fe002c1a980ff1896095c5208321063a0c640978151240a2f64025853f0426000c42f84ab088615b43eb8ac30e3a1afa07bc079023e2cc40f280f702fe06d40978bd9038a0124025809f042614e4001877b098d07160bf8a41147e10ec1f68650836b46f426b40f7823e2cc452081210132023c07b816101d6263207bc11f166201e452080f7047206d4074843b09ad06d600982ef16824ff207bca41237a346c018865105de2d0203cc11f1662466c08f8b310e2a042445683d700f201ec11f8195038901e61118119023e2cc4456825b116e324c07b802300f103de3138b3901fe047c59887150212202c10a91ef17c215cc2ba8897058a127c5ec4079823e2cc40da871502120f5c45b8c930c4e115c14994f305de090412d81e5036a047c598822302321c5408483d7116e324c3138457052617744568121148207248cc83bf13262f8486c88f30c5a084407b8a0d094a0a340ee80788527047c598871502120f5c456821501b20f8c64881c923320efc4c88be1081a50bc896425b836a07940bf800b0232088e08f8b310e2a04241f683d6836b047c5988715021207942f281e702fe046403e81b51bc2106c6268223032a215c456823f847e09061f18ba0847f20f48cc42238bca07940bf81e7023201f40da8dc3038b067c8968be0836b047c59881e50bca05fc62581e702321c540848641148206d49028bfb0152331c648801f115a090437d860f0b9e11a46f741b5823e2cc40f285e502fe079c08c8715021201240258213036a44c46488857225a22b441b8be0836b0d4c07f85e5025e22dc2b6815d8a6200da0a6c00b00fa179208fc1e5045209440ae811900160d4c08f814d0bca03fc2958551179a14fc190819d979e1b6c5ec415d87da07941148251171a1084009815d12be2f8431685df0f7622dc97081b482bb10ac8a483e721fd05361a1835301fe17940f3811902ba047c29585510a9614fc5e7826f17b1047e0a6834306a603fc2f281e702320574107811f0212088c5c6819d0382228c206916305d5047e0a685e503ce046403e834306a603fc0ae84f917b2047c97d8bec823f07146a7916b112622842cf811e844717940f3811900fa0d0c1b68ba122b222dc5f68bcf23a2224c97f414d8bca079c08c807d06860d4c07f815d0026135c21082ed171a23e45d091a717da1f5ca3891e50e5a2f6429f814c82bb449c4a788950c3e154c03e8cf70499052621582ed101e33843aa8432828308140bf413983fe05fa094c1390291034e2a78bd8819b0dcc08940738aa204a2038c05513a1017e02f8223028d017e07f815d060601cc069807102ba002c08c805f019a0b540a040cd80160332111c77b11dd03367ad8f4b14be3972039c15d001604640a38173005609e413d830311de0cd439e825b019a0b1419a876f0de6147c0398aa7044607c43ab86b1098903363b7869709f6008c99640738f9a042403983f9197901ce28f8073019a009c1c940cd847e1dbc28f838500621e5c06684ff0ad901ce11f802100e62bec1bf425b82e61dbc28f84c684472104422855524021052038c173066623bc0b9800b02320574161805f028e034c19286970ef603fc13c827b02823d6c0b9807100560cbc14e82990e7a104c2ed418189f644720a0c1410eba39920aec17329e60c940b994f300160cb406981811e963cdc02f88ef02ba002c59e87f51ee906060b994f300160cb4069805f0282395c72c88ef0b66231c45d8b3d0fea39a202fc00b0232088ca7983c11b9a05cc19680d30d4e372c477825b117243f4149805f03010f060b9800b0232229c111c27904f60b5411182bf1b99088e6ed8dd11b3a051c00583031b9e378405d86a302e600ac3bd80ff0eba034c28f83350e7a0fe40848935294e234c1d988c904462d7402f803107274aac098425b967a1fd46ef418182e60ca439e82ed02120fdc6e9832d01a6033c0c08dc306063674112800b0232372c1ca83c08303002c08c8dcd0d4e096c0a3802b031a06040188ddf04f601644bb8dcb1bae1ddc4f1839f07921a241cb8b3d089a03fc3c3879710aa2e4c32e88b8828f00dc37185e9028e05f21a8c74d1115080e481818d19f106e6354867a828b080c01b835100163ddc0dc811901fe122436e8145027e0e36052817c86a300dc2f2835100260e3426b8b0f08420d4c37e82ed171a03fc5f688f90a7e2e845ec91a72aa62cc21c6c5e5006e154c3104351967203fc2a9854b05d722dc5e741b98406002c0dc835902310ba613784832469080e01b820301fe15442a685370a862f645e780f305cb179409281788407386c01b841906a6002c08c87110dca16ac88e80ef04050b8e584852d1615051601b8f77027e03fc388800b02321e147cc829501de3d1c0a286c7014a3d6419981a8828b44742d5413f828e04fc0a28de124623b0a139c12302f500de7c98003806e22e4869800300160e4c1a88f610ffa2dcc18d8f8f0632102c75e403786a23cfc01b8f89008e0a5c4d84003800611bc7b740038006) (ReplayFast.packedGroup 6 0x178423d410d82fe017a085cf131e5a0e547ed4093813a024a07ec43d021103de21e855481e31794090817881db042438a801281bb277438c8913012a178a049c093006100a632f866313d5006e014801b187a00aa04bc2ed021101e6097826e80bb01e407883e900ba037400980ed16fa321c5d0405d80f20fbc02e8097189901761d9805d01ba004c03c80ed0c46025c5c68b230ba2083c0e794ab0456474c215842d0c7e1f5c1708103021247945c4897307422ac417683f10bca169204bc0dd002603b464380dd19fd017607880ed0ba60374009842103462e1c07b805d1646083c5088a1501fa03fc2a6814f029a42044a289191286248485980790ae6067c0d5845f08ba025c2d78b8907d2061c5be822b083e427c0e791cf05c204240cc858123a6455c21582ed1486043408587cf0fa6542439689371cfe1bc46fe418781da174c06e8013084203c40a780f72102251448c80fd01fe15340cf81a3170e053403c81ab012e16bc5c4845f00ba2c8c1078943124242cc2b983e903622df40e58187239e0edc8ab40978142025c0428ae083632e1c5088a150b5e0fa45c48b7d09020d7c0e7896a835703b407b80dd0026174c2109081128a24640a780fd01fe1534078819f03462e1c0a6894711ee01e420f810905da53cc0d5827b012e04642d786c3093a2e220d5c3f115c1068e07b80fd01fe15340769081128a246422c942d2415067e06c80f315ce2e1a07ec0dd0026108407880fc829f03dc03c814d00ba094c00583ae829b03b4840894912e2253c44a894711ee01742e983530bca03fc2a9825303ce00dc08c857103de040c0f4411f8afa182c3078587006103de03c80dd002610841f78b8c81bb037407b80f1171a45bc08f414983a6263a07bc0f722de037207bc0dd299203b484081090836250c859805d01e22c8c5468b7c81bb0374078c3ef00f1037603c80ed0c4603740d180f681bb2ce407f807901da03740a780f117da106c08487151662094c45b83e9179e2e848e8841112561cb4399908b0efa2f62078c14f01ba2ce407f80790bce03b402e90810aba094c4a18457029a042445b83e90292151c07880a307e2067c215849f0356040c0d8848506e613120d8c49f05da1794118833b054e01dc00a84c102d22b820d5c05d11ce2cdc55d8b2c833f0bb42f28aa7156208bc2d2866b0ce204943ab87a6829f01e4076862301ed037603c80ed0c46037407bcc4d171a2c8c5c985d124a233ba06ec0dd00f203b402e9081128622f40a6810907d222dc0a480f7041a17dc107882b166e077c0e6414981da174431182f717aa49445cd40f781da174403c83f124ce04642f2800a81bb2ce407f807901da2fb420d81090e2a0fa45988ba122a61044433872d0e662f6445b8bcf0c8e049484586e680f303b4311857f00f22b6450489230ba242041288945081a03dc56f86e121ca0424565836d03762b1c8b481490fd22a1c7858ad30f3603741f387fd120617940d5811881ef03dc03c8a0901da2b6484089432166053c0848a8d29922b2a0a7d16f01ef01e44348079029e2b7c3eb80f701fe03b456c8a0900261084563892304a226b469f947123ca1cb456a853b124a00dc17682810bca53cc62b80d91a9a2b4a0a7c07901da2b642e88a090026108456386230dc24394084836d159503de03c892304a20d4c00580f7023103b603c814f15b22b5c0768869029e01e456c8a0915ae03b408491971a3a2b7a0a7c14f14822f840cf81b5038a2e34170821107d21c6c0d887b51216047c21e82f91ab906c638d863f0bc215dc2ca82912ad606c488e870b135e07544f0898514760dccaa041d583aa1b52108ccff038b0eb426b81b3036a1784520843d0bfd06d61f78b8d01fe2904210801307d22e840da8b31041e2fb420891d121221cb4399891b0bd617cc5ec91ef225a22dc22b8059035a2f3c274852b1115067e0a7819f166206d61f781b483831c5408441b594d62e3438a84e6833f053c59c8ac500262fb421091a704822e320a7c05d029e04240768bfd165e06d45f381c100262ce407f85470bda067a0e0c0ed036a2f9c02e8b2f234e067a0dac0ed17fa138402e8b2f158a10f48b787d709ba004c8f2872d0e9e2f5c49492e50bca03641768578829f01740a78bfd165e465c5f38ac501fe19bc4a190b3151a067e1f48b9e829f107c0098d1d075a05361fa861f00ba106c1ad86e11645052664388b7002501e60f2807900ba09440a4811900160d4c07f8343224e253c44a894721b205342f28553029e08940e0414980f2449c4a2840d03ca017412881e70292004c210841f021203b41f68b231716083c0cf414983ce01e48938945081a079402e82510c3e05240848219083607148c4822701b206d459183df039a231468e8b36838b079c03c9127128a10340f2805d04a20fb45918b8b033f067ca8880d9036b187c8ee824d020613ca0a4c07903ca03b40a4826103d61ef4482414980f203dc38d870b05da03b40f3916f036a47748c18103085631b464489cf254e05220dac07900ba2cbc0cf83e7125a073208fc41b021103de59c80130842301a03cc079023e2cc40f280f7036a05fc0e28119001601f41a98de110be555426b41c580f2047c598801308420fb462641b5842601e4009811f166207942f2812109ae108467182ed0876))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c18c81b704a61f340fa820b03f20f246ed41f98d8207e2105c2530792372a0fcc2bb1b8636b46ee8dcf00860e5460f41f58416459448182ca8387007c0c084b3034206dc0e1927b04a60c6418b8548838706840c084b10966008c0bf8ccf18220aec65a401f830212c4259802303ea06841ea8023030212cc0d08311078e1294258839f0386015460583d309f60aa427e8c3d25e2007c0fc939e83871a6c0e1439f8ef60c4601181b7034203fc1a283111f760f543fa8b6105950c460c084b3034203fc1a281b7073e0c446e2439f830212c40d080ff068a06dc15d8f1d06230e541ea82cb87de0b0a0fac8ff1a96339415d8c20836f068409c80590342060425884a50966008c1b68263036e0f5460586950b7e15dcaa0805113fd06de25984b100b20db425283c7061e0c5c3e6818d03ea0e7c0db41f5922e0fa483b83ef03ea0b0ca5089150b9906861658181096612c40d08023062204641b6d30b0ad229e2165c5e5062204640d0802305950c461888699030212dc01184b30b3206841aa84b105be0db488d92ed08324cb437986b30f8910661aa8181034212c418885990fea4dd407f436d80aa0762188c3ed030212cc01184b106aa0b7c0d082c303b2240c1618cf907e2430a0ecc45129e50686011816902e206042cc84b703b20684417882d10521a5425a94f301aa1c2c015815f0962129425983c705da215c4ff897706460c4408c829907e20a741f6825114761c64606431192ee1c2c4ff82a918160c441518ab306da094469e820886db15242e682350c2d0c4638589ff0cfa28ec1e286cc8343008c0c083c709661294258859902d205c40af84b703b200aca798977064e236417683230212106455983f7138a0f141e88d671aca17320c0c023062210840b4817102da057c27d94f300561a540c0847500b20bb41b687770ef625dc19189c108320684559436d82e2060402c836c884313ec21085710e2211d2210c4210622094c0c0805508e615c42b58353025e34dc59c89f50fcd10860a0831180460c440c0805503860c44011805529e613ec210431185da0c4220dc3ed08350db634a836d225a11d2188c0230302015402783110eee0d4c32643118302013c02a8109084a17940f383110626046430c80810a211096027805509f605cc2b88125051d10862b885e4883f0b0c65780e28837240c16141818d2a060220ccfc91d263b9c82a8e23016e09ba209c25b03d1101ea858c0887330fb4017436da23a01542c842cd864e25da0ecc16902e21a542c8404586ca20e2011c04506da43e42098023059a0a54086c10d0bb9016e10d81d903261c6421d939480471a741b680450832101c0118013058643e413082cd0fea0e6402d83571811016e209840706da0114011805b04c2217c604821f29f210fc17983010aae03a4086815e873314ac22b8213044e07a411286ff0c3a19242458215128a06541cc8919113e517c8f88222883301145104413808a1a745a5400384a2000a203c0450d3a2d2c2034411933e03fa203c04506da101c20880f321f20d54011869d09f609840be825103c2128c6044411808a43e41b6840706aa008c009805b0d3a115c88e80a508220a542ee44118a5612d41098227044608ac2ec853525c5101e87c817f028a0b34169810d09fa4bc21dfcd831aaa1d7c6ca42e38b9a185c203884b05c50db602283f121f10d8e1138211044a187469881c4804722dc0114115897203fa022c3ef008a2dd434e805b004609e413087c30232088c109822709d6176418381dd022a04241f18c91073a16b4300860324260d8c8e4821086c7242c1b1411584f204640ee83d5022908de5b1810882f703c409080eb1a3605ec0488030820b041408441dd84a2002a08ac36d020b10ec2f28ce3024219640ee84ac808b461402d8279008a1a741df4045860e0984022805b07de104420c869d04f24e5c1ce893f03c21f5c082825107c61f5425b80f3000a03e4048841b08250416128894d046e0454082441b847a12b220cc4110bca00f2209c05b008a173425d84a8807b09e401e441184f20c1c206c03d08070fbc0bf43df9ce245321dfc3bf08f50f5e08c83d582fe002a1e4c07d04250f0603380ae877f39c49cb8da6876f09440a242f9a07a38e417c8ea687670fbc05443ad8aa614fc5ec43938c8a126c24b438580d602a2171c7930e01017602e82e286bf0174633435b80ba31aa12ac05d04a90d2e02e89d2866f017423642f980ba28ca17bc05d085d09a602e826885d701744f942cf80ba283a161c05d15fd0a4e02e89788523017445a428180ba42d2137c05d162d099e02e8a5881c30174070425b80ba10c2126c05d103d090602e8428847f0174891422f80ba272a0d3c05d034d037e02e80de81cf017407340e580ba0392115c05d1615089e02e8b0e844b0174581422380ba2c2210ac05d1619084e02e8ab68423017458a420f80ba27320f7c05d139107a602e8ae4839f073c3e34101820204a40efc3f91c85075680e83f7204501ce0398644839f073c39a41cd84ce0994a088109039a073e1fc83f720150736133826528221cd408441c5859e04220dac9e701f106c63fe80e283571b0c2a8906483470b1425f40d38a72034a0cfc05d04d22c349228b0e833305fc0a2418782fe000a0a7c05d15fe52841a5414d8742) (ReplayFast.packedGroup 6 0x37bc62e84a6819303fc3fe83be818b19ac70d867a80e3008c028895b13fe05d4177893f0552007c3578323064a19f42bd807100d611c49948031015e06b43d88da680e306d407983d5030a28fc602823922b501be02d801f0d2a0094154802300a2446c88e8577090a121c037826313fe03fc3fe8891077e1a3a037d315004a008c40d405b804a007c011804f0296206a012c69500e20eec03780250ffa108a012c695023201bc01287f7026e016401183ed03620b0a012c06f0fee016c08c801f0d2a01c419c83bb067e01bc16e82ef018a032407184af0bc2009402a810c804b4814012888b04a2034c08e40c980b24814012888b023a051c064846701a7034c01b414783fe0bf2071c2ef003e008c6d38c310c5a032402a85910eea038c16183eb021903269028025023a094c61e805e818b008c028801f0d2a016c038833907760cfc577811900de0b741778019018a47b4010862b186223942da865904a245dc0a3813101e5031601089bb031a062416188cd156627f41ee406f8232016c038833905de2bbc19f83bb0d2a008c0288977060a013c03380c9018a386c639911d06f612a405380a513fe16f451a86b902620bf433e863d04fe17343fa806f0835031602d807115de046419c8305004625dc34a80c48193008c4bb801f0d2a1e14062c183003a164204ac785082101c6062805b023201c4064850500e2032402a802323da25da038c43b0d2a008c028804f012a15dc0c18071223a00aca79837b09520bbc4ff8a34812b013c3208695004601440fa932908f6446c13282ef0b7a0e8c25480950a0613dc45b89dd0062086c171413788f60d62064c01f0046032ca7940c580b6007c0118119019203140ba8329036a061407940c5804603244bb801f018a0ca40cd81b4818b25dc34a94f306760154062911d187a12240a9812502ba03fa065c305065206d2064c01f0d2a008c02780c929e60ca40c5911d003a032c053859105fa04da0c5c023019253cc1768183916e16c2064c50500e3013c34a911d25de0294064833a80b7016c163811880b7008c00f814b00e2016c08c832f003e008c0a5832300a20a6414e829b003e008ca79818301d6061612981a883071a54131867d02ea44742fa81f506f653cc01884df030627c42e485c70b8206140c5837d0089062e33e8109089226940c5860303224dbc9f287c504070b0c0c9c41d0025062e4d2819315ee31444ec8720830b06340c5858f10723864224418382ea47b20a5c055009e0376a798325036901c602d8071003e008c0288119053a03740a583050d2a098c33e81f502ea0cf406284d1187a054c09291cb1b72000c3e6853118a20dd410184788297141418292ef06790376011801f29e60c9416381b48197029407c405b80e2007c34a802300a2046414c829d053603741978323087607d4a79817500aa44742fa805b043a032c0a583230d2a05d40fa843b088e190457b872105921e1458c81848297098c14e88110b61016e02a802300a2098c33e857b0c8200c426f821b00b6052c2c589bb0c2e2044604414ba23a0dec8748c3106ea3e7c604405b8b1e1edc02d40dd803e1a54011805104c60a7433e812703061e4406e8055009e052a06ec29b04c6008c01882b521d218a406e4183858e008c00f869500a2098c14e867d04160884093829b0306037415a8055029753cc192814b01f10ad61318a3f04720ad2093c12705de0cf215ac26301d204841928c3d29e50376131802302ea11ac177832501b9096617781748307226c34a802300a2098c14e867d0af60a6432083ed06fe006410d8183223908862bd829b0c82098c34a88cd0f320b0c2db85cb0b8e096450d8059058e287408988712239082e01187970f1e23341f682c280e3098c34a802300a210ac038811905320a741048ab312ca226a038c071053a0462038c42b04c61a5401180510cfa082408c829905360ffc176840f12ca0df403894f2841326bc61741b792a2190c18a83f9036d07e61b2882a8387004c0c0c2230456536410840c791560422013c2531e8e2c747b38f9b1eb210246f0401f830212c42598023004e07e4369802303f2009c1788181096212cc00f82df018e1a540d0c2650441031e0138181096612c401181f9003e0b7c19193bd05da068455983050295009e0d08181096212cc01184fb004e1dbc2b6863d0ea6007c0f392ed29e607d434a81c300aa15dc7cf80c6803f007c08c41f5920e53ca013c1f9004613ec00f81a10302129425994f30d2a01540fa86ab023230f401389270ada1dec978813904a605fc1ab83eb083d07d601181f4818f204406341f9803e11ba0fac4fd29e5070e34a8368836f21ac6f282b51f51007e0db8181096212cc011801f0342094c1b641b7830212c42598023003e0db401181a1030212c4259801f12a2041c3c181c3182e12940db831f0a921fbc104817e838704bc27d856c836f060425884b30046007c4a881a1020e1e0c60b84a5078e06dc223823d10be1fbc45b85cd0a4215b20dbc181096212cc011801f12a20bfc1a0401f855206840c084a5078e098c00f835306320c6c1878317038606dc0fa817f0c82456c0e9950b0c2618542e6852907b215b40e788b713bd07d62528245147e184c23585290ad906de00f802303020f1c25984b103420d4c07f8317061e)) (q (ReplayFast.packedGroup 6 0xfb41f18119016627b45598755066d01a645b802300d2302413c825f01e62c842f2802b0e3a1c344ff808d07be242a046c25f04f21794079802b0e3a1c344ff88b71c36003442f940507de0b140f085dd078205e2034c0f30606008c1858b210bca00ac38e870d13fe22dc70d800d1136105419a843d01f205e4026825110be179c050940480ab10ec10f862f01d1003600680f30bca0fc416e85dc801b03cc2f2800d29e60bbc015868d0e1a27fc70d811900d201542f3808d01ba1ff426a408d8146023433d81b900621ab4064857d0e450156034811901e6179400694f305de00ac70d868d0bba07744ee805502420cac0dc811a80ab03cc2f2800d29e60bbc0158069023207744ee86410bba1a3438689ff000233f4066880100aa123c51a40698232003470d85e501e61a3445b80690bba0774027809b0c82048407880cd0cf606e4357833f047a200482440698bca01a4a79400d8bca03cc346870d1c3622dc270802306060c2c59080c50202005400c804d04be00342d785dd07d2317c086833503e21ff41a3410d8bca17741f4810d0cf61ff457a828105f104363358383025a3022080c0f30606008c185810d018a386c2f2868d02020b142f381b90ed61772086c11728a90406079802b0d1a1c344ff830315c2001401180cd00aa046401883ef0faa0772066c5fd0c161422062c5e501e600ac346870d13fe386c07f88b704f60b5c1ac86d70dbe00342d785dd0af6047408b85e70062275c0e885cd26b2327c1df40c183c20512056c2270a9a1b6c19b407d985640ea03bcee720aa3a4c82980e1209d01c61d48b4a80ab37bc17d80f880870b1413e402da0be40b43b0905a804b0bcc084401d81ca24e44424001804a0d4c07f85e5003e00042a8854b0a7e154c0ce400180021ff400f802500b60c4c18e85e5003a01dc02181090bf61a5402a802d03ce008c31f811904a605fc613823b029a1f5c3a24043a9f2094a00ec02506a6000442f81e70046015400f88b7003a01c2000c02500b60c4c18e8055003e008c7ec8ff720ce414c0e7901720f2234c85c800120ca1fdc8348297008600fc7c98f2b0a7a3a8a03bc01f006d01be7ec8ff7055e419202dc02506a603fc2f2801f00de007c01285e500b6050401b405b803e016c02a802503ce008c038407584a600da038c0070a8a0462037c5510a7e154c2fa8bd880b7007c012835301fe016c2f24055804a0c6400f835301fe179402a805b8aa217d41344055804a0c240128319005a079c2f2801f0d2a015488e8525015a01c202ac025061e1a5418b831904c600b41a981e70bca007c02a807d223615dc2c4805b00de042403a810080df07e4037405b861e0c5c18c85e500d601dc15081290226016c0848aa71a2d01f634a8263003e119c45b84f70e1a01d4094805b0212103c1d3818d00fa0a9433e879512b206fa03ec3650ac101d61c281fd006d01560128319003e17d434a8263005a079c2f280550a0613dc386807100d60e8c254811f00ea181c30480c1292501d61c2806b04c601d4153867d03ae1f8a03ac6b503ee00da038c70d061e0c5c18c826306a61794094800700b639ec0848bcb050101560128319003e17d434a802d22360dec02a80250d2a0c6400f85f504c60d4c07f81e70bca0d0c071806b27024db41538a57038501be34a911b0aee2a9c96e83652715015618783170632098c1a985e50252001c02d8e7b02124b746188c7f050100b600f80250bca00b40f3805480b7077c003405580aa0c3c0278319062e04a400a835301fe046402d800700fa020473d8e430bea0fe4084840f00de317c1f48439059d01be16280cd078a0a9a016c04f004a0d4c07f81e70bca007c0118119005a016e2a8854b0aa611ac5e7402d8a8a001a012c01f0046009402d802d009e052c4a8402d803e016c011813701c600b431f8005012a00bc42f402d803e016c34a802300a201bc016825d12b616f2016c01f0046014402d813701c601c434a893f1bde00b2038c69513fe1fbc4ad87850ccd00b601680250046007c09b80e30d2a24fc15480c50b9a0dcc88e80af02ea01a61f78084805b008c02d802500de04dc00f8695127e0aa402885c90b9601a40fd86b9097602a4086802d00e201d41e694f304fe0cfa016c1fb00d20fcc0f981e3005a063c47e83b0821b0484355833f047a05ea037c01f00b604dc0718695127e0094154802300a2098c03589ff028e01bc33582a3021a4e7c0a894f302ea1c843c285a1006203ac1d9802e82a30aa449f810d00d64e7c011805104c627fc1778a89146a07440ee406f803e1a5401282a9127e04dc011805104c627fc0a3806b0cfa0a9c2bd85cd00de09643a041478b9216ec35b80c4826f007c34a805b004a0aa4011805112a2098c06e890713e21adc008867d125e0f8c1e2826c821b008c2be8577151207d2071c8b70039034e3c280fe818b17343a284a91b164474092852480eb008c02d802512a22a0c34a8505120e0c1488e833906f612a41e640718cfa0a2401586ab07c20542037c01f0d2a446c88e837b00460144131867d0af6016c01282a90b8a17242e580751f82044c1ed83cb03b653cc44385c280b7008c012869500b601bc038881b003e1a54012805b00de008c028895b13fe05d4177893f055211c49948577018a19f436780c90976) (q (ReplayFast.packedGroup 6 0x1d642bc423d874a03fa11dc6c5021100ce01980fe805f00bc07f422d8212217407f422182120d5c07f421f8eb2123210ecc61021108661fa821884371d64333421787ea0a0a105c4cf01fd082643680fe840f338408441ff94f604220fec3f5052107ee669810883f3226c08441f587ea21a20f9ca1701fd07c61fa84d683c7554c08441e18f3e04220efc39b01fd076e3ac828083b30fd455941d787ea096a0e8c2f50211072e6ae8108838733b408441bf99c604220dcd50b021106c63a180fe835b03fc5bd810883530b4408441a18eb244120cfd56701fd06764f580fe833751c40844191a9f204220c7c75929ed062e4e38108831345d4084418595de04220c1c109249603fa0b4c7590e4d05763ac938082a31d649c3414d8eb24db20a5c75926e5051e48e810882834a6c07f4137a37a0422099c7591a1904c61b28108825b4b740844129886e042208dc82b0211045e40c810882271c1c07f411190b603fa087c77b01fd04363b680fe82031d2c07f40f78dca03fa079c74701fd039e36780fe818b1c4407f40c3882a0422056c379021102a63ac885e813f10d4084408186e2042201ec43b021100ee1fa8448802f140438e88b7018a007c00184e1002e0d4c0f3811900760c7418983190642020426e87cd007a277c1708815060e0f8c1c3802100321ff41f780a906d9020600b803b06260c741a980c5003e138442f803d9f1639ac7c38f6700820fe405d809e8077005c0f3811906a603fc062803b10be00f425e84d3038e1b0c33d8f98807b005c1a9803b10be031400f84e1010200f47c58e6b1d860fd41768041016e3d9c04fd0e101cd02061a9885f237a44c45598f87063e0a047cd403b802e0d4c07f81e70686031400f852b000600ec040844701e244c4123824503a6185445989df05861cb43b288eb12ea2a2c0cf4081802e0d4c06281e70076046401e843d0b4e0d3ca0884dd12160c6c69f83070f220de416189030ffa0fcc100836c807b004c00181091812135c30e81e904560864264912f042610b41f082248077046407f8003097a134c0e3828501021b0c33d8ddb0c9e095a00bc017018a000c02f800b14b9005e01d80c5000600f470d80ff002e217c7bb8f990eba089c0f48f9b1252147c1154017818a000c01e800b0232017c01d80670e1a00ac4d78017013e04c41778b410185027e0338003097a47943278132802f1c3401589af018a000c02f80670016046400b804d026227bc2998c53041100ee70d80c50006002c08c84f50f1a017c386802b154a00ec026804b013e02b420d84c71812071c47e403d80560314001803d017e315c70d80f7098e027c66389db01e503de69b812f01e7217c3c6409f813a027c1eb403d818a00f4015800b023209ec51f843b181100f601e80c59c360312064c8ad0e923242062c00304a6032407888b7002605fc29580c501e6101c0818227115a0a04115861d0cd903ce45b800304a605fc6768c0881e3287c22381cc8193000c0bf8253154a031445b908d181103162018002816708ac10889b7044902b617681e718ad022e6d98ed709323b6a001c8b70bca000c04540358456089c3069322800700d4056800306aa02cc07980c502b6026401dc5b105da00ea062c35502e602fc08e827b04f20c0c061c0f7181102fe0ec89768167000c2b2885f01e60d5401a80ad01fe156425b84e11eee3e64735875d01ca3e6c00f870d110a0d743ab88c902b60a7476186d91eb1022e08c8035015a022a01ac0bf0166000c25b856501fe00d436186d1023102fe0598003096e159407f80350d8604640b8815f04f609e445b830305862c6401dc0f7087a4b2201ac0b30606138400184b70aca02b407f88b7006a4904113403582d2007c0af816d006a3be46dd8e4b1da63bac4fa803b069609341fc8ef710923b9201ac17102d2007c0af816d0a5602fc74b8e2701ca00d4440820f018902fe009817102d205b407f852b019239f46d48ea5017e124c030803b13ea030c078872d0816235c447810f045209440f2953f05521b1432740f18ec625d454580e9a646089a061c0bf21a6223406140c9889a05c40af816d0a560394020888121a6031471b8e0513ea102c93a8e331092196a062c88d016e03fc030810f03de089c4309321042e072c4a18949216625c4116876308564422061c40b02220b9c37888728167000c25b856501fe02b40b68171003e315c2ac8977064e05a445b80b300261c74386802b0a560214176832309ae030c10481a1054604641f788eb04aa084a059c6c302320fb404240ad916e179438680030ab2159400980ad03e202cc62b868d0ffa081a059c0030aca22dc00980ad096e1a4416a81b8815b1aec001856501fe156425b852b015a02cc11340c3904203fc26b80b3a6460a0406140ad8ffa1a3407985e500561c344268a2d143e0b8436b808d82320fbc0ee406983ba09441c68118801b0f0c1f94003916e004c07985e500d2000459080b306060c2c001889b082a290c20b843506c207a410884450449000e0348001016603cc59088b70bca00ac38e870d1c3603fc0068c09011a02b404a890d088e0fbc00140b380d203cc2f294f300022c8470d80ff116e0034056809510be277c065844713de000c102817880d322dc70d80ff0bca03cc006806929e60bb419583271812) (ReplayFast.packedGroup 6 0x75a01dc00304460064113803b17ee250c490805b187608aa02dc0030446533433b40558032188406b82728077006431087050dd208bc04d817a806b0064063862107d20774121403388562292014c00300b5006600c802908fa00a41c48019051200cc12f82cb020a0942019c0290712006404b862129e6054c07780eb00aa00ca017c9451232250c49093c708fe1cec25f402b86c2111200cc003003200ac017827500021cb4080803a8033006401a405b844614bc1154035800600d4310802b12ee0a3402d80dd02a603bc075805d00020964182870f067a0e4c21583fd044608941dc88f515162fdc113405d8c4225dc06e80291302040408683270662073c1b7837503b200c48d7824e80b7057c00f805a806b006401a80230032188413a8303052a080c1c980f907f20fbc4a6824e806b057c011805a8057188400c802b130200d406281b0806b00d400c802b0006000412c8621130209d4089819d0026016c07c80d90e520c144bb839304461c3c14686b707f20ff431282250a4e0ee4115805d11e21334232405b800609d400982590c4214ac06b810f148a07c4111822b0bae192c30e84cd128a246427484ef008202dc06f90c911c20d346128140806b000c00c86210056260408181250242067413a80f3002600044048259044607a410c822b0c4a18ec26692270ced00ae00c862101ce03dc08c802b02a600d41318261033e1aaa01ac0e7033900ae015819c805f00a41c4802f024200ce1658250805f006401486710cf200bc1f180030c4203e40368275050e07643fe850701961ca4055402f805209d400980f702320a1c35d852b01ae00d41f78083042500a6017802904a207140fc8797006500be01481eb003201dc07f824b005e008c12c805b00f30fa40354077820208b43ee819a80d708440f482270bda089202dc003044601362a08226806704840e2803d03f500a613a819308f100660ab801900661884014810d0e1e0c0c017403387c60062014c3e300650066001862102c200ac0b6806d04ea055c00c803300522d04026872d00771c4c1494029803200cc310816100560fbc177816d076e00a404d8091050e08e42b380d28053000c0b68019006618840b0802b00520bc41f783b704ea27fc036809703b2055c01d80f7023207c44918c911a42088a01dc00300661884069925f065611dc03b4019840a18840b0802b02da01b413a815700f2025c086830300b60a1400981d90c42006419f803b03e222b44919563192100660358c0f0cd6010c0578019009654ec11e407984160b4c086804d80b6188401581f304160cec62d804d270a0b04008811f2672001402181f7097501b6310811102020954069404f860a0a6200bc011181e1312001c04f0522013c36e88b7002e000c03c82c700ea200c0364079916e1b7405487d700f2032400b80011642215203cc75500db013c36e801700060eb403a404f8dba03240cc88b7002e000c320807900da008c0008533009e079c18a831b063e04642a480a90fae34dc0c88751075a06dc0c38b47006d013e064806d0002008c29980790dba066400b8003005605d40da82ef064e0cac027856f16d60eb414d818680db01e445b801701921b740548b21088e096c3a88d370fae03343208003075a061c2f381d30b9a01f404e89d7025601b40da409d8192005c00180790dba22dc0548d37075a061c03e802b03a6179c590844704b61f5c0fc80cd0c8206643228377014e027408c83452046113c489407d916e005c0648b210dba01e4054844704b60c84118814880f303240788303002e008c590821d060e01e400b819901921b7404a80030aa201f4751850f066a0a7203cc017033203c4183809504c2008c38e8a1f0dba01e4084860507420302078c017000603d436e8cfd0e3a03c41d681db20cd03d60648199002e000c29980f50c42079c18d8119035601bc15a83ac81eb032400b80030dba31e4a79829d0542025a064c6dd116e005c00180c9039a02a41528075030e03d41a283ae81eb0c2400b90230592099418080fb061203d40cc8327053628fa164d00303210a9645b81cd015203ec0018755075907361848017039a0a9481b41cd81920734148801703320c2407d80f500060d1408c82a5147e05fc18282950a1e27e419981b8819322dc07d82c70522004c11382a5088e00f422080c8858f212405440fb802e1b7400180fb19fa1b6c2a88074853708144bb40fb8332005c18486dd116e025414d870d060a1c7400180a9075a1f5c0cd8075030e30540e984470bce24344d283390bf603ea118c60304610ad600b82e883331ff415a80170332000a15ac6dd056a046400b8003068a0b1c1f487fd054a360c81b8d811c620c1c68b8544858f000c00b8205044e154c01b42b5802e000c1f8817f0ffa0512152c0030547154c11342a1916e005c00190370aa607c214ec01721ea000a14dc63f01510a6619681b48523005c0018253028908c600b861306121422084c7590461015602a810881ff26cc07f428f87ea104a144cc0701fd0a161cc80fe808b01140844283a2de0422140d18d01fd09fe3ac867a84fb1d642b8426d8eb20a3a134c35101fd09763ac856c84b71d644ef4029805203fa12cc71f01fd095e3ac8a0084ab0e0407f40ab815603fa126c75913f5091e3ac8590848b)))) (q (q (ReplayFast.packedGroup 6 0x38c070868500963b64067c16d1d69012e01f830506060bfc132815b019e40d41cb829706be22e4004800f0f12012a033c82d0221012e03380db1e36012c018818d203a1e2c1b589ef03a90386814815b1dad01fe03f80e105fe1be418183050296038c8188e831f6200f4342814d06b63b5c0ab8f6c829b0e5c3fa902e82970c1418182ff00fe01f4295803d02923a247db8e1304de0024631414985fe013a0a1c6bb0599038624a868300fe01f417f830502863a24182807f06060bfc3418495028639bc023814901c220844168e8b072e09020a1c03d09ca01040a141499d1a3eec01f803d09ca050e23090c701c9038618282ff065a03840a1810080cb01944d140e180fe3a340708edc82871d5402a40e381c61a540494141a2660baa09fc63306e61ef40bb413b8266049c00f84831351002e163800a816702cc005402d805a002a001c00b0006060209bc27f001504ce001827d001504ae005800304d9049e005800304b9047e1de800a822b000c23a407380e6002a089c00b0006095a088c00b00060932087c00b0006091a086c003048a002a084c00b0006087a082c00b0006086a080c337001503fe337800a81f72fc400540f99f4a002a07bc367001503d60ed800a81e7347c00540f19752002a076caeb0015039e225800a81bb002c00181a081af000c0c7800a81ab000c06a40d3a93e002a068c00b000605a2066c00b00060572065c15100150326001814d0015031e005800303490316001814b001503066b4800a815f342400540ab8016000c09940a980064bba053c00b00064d52050c75d001502761a2800a81371cc40054093800643cc005407f8ec2002a03ec75b001501ee2a3800a80ef152c00540758ec6002a036c76500150176001863080b71b0c00540558152002a029c769001500f6151800a8037000c11140198006493a005c0030446006c1088055044a014c113861b1a62000c00d82230032002c115805500a6016c0f482270c3601743968621099a08bc0e0803d0026523c4a2891906c6025c0c28af9018a088406840699016201c076405d84ea000c00d800b052501561f480190c420f54121402f87d2084a005c2750026000c00d821100aa0064005817f0446089c30d802f0dc230ec0f4402f80aa014c01781150032002c109807f02fe089c063895503d101560018019001605fc029802f022a088c1138bf7128622f400d8211044a01ac8cc81e28017000c029802f022a088c1138bf7128622f400d82110016070c8cc83e90449002e310805300360064129800b07ca01aa029c00305ee0062017c01900aa00bc1158483041201d2017c01900ea000c1118019005e265c545948f044d00be00d805312860174396802e80bb000c285821104460a4ca6b880b0381014e00182270446523c00c402f8006088c113861b099a014c02a83a10c42006c1088945123201741129199037200f404b818502062be4580802e80bb25143108441024e017404b814680bb000c4908223044e186c266805300aa188400d82110c7208bc00c880b00ba040c9e3859d0b52168c1fd92b680bb11048e28719041a024c4808007191604ec6a2405580060064111822700ea2fdc4a18921117a017411584cd1bfa00a402a405d8036084438981ad025e46649688441044901560018223044e2fdc4a188bd003201d4310805300360844117806d00aa040c10a81b92332089450291c50c06164a02ac5152a09014e00c803582fe061c0a2401b8222000c00c8621003600d40628a1e806b000c08093ab03060a0400986210032094c7bb81f1027e478c112923d03d100a639680008033000c00c80350446089411386350c3601540f28053045600a4266806903d201dc10887d1024204dc332805d03b2202c10689910b364ada03bc055003201a435e81e880d3014c113802900aa00d432b805b845201aa029c00301ae01541138223003218840058037023215040508053090617ba02ac227006a0894310821300aa07a40ee8c230232077c10840558006089c10985d900b600d411282230032015429580d70e0a055497b822b128613342408921117a144c396805d0c6e084202ed199026d0156001822700b60364117822300320174034822b0246015468d804904d101a65fb89451232150430d899a80bb089c00c807700b608bc00c812300aa050c68d80490122136a02dc05b006a0064310805d02fa05e408185d500d20b9411540698006089c111806d014a028c04d806903fa041202ec003044e016c01a82250446006406b870504562fdc0368943020622f413585d5042244e48cc813703d1016e02d82790232188400c800a80b70e2400c805b00ba0b9403d4069814601a203dc0190712016c02e822700ef00a401b406d96e219da02ec0030446188413a80130c4a14ac06b8705003e043c11582271ca213342eb92f71286251449089190cee13bc2ad80b701be116c864835b11c20d347dd405b8006088c3108275002600d41128019032a016c29580d70e0a08ac11382490bae4bdc10a89430366248410986770392040c0b9807b03d9016e3108275002653cc01a8225003205f40bc804b110e06bc10a8573012e000c08182230c4a2024090812503d208ac26682328077000c53040358c4200d401d83e903d209d40098227042607749f6811903be) (q (ReplayFast.packedGroup 6 0x64410183fd073a407a023c04b01a20f52021c0c907d20fbc101809705c203f40e54031801e008481c830705fe010401882ca8083004c01c8191003300640f881f5131601ec49e403984a23e5a018c10b04022932010c2a9019203340078015006200e417f8077006a05fc18b850d027500562f383e907de0b2c153801500424e141c18ceb1ac6053c3f78fc0807303342f280318552003c81f8d531aa2077402a87ef0ffe3f0435281e0801b00344a2801d803603fc113400d818a0414063830501b2227c48c8013003a006407780eb003618942c28039104e14ac0268457100a0034322805101ad00360528091014600c409881ff0186020400640398c4a13c200ec01b00ee161200cc809061a006a007c00f07560f8c1f687f50fee1fac00287f9003a006408c8107019a3f0200cc01d001e1f043e187b307560f8c1f687f50fee1fac1f780050ff2006401c8049097604f40b18165020a025402186f30cf900e6088803902d605bc0a2403982320fbc019c01b042608945118226803b003c3e183ab07c60fb43fa87f70ff233ec00e80190232363467d82af00b634640668016803b363461f82bb0231003e0078033003a1fdc3fa87bf014e179400080388067003c3df87f5003a00cc02082d90e060d0c3f587f70ff2004c16181191e46459405580cd014e024c488801b044e0844312807b01f2039c037822b09561474a59400f8f96003a020c70319f632cc1ca82c280671a4c0194039827601ca019c0a7012600740f587f70fea1e6c3348a2d0bca079c1a180130232006c03b86250422000c40384d9104e26244b8805300b61b2c241813b02b214a200ec693012600741458050803b1fac3fa87f70d26029c04a801f00260324a3380cd01561e6c00e8d2d0c06080c0e882110066089a00ec1110fea1fdc34980a7003a0324a33948b0b1a044c02b80dd07e2523200ec0fb1aa9003e34980928013003c020868500960ae4004803901420c1418182ff00fe019c7518ea7003e3a6c193804700ca39e2007c0410d0a012c15c800900720c1403f800f1d42007c00e400f80820e5c007401d80821a1402582b9001200e4182801c807302dc175401d84ee3a62007c04b00820ae4342801c80130024007804b00820ae40b6815b0d0a3b0c17f8303060a019c0ad801d072a0e2c1cb8eaf079e3b8200ec16704e10026007801f0096010415c80a1060a013c02c8009003a126440b88b921fa0c9c4a08ece803b003c00482ff060a013c00f804b0d762914095830300ce028402082b900b21a146cd8db71b7e394c1cb88bf003a445422c87ad10421d544fa4009860a012c05080410572003c00f804f00b21a1419380391b3636c401f82eb0012268a01cc685102e00e4460887f028202240318e4080b31aec6de8eed1dee393446a826e809f012c02082b9060a0c0c17f86bb019d003e025804105721a14050807f00ba0184729803f118221fc0078141029238b2007c04b01420bfc03f800f009e54a2007c04b008202840308e53117e227434282b905d6003c01f807f0d2a00ec08a80590afe05247948395034d0186182807f02923a7a02ec04b00820c1418186f905fe01fc13280e300ba023c0528099010e0ae43428e491dea3ba472982eb00ce22fc46080b50012003c05e8ef3222a432401880db072e03947568653031a1ea43c58ede80bb012c02082b90231010637c805d01c6012c0508305060601fc0308fd51ce63f2c1938fa301160104765408b80fe0c0c030805d010f055c1a4406180ba012c050830302da3d0c02e816d0df2038c1818f3d064e01740b6804b060a0c0c0308f330082395a030c30300ba05b40ad8eb080bb012c050830305fe0174030801f02863102030c04b01420c0c03f806080bb012c050830300fe0174030c1491fa9017602580a1060a0c0c17f86bb003e017403083271bee021c6d78deb1b3e378c020c0410e4a08fa043c6bb1432021c71f8ec516363b22043ca6d10ee21e487e8883047e0ed2030c0a11f9e37c47668e7700820af453693b3047d017618182ff02be25dc1998f4280970c1418182ff00fe1aec0258fb3003e3ec40458de7093212d406a805d02be02fa02ec01f1f62379c24c8fbb00ce3ee4737804119ca339c35d8ec702e6099c0308885218a21ec2318681293a021c2bf8f0d055225440f280e100ba185c0ee930503760b1411a83e3273d0176417805c81c33eec41480c913ea045c4218a291f5e0fdc7d6408b85fe012c181807f1f6605b479b404b860a012c17f807f1d0a022c6d0816d1cb9022e17f804b060a01fc742801f1d06126415d8c4900c239140af8e5c80970bfc35d804b0116130c0a480008117012c18182ff01161a1435d826f05d60d7c4a8839507160e5c6e28e091c2a06341e2840481170bfc025801f016e03840458ed702be3db2070c30305fe1aec15d8951064a36ca045c0b700121aec17f804b003e038424c808b02be3742070c30506060bfc6248db3019f057c08c856305bd012e17f803f00fe012c00480b7134603840ad80ce81c33b641928fe880970bfc18183050096019c088868505d60d7c154805b055e0e241c580a31fde1aec1f987db078a0f44162813f1a7234ec2e6404b8d0a0bfc02580b706b60bac1c482a900b60abc05183f3072e0e2c7f683c5203d012e03f82ff0df2) (ReplayFast.packedGroup 6 0x1ac07a822b024e145c08180970bca07741038118800b006c113807b0bb24bdc4a188bd00d20014003c0f30455001661d81e323323242001c72d0dcd00060008697014e0c1c1818295000600340668013000a002410a4005800e000408486f700461a5c007800b07520014161400b814e165c2da837b026604ac09285288013006c01182610afe1e8c00f82c3059604649cb83e304be0e7410982250392002402d845921c63a5c8088bf5208900261f182c5002a005c1c8833a800f000434b80a700460c1c001800d001e001416183a91bf6085400880070012160479380a11e51002601680a120b1001ea2b8f1a800b00040118303001a032400987a300310006003872d000200140068003001203241f683e705863c4c1cb838f27123efa002c00b0012001c3968003019a04640108005060a007402a802700520b0c1f1801503e2006c03d8025280232b2014c00b023200840028003000e002400e80550326009e003872d04750076539816501a5001601094f3012e004c10b82c3002620240108119001a000c004801d001620940f8801b0c6a01ec0138029000a0024003872d000603346798fdd0ffe01543f783e3002a111c7e08121067d00a615b801b00f60b0c1f783e3042646d411240279a9240ac7da8e8700a600ac1af40218016179200ec6890d0e3f32005c009007a002c08c809d003a014a00fc21507da1e8c161400b807a000c0068013001e0fb41f882c3004200d2004c00b0586001c396800307de0f8c1f680010232016c16280cd002e00cc02d807d0012009400f864502d604d200fc07d003e009601394f2803f05bc0b8836c8017003406480130f46007c34a800b00330e2400780248017007c34a8013001a1e8c001800f01a2002400c800a803f004c00687a30712032400780930df2007c012c203042a177c6fd8c2d025a08dc1e19388803f00a4003c01f000e0d0c00d80af003b25d4545801c80431e8c00c401f8bca001a008c0110035001e001800d0026003c0038305021e19fc34a80210586007c0128009003600443128e9d00ea3f4c6bd90591afa0d7c411802b92e2138c05c85f8804b006c03b83ef0069007e0078013001a000c0038305021e1a5401082c3003e006c00e894912e20094057401f8a56007a010c7a3001614ac00c801f801201d44b6897512422a2c295801b044e4c8c97184b50b3a2d941154019842a177c2cb801f0275002e3d183050016002403f82150bbe165c01a8139040202fa005c397003639d47e984e51f99001ea798007002600343d1838900060324007801b042a089c2ef807b0032165c616800b004225dc101823703524e22010c165003f0f3c100817f19f1002e006838904060e5c0968fd900163f5200cc01f0d2a029c1cb8fd4800f001c161401587da0232003c003019a004c00d8015014e1a540108007002301ec11340078036189400d94f307da0fbc1f181190426009c6078891002226a400c808300b608ac71b8007186a1fbc3ff851a804f25dc0b289ec80430fb420640158026006c31294f301b2000c007801500ee0084013891915f2132c266822b09061b2c29480a90275009e00d807712de01b4012c09d0801008600d8077004224644b7807500b61002010c01b00ee03b4276821508ae556c0998034802b0414009800f002a006c312801904560134a7980ef01d604940108919128a03a2010c01b009a00eca7980d901da2be410a84cb0e5e14a40d785b50b2d006602684cd241a25fc57c40158026006c3128003019a00541158101099a000457c891b12424a5408183ed07c60b1400b833a802b008424184b50196068a001c0d70006031406380508007035c37b86f30df219d434680cd0026005409b87fd145a00641a183070bca000c3658483088652cc18c812f004d008625a86ca8033033406b86f90de619d434687fd145a1bb40068013001e043c24880231bf608540f7820f04221e843ce867308a6115404d872b01763c8200ac2d505b653ca006c00d002a046400c868d05aa0b6c0874019802a04640f3801502320fb400c800d00420214a794021803601dc00a8119001a003c34b82d3057e0c0c0538e2f00be0cec05883388033005408c800d019a004c1aa81050032002408694f30cc21bcc15f827904f60cec19c811d024207a4101814701fa0114112802b0421006600a811906aa0034064800f20720064161820300421a5c16982bf014e38d47fc81bd20d50086a798fdb021600941c59047079e4e244bb829f03150066200801580360aa400680cd001e005406b868d026e1be437987fd1b323aa46cb9071203622c405d90010e72235c86480191fc212441838f31207e02747884019807e0ab406f8e3b00ee110c83440158552008404e800d001e089c03d80310086418c00f80151ff20aac15880411fb638d42c1869700e237ec10a4015801e41bc3ff8d890fae18fc06480cd002a3f0401c801903c1010604e803105560ac47ed8e350606028c02040438686041404e82a901920334050805b0566002416294f3021a1a5c01186f314ae005c7fe4031844e01ec0098055042241bc83480e700b612d41154021801e0084018805520de40fc8008307055e3f82018c00f004200340188043008e01241838019032209447ab82af1e89006600c80128093003c0ee94f3200e))) (q (ReplayFast.packedGroup 4 0x1c115800909060e8431e84270c1e065a004c01b000a089c30d8d5f128622f48cc8225000600ba003c01b0c36133406040058036000c109822701fe250c00280690386001a002c01b044e01ec0018213106601e2001c01b000a07940bf822704a201ec2ec92f71286251c49088bd11ee0024007800b0232000c094880b01e608ac429877f0c2612d48fd800c8007006c00281e502fe0944113807b0bb24bdc4a188bd00122484007800b0232186c4198c910fa203dc0348835000602ca005c01b044e01ec30d88330552002c39680f50a520d5430888e3192234c40fc400b801604a464887d100d220d2007c01b0206048c078822a801720cca90824303b1002600d822700f6176497b894711ee250c45e892103ca0014128817f0b9211fc08f822b0246120c0068119001e002c215818907ce0022007c01b044e01ec2ec92f7128e23dc23f89431242047c1158483001a04640f2800504a205fc09185c90c361cb40df83552392238c648400d80b61282005c83b2a421f440948c908013079441983ed03f9001600d800503d208bc0f28833044e186c03d85d925ee1b8401b806b1286027c8598009001a004c08d800b041a040c9e6400d803601ec2ec92f7100e0f8ca3082c28017027c08d86f50c2602b40e387a48013006c419822700f6) (q (ReplayFast.packedGroup 2 0x46dc00080050006466c1084005800a000400182830421001611381e9044a006c216923b01fd000e00d8833000a202c113861b000607a414782190ee1000e00d8005044e001c1158009090618f403d861b000208bc00182131066074c005822503b21f4495b85d1042a11a43bc400b8006084c0e98005044e) (ReplayFast.packedGroup 0 0x80030422215c0018211101a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36686 : (runProg 6 (evenMask 217) (s36686,get4 s36686 0) p36686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h64 h78 h87 h92 h96 h112 h118 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u92 Z3098 92) 124),(R Z7566 u64 64),(R u1 Z3 1)⟩,⟨(R u92 Z605 92),Z4292,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1503,Z5819,Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z6811,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z160,Z3372,Z160,Z160⟩,⟨Z927,(R (R Z4789 u32 32) u96 96),Z927,Z927⟩,⟨(R u43 Z1789 43),Z6124,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6974,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3613,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1127,(R Z5127 u78 78),Z1127,Z1127⟩,⟨(R u118 Z1985 118),Z6358,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u113 Z2725 113),(R Z7177 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1302,(R (R Z5598 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2175,(R Z6670 u64 64),Z2175,Z2175⟩,⟨Z2884,(R Z7351 u16 16),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3158,(R Z7642 u64 64),(R u65 Z25 65)⟩,⟨(R u109 Z663 109),Z4480,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1538 30),Z5982,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z184,Z3432,Z184,Z184⟩,⟨(R u87 Z979 87),(R (R Z4866 u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1862,Z6186,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z7025,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3680,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1184 87),(R (R (R Z5212 u22 22) u32 32) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2043,Z6418,Z2043,Z2043⟩,⟨(R u118 Z2781 118),Z7246,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z475,(R Z3991 u22 22),Z475,Z475⟩,⟨(R u92 Z1337 92),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2214 43),Z6719,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2963,Z7403,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3239,Z7710,(R u1 Z42 1)⟩,⟨Z772,(R (R (R Z4570 u32 32) u96 96) u112 112),Z772,Z772⟩,⟨(R u87 Z1615 87),Z6032,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6887,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3495,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1018,(R (R Z4942 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1885,(R Z6248 u16 16),Z1885,Z1885⟩,⟨Z2641,(R Z7066 u16 16),Z2641,Z2641⟩⟩,⟨⟨Z365,Z3756,Z365,Z365⟩,⟨(R u87 Z1200 87),Z5346,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,Z6466,Z2060,Z2060⟩,⟨Z2816,(R Z7302 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z511 u78 78),(R Z4140 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z5755 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2235 107),(R Z6747 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2987 124),Z7442,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,(R Z7831 u64 64),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z6078,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z6924 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z269,Z3550,Z269,Z269⟩,⟨Z1042,Z5045,Z1042,Z1042⟩,⟨Z1943,Z6296,Z1943,Z1943⟩,⟨Z2670,Z7126,Z2670,Z2670⟩⟩,⟨⟨Z390,Z3799,Z390,Z390⟩,⟨Z1254,(R (R (R Z5433 u22 22) u32 32) u96 96),Z1254,Z1254⟩,⟨Z2087,Z6522,Z2087,Z2087⟩,⟨Z2859,(R Z7326 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z558 107),Z4204,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1442 92),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2272 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3042 107),(R Z7488 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3115 45),(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨(R u92 Z610 92),(R Z4340 u22 22),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1507,Z5956,Z1507,Z1507⟩,⟨(R u109 Z2321 109),Z6818,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z164,Z3378,Z164,Z164⟩,⟨Z933,Z4795,Z933,Z933⟩,⟨(R u107 Z1827 107),Z6144,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z6979,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,Z3637,Z309,Z309⟩,⟨(R u118 Z1137 118),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1991,Z6376,Z1991,Z1991⟩,⟨(R u118 Z2768 118),(R Z7186 u16 16),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5610 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2196,Z6682,Z2196,Z2196⟩,⟨(R u49 Z2898 49),(R Z7377 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u118 Z3186 118),Z7667,(R u65 Z29 65)⟩,⟨Z724,(R (R Z4514 u32 32) u96 96),Z724,Z724⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u32 32),Z6000,(R (R u30 (R Z1545 u22 22) 30) u32 32),(R (R u30 (R Z1545 u22 22) 30) u32 32)⟩,⟨(R u45 Z2339 45),Z6867,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z188,Z3451,Z188,Z188⟩,⟨Z989,Z4872,Z989,Z989⟩,⟨Z1867,Z6208,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z7036 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3688,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1188 87),(R (R Z5268 u32 32) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,Z6428,Z2048,Z2048⟩,⟨(R u118 Z2785 118),Z7280,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z485,(R Z4064 u22 22),Z485,Z485⟩,⟨(R u92 Z1347 92),Z5696,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2222 43),Z6726,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2970 u60 60),Z7418,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3246,(R Z7732 u64 64),(R u65 Z62 65)⟩,⟨Z776,(R (R Z4575 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1621 u96 96),(R Z6040 u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6895,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1024 92),Z4985,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1889,(R Z6266 u16 16),Z1889,Z1889⟩,⟨(R Z2652 u60 60),Z7075,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z3761,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R Z5363 u32 32) u96 96),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨Z2064,Z6473,Z2064,Z2064⟩,⟨Z2821,(R Z7307 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1390 92),(R (R Z5760 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2239 107),(R Z6763 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2992,(R Z7467 u64 64),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3321,(R Z7842 u64 64),(R u65 Z116 65)⟩,⟨Z883,(R Z4676 u112 112),Z883,Z883⟩,⟨Z1769,Z6090,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z6930 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3557,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1067 u22 22),(R (R (R Z5078 u32 32) u78 78) u96 96),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z1964 u54 54),Z6306,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u124 Z2674 124),Z7152,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z394,Z3823,Z394,Z394⟩,⟨Z1276,(R (R (R Z5454 u22 22) u32 32) u96 96),Z1276,Z1276⟩,⟨(R Z2096 u112 112),Z6604,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z2866 u54 54) u64 64),(R Z7332 u16 16),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4214 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R (R Z5779 u32 32) u96 96) u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2299 45),Z6785,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3080 124),Z7506,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3139 109),Z7613,(R u1 Z16 1)⟩,⟨(R u45 Z625 45),(R (R Z4429 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1514 u94 94),(R Z5966 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2325 109),Z6824,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3390,Z174,Z174⟩,⟨(R Z958 u23 23),(R (R Z4839 u32 32) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1837,Z6152,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z7010,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3653,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1176 87),(R (R (R Z5153 u32 32) u78 78) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2009,Z6384,Z2009,Z2009⟩,⟨(R u118 Z2773 118),Z7195,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1316,(R (R Z5615 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2202,(R Z6705 u64 64),Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R Z7386 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3207 u94 94),(R Z7672 u64 64),(R u65 Z34 65)⟩,⟨(R Z749 u16 16),Z4540,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,Z6007,Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6873 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z192,Z3463,Z192,Z192⟩,⟨Z995,(R Z4884 u112 112),Z995,Z995⟩,⟨Z1875,Z6226,Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z7053 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z348,Z3712,Z348,Z348⟩,⟨(R u87 Z1192 87),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2052,Z6440,Z2052,Z2052⟩,⟨Z2792,(R Z7292 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,⟨(R Z1358 u94 94),(R (R Z5711 u32 32) u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2226 107),Z6734,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2975 124),Z7427,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,Z7803,(R u65 Z66 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z4583 u32 32) u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6052,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),Z6902,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1028,(R (R Z5012 u32 32) u96 96),Z1028,Z1028⟩,⟨Z1913,(R Z6276 u16 16),Z1913,Z1913⟩,⟨Z2660,Z7101,Z2660,Z2660⟩⟩,⟨⟨Z380,Z3765,Z380,Z380⟩,⟨(R u87 Z1230 87),(R (R Z5375 u32 32) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2068,Z6486,Z2068,Z2068⟩,⟨(R u87 Z2831 87),(R Z7314 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4156 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1394 92),(R (R Z5764 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2243 43),(R Z6767 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3018 43),(R Z7473 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,(R Z7852 u64 64),(R u65 Z126 65)⟩,⟨(R Z905 u22 22),(R Z4708 u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1774,(R Z6098 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z6939,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3574,Z286,Z286⟩,⟨(R u87 Z1072 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1968 u54 54),Z6326,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u49 Z2700 49),Z7160,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z399,Z3829,Z399,Z399⟩,⟨Z1286,(R (R (R Z5467 u22 22) u32 32) u96 96),Z1286,Z1286⟩,⟨(R Z2101 u112 112),Z6612,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u118 Z2870 118),(R Z7338 u16 16),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4232,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5785 u32 32) u96 96),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2308 45),Z6790,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7541,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3147 109),(R Z7631 u64 64),(R u65 Z21 65)⟩,⟨(R u45 Z634 45),Z4456,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,Z5974,Z1518,Z1518⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z179,Z3412,Z179,Z179⟩,⟨(R u87 Z967 87),(R (R Z4861 u32 32) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1853,Z6174,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z7020,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z3670,Z330,Z330⟩,⟨(R u87 Z1180 87),(R (R Z5185 u78 78) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,(R Z6398 u64 64),Z2021,Z2021⟩,⟨(R u118 Z2777 118),(R Z7226 u64 64),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z466,Z3886,Z466,Z466⟩,⟨(R u30 Z1326 30),(R (R Z5663 u32 32) u96 96),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2206,(R Z6712 u64 64),Z2206,Z2206⟩,⟨Z2942,(R (R Z7391 u16 16) u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3235 u64 64),Z7680,(R u1 Z38 1)⟩,⟨Z753,(R (R Z4560 u32 32) u96 96),Z753,Z753⟩,⟨Z1611,Z6020,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6882 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3488,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1002,(R Z4914 u78 78),Z1002,Z1002⟩,⟨Z1879,(R Z6240 u16 16),Z1879,Z1879⟩,⟨Z2626,(R Z7060 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z357,Z3733,Z357,Z357⟩,⟨(R u87 Z1196 87),Z5302,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2056,Z6450,Z2056,Z2056⟩,⟨(R Z2809 u23 23),(R Z7296 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4124 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5716 u32 32) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2230 107),Z6742,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2983 124),Z7432,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3292,Z7818,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z6070,Z1742,Z1742⟩,⟨(R u49 Z2499 49),(R Z6918 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3525,Z247,Z247⟩,⟨(R u92 Z1032 92),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u109 Z1930 109),(R (R Z6289 u16 16) u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,Z7112,Z2664,Z2664⟩⟩,⟨⟨Z385,Z3774,Z385,Z385⟩,⟨(R u87 Z1237 87),(R (R Z5380 u32 32) u96 96),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2079,Z6506,Z2079,Z2079⟩,⟨Z2840,(R (R Z7319 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z551 107),(R Z4176 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1401,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1401,Z1401⟩,⟨(R u43 Z2249 43),(R Z6773 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7478 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨Z139,Z3352,Z139,Z139⟩,⟨Z920,(R Z4752 u78 78),Z920,Z920⟩,⟨Z1780,Z6110,Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R Z6958 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3598,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1083 87),(R (R Z5098 u22 22) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u118 Z1979 118),Z6344,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7166 u64 64),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z403,Z3847,Z403,Z403⟩,⟨Z1293,(R (R (R Z5472 u22 22) u32 32) u96 96),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6650 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u118 Z2879 118),(R Z7345 u16 16),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u92 Z597 92),Z4252,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u30 Z1468 30),Z5792,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2312 45),Z6798,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7559,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3099 124),Z7572,(R u1 Z4 1)⟩,⟨(R u92 Z607 92),(R Z4324 u22 22),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1504,(R Z5828 u112 112),Z1504,Z1504⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z161,Z3373,Z161,Z161⟩,⟨Z930,Z4791,Z930,Z930⟩,⟨(R u107 Z1815 107),Z6126,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z6975,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨(R u118 Z1128 118),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1986 118),Z6370,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u113 Z2726 113),(R Z7182 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1304,(R Z5603 u112 112),Z1304,Z1304⟩,⟨Z2176,(R Z6672 u64 64),Z2176,Z2176⟩,⟨Z2886,(R Z7371 u16 16),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u30 Z3165 30),Z7661,(R u65 Z26 65)⟩,⟨(R u109 Z664 109),Z4492,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u30 (R Z1540 u22 22) 30) u32 32),Z5984,(R (R u30 (R Z1540 u22 22) 30) u32 32),(R (R u30 (R Z1540 u22 22) 30) u32 32)⟩,⟨(R u45 Z2336 45),(R Z6862 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z185,Z3433,Z185,Z185⟩,⟨(R u87 Z980 87),(R (R Z4867 u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1863,Z6188,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z7026 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z3682,Z335,Z335⟩,⟨(R u87 Z1185 87),(R (R Z5237 u32 32) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,Z6422,Z2044,Z2044⟩,⟨(R u118 Z2782 118),(R Z7247 u64 64),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z478,(R (R Z4010 u32 32) u96 96),Z478,Z478⟩,⟨Z1341,(R (R Z5668 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u43 Z2216 43),Z6723,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2965,Z7405,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3241,(R Z7711 u64 64),(R u1 Z43 1)⟩,⟨Z773,(R (R (R Z4572 u32 32) u96 96) u112 112),Z773,Z773⟩,⟨(R u87 Z1616 87),Z6034,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2456 u64 64),Z6888,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z3496,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1019,(R (R (R Z4956 u22 22) u32 32) u96 96),Z1019,Z1019⟩,⟨Z1886,(R Z6250 u16 16),Z1886,Z1886⟩,⟨Z2647,(R (R Z7067 u16 16) u64 64),Z2647,Z2647⟩⟩,⟨⟨Z366,Z3758,Z366,Z366⟩,⟨Z1201,Z5352,Z1201,Z1201⟩,⟨Z2061,Z6468,Z2061,Z2061⟩,⟨(R u87 Z2817 87),(R Z7304 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z512,(R Z4142 u78 78),Z512,Z512⟩,⟨(R u92 Z1387 92),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2236 107),(R Z6748 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2988 124),(R Z7443 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7835,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4624,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z6926 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3551,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5058 u22 22) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1950,Z6298,Z1950,Z1950⟩,⟨(R u124 Z2671 124),Z7146,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z391,Z3800,Z391,Z391⟩,⟨Z1255,(R Z5443 u22 22),Z1255,Z1255⟩,⟨Z2088,Z6528,Z2088,Z2088⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z7327 u16 16),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z559,Z4206,Z559,Z559⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5775 u32 32) u96 96),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6779,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u107 Z3044 107),Z7496,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3121 45),(R Z7587 u64 64),(R u1 Z9 1)⟩,⟨Z613,(R Z4348 u22 22),Z613,Z613⟩,⟨Z1509,Z5960,Z1509,Z1509⟩,⟨(R u109 Z2322 109),Z6821,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3380,Z165,Z165⟩,⟨Z934,(R Z4800 u22 22),Z934,Z934⟩,⟨(R u107 Z1828 107),Z6145,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z6980,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z315,Z3639,Z315,Z315⟩,⟨(R u118 Z1140 118),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1996,Z6378,Z1996,Z1996⟩,⟨(R u118 Z2769 118),(R (R Z7187 u16 16) u64 64),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1312 30),(R (R Z5611 u32 32) u96 96),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2199,Z6684,Z2199,Z2199⟩,⟨(R u49 Z2902 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u118 Z3189 118),Z7668,(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R (R Z4515 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,Z6002,Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z6869,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z189,Z3452,Z189,Z189⟩,⟨Z990,Z4876,Z990,Z990⟩,⟨Z1870,Z6214,Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z7037 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3707,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),(R (R Z5269 u32 32) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,Z6430,Z2049,Z2049⟩,⟨(R u118 Z2786 118),(R Z7282 u64 64),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z488,Z4076,Z488,Z488⟩,⟨(R u92 Z1348 92),(R (R Z5708 u32 32) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2223 43),(R Z6730 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2971,(R Z7422 u64 64),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3250,Z7797,(R u65 Z63 65)⟩,⟨Z808,(R (R Z4576 u32 32) u96 96),Z808,Z808⟩,⟨Z1678,Z6046,Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),Z6896,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3503,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,(R (R Z4992 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1890,(R Z6270 u16 16),Z1890,Z1890⟩,⟨(R Z2653 u60 60),Z7076,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z3762,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1224 u22 22) u23 23),Z5372,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2065,Z6474,Z2065,Z2065⟩,⟨(R u87 Z2822 87),(R Z7308 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u92 Z1391 92),(R (R Z5761 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2240 107),(R Z6764 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2997,Z7468,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3322,Z7846,(R u65 Z117 65)⟩,⟨Z898,Z4680,Z898,Z898⟩,⟨Z1770,Z6092,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3559,Z276,Z276⟩,⟨(R Z1068 u23 23),(R Z5080 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1965,Z6308,Z1965,Z1965⟩,⟨Z2677,Z7153,Z2677,Z2677⟩⟩,⟨⟨Z396,Z3825,Z396,Z396⟩,⟨Z1279,(R (R (R Z5464 u22 22) u32 32) u96 96),Z1279,Z1279⟩,⟨(R Z2097 u112 112),Z6606,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u118 Z2867 118),(R Z7335 u16 16),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4216 u32 32) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1453 92),(R (R (R Z5781 u32 32) u96 96) u112 112),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2300 45),Z6786,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7507,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3141 109),(R Z7617 u64 64),(R u1 Z18 1)⟩,⟨(R u45 Z627 45),(R (R Z4430 u32 32) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1515 u94 94),(R Z5968 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2326 109),Z6826,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3392,Z176,Z176⟩,⟨(R Z959 u23 23),(R (R Z4849 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1841,Z6160,Z1841,Z1841⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7015 u64 64),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z326 u23 23),Z3654,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1177 87),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,Z6390,Z2017,Z2017⟩,⟨(R u118 Z2774 118),Z7197,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨Z1317,(R (R Z5616 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2203,(R Z6706 u64 64),Z2203,Z2203⟩,⟨(R u113 Z2930 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7673,Z35⟩,⟨Z750,(R (R Z4554 u32 32) u96 96),Z750,Z750⟩,⟨Z1591,Z6008,Z1591,Z1591⟩,⟨Z2382,Z6875,Z2382,Z2382⟩⟩,⟨⟨Z193,Z3464,Z193,Z193⟩,⟨Z996,Z4885,Z996,Z996⟩,⟨Z1876,(R Z6230 u64 64),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z7055 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z3716,Z353,Z353⟩,⟨(R u87 Z1193 87),(R (R Z5273 u32 32) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2053,Z6442,Z2053,Z2053⟩,⟨Z2795,(R Z7293 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,⟨Z1360,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z6736,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2976 124),Z7428,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3262,(R Z7807 u64 64),(R u65 Z67 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z4584 u32 32) u96 96),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6054,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2493 49),Z6910,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1029 92),(R (R Z5013 u32 32) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 Z1918 109),(R Z6284 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2661,Z7102,Z2661,Z2661⟩⟩,⟨⟨Z381,Z3767,Z381,Z381⟩,⟨(R u87 Z1231 87),(R (R Z5376 u32 32) u96 96),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2069,Z6488,Z2069,Z2069⟩,⟨(R u87 Z2832 87),(R Z7315 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4166 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1395 92),(R (R Z5766 u32 32) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2244 43),(R Z6768 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3019 43),Z7474,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z906 u22 22),Z4716,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1775,(R Z6100 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z6940,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨Z1076,(R (R Z5090 u22 22) u78 78),Z1076,Z1076⟩,⟨(R Z1969 u54 54),Z6330,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7161,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z400,Z3830,Z400,Z400⟩,⟨Z1287,(R (R (R (R Z5468 u22 22) u32 32) u96 96) u112 112),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6618,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z7340 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z593,Z4240,Z593,Z593⟩,⟨(R (R u92 Z1460 92) u96 96),(R (R Z5788 u32 32) u96 96),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 Z2309 45),(R Z6792 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3089 124),(R Z7551 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3150 109),(R Z7632 u64 64),(R u65 Z22 65)⟩,⟨(R u109 Z657 109),Z4468,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1525 30),Z5976,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2331 45),(R Z6838 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z180,Z3415,Z180,Z180⟩,⟨(R u87 Z968 87),(R (R Z4862 u32 32) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1856,Z6178,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7021 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3671,Z331,Z331⟩,⟨(R u87 Z1181 87),Z5196,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2028,Z6402,Z2028,Z2028⟩,⟨(R u118 Z2778 118),Z7232,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z470,(R (R Z3934 u32 32) u96 96),Z470,Z470⟩,⟨Z1327,(R (R Z5664 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u43 Z2210 43),Z6713,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R (R Z7396 u16 16) u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3236 u64 64),(R Z7681 u64 64),(R u1 Z39 1)⟩,⟨Z755,(R (R Z4564 u32 32) u96 96),Z755,Z755⟩,⟨(R u87 Z1612 87),Z6022,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6883 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3489,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,(R Z4915 u78 78),Z1005,Z1005⟩,⟨Z1881,(R Z6242 u16 16),Z1881,Z1881⟩,⟨Z2628,(R Z7061 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z359,Z3735,Z359,Z359⟩,⟨(R u87 Z1197 87),(R (R (R Z5317 u22 22) u32 32) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2057,Z6452,Z2057,Z2057⟩,⟨(R Z2810 u23 23),(R Z7299 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4128 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1382 u28 28),(R Z5745 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2232 107),Z6743,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2984 124),(R Z7433 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3295 124),Z7820,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1743,Z6072,Z1743,Z1743⟩,⟨(R u49 Z2500 49),(R Z6919 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z256,Z3545,Z256,Z256⟩,⟨(R u92 Z1033 92),(R (R Z5017 u32 32) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z1931 109),(R (R Z6290 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2665 124),Z7113,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z386,Z3793,Z386,Z386⟩,⟨Z1243,(R (R Z5381 u32 32) u96 96),Z1243,Z1243⟩,⟨Z2081,Z6508,Z2081,Z2081⟩,⟨Z2846,(R Z7320 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z554 107),(R Z4184 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1403,(R (R Z5770 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u43 Z2251 43),(R Z6774 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7481,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z921,(R (R Z4753 u22 22) u78 78),Z921,Z921⟩,⟨Z1781,Z6114,Z1781,Z1781⟩,⟨(R u113 Z2520 113),Z6965,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z296,Z3601,Z296,Z296⟩,⟨Z1093,(R (R Z5101 u22 22) u78 78),Z1093,Z1093⟩,⟨(R u118 Z1981 118),(R Z6346 u64 64),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u113 Z2718 113),(R Z7173 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨Z1296,(R Z5475 u22 22),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6653,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u118 Z2880 118),(R Z7347 u16 16),(R u118 Z2880 118),(R u118 Z2880 118)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4274 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u30 Z1469 30),(R Z5797 u112 112),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3095 124),(R Z7560 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3105,Z7573,(R u1 Z5 1)⟩,⟨(R u92 Z608 92),(R (R (R Z4330 u22 22) u32 32) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1505,(R Z5843 u112 112),Z1505,Z1505⟩,⟨(R u109 Z2319 109),Z6813,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z162,Z3375,Z162,Z162⟩,⟨Z931,Z4792,Z931,Z931⟩,⟨(R u107 Z1818 107),Z6138,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z6976,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z302,Z3632,Z302,Z302⟩,⟨(R u118 Z1131 118),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1988 118),Z6372,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u118 Z2762 118),(R Z7183 u16 16),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,(R (R Z5608 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2177,Z6678,Z2177,Z2177⟩,⟨Z2891,(R Z7372 u16 16),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u30 Z3177 30),Z7662,(R u65 Z27 65)⟩,⟨(R u30 Z688 30),Z4508,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u32 32),Z5986,(R (R u30 (R Z1541 u22 22) 30) u32 32),(R (R u30 (R Z1541 u22 22) 30) u32 32)⟩,⟨(R u45 Z2337 45),Z6863,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z186,Z3434,Z186,Z186⟩,⟨(R u87 Z981 87),Z4868,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1864,Z6190,Z1864,Z1864⟩,⟨(R u49 Z2587 49),(R Z7030 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3684,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),(R (R Z5248 u32 32) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,Z6424,Z2046,Z2046⟩,⟨(R u118 Z2783 118),(R Z7277 u64 64),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z480,(R (R Z4012 u32 32) u96 96),Z480,Z480⟩,⟨Z1342,(R (R Z5670 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u43 Z2218 43),Z6724,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2966,Z7406,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3242,Z7713,(R u1 Z44 1)⟩,⟨Z774,(R (R Z4573 u32 32) u96 96),Z774,Z774⟩,⟨Z1617,Z6036,Z1617,Z1617⟩,⟨(R Z2457 u16 16),Z6889,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1020 92),(R Z4960 u22 22),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1887,(R Z6252 u16 16),Z1887,Z1887⟩,⟨(R Z2650 u60 60),Z7068,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z369,Z3759,Z369,Z369⟩,⟨Z1220,(R (R Z5353 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2062,Z6469,Z2062,Z2062⟩,⟨Z2818,(R Z7305 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z519 43),(R Z4144 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1388 92),(R (R Z5757 u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2237 107),Z6752,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2989,Z7463,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4636,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z6082,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z6927 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3553,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5063 u32 32) u78 78) u96 96),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1956,Z6302,Z1956,Z1956⟩,⟨(R u124 Z2672 124),Z7147,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z392,Z3818,Z392,Z392⟩,⟨Z1258,(R (R (R Z5444 u22 22) u32 32) u96 96),Z1258,Z1258⟩,⟨Z2091,(R Z6530 u64 64),Z2091,Z2091⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z7329 u16 16),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z565,Z4208,Z565,Z565⟩,⟨(R u92 Z1447 92),(R (R Z5777 u32 32) u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2277 107),Z6780,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3045 107),(R Z7500 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3134 109),(R Z7611 u64 64),(R u1 Z11 1)⟩,⟨Z618,(R Z4356 u22 22),Z618,Z618⟩,⟨Z1510,Z5962,Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z6822,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3382,Z172,Z172⟩,⟨Z936,(R (R (R Z4803 u22 22) u32 32) u96 96),Z936,Z936⟩,⟨(R u107 Z1830 107),Z6148,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6981 u64 64),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z318,Z3641,Z318,Z318⟩,⟨(R Z1142 u94 94),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2006,Z6380,Z2006,Z2006⟩,⟨(R u118 Z2770 118),Z7190,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1313 30),(R (R (R Z5612 u32 32) u96 96) u112 112),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2200,(R Z6686 u64 64),Z2200,Z2200⟩,⟨(R u113 Z2921 113),(R Z7383 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u118 Z3195 118),Z7670,(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R (R Z4516 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,Z6005,Z1584,Z1584⟩,⟨(R u109 Z2361 109),Z6871,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z190,Z3460,Z190,Z190⟩,⟨Z992,(R Z4878 u112 112),Z992,Z992⟩,⟨Z1873,Z6216,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7047,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3708,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1190 87),(R (R Z5270 u32 32) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,Z6432,Z2050,Z2050⟩,⟨Z2787,Z7285,Z2787,Z2787⟩⟩,⟨⟨Z489,(R (R Z4082 u32 32) u96 96),Z489,Z489⟩,⟨(R u92 Z1349 92),(R (R Z5709 u32 32) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2224 43),(R Z6732 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2972 u60 60),Z7423,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3258,Z7798,(R u65 Z64 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4581 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6048,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6898,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3505,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1026 92),(R (R Z5002 u32 32) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u45 Z1892 45),(R Z6272 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2654 u60 60),Z7079,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z3763,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R Z5373 u32 32) u96 96),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨Z2066,Z6476,Z2066,Z2066⟩,⟨(R u87 Z2823 87),(R Z7309 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z528 43),(R (R (R Z4151 u32 32) u78 78) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1392 92),(R (R Z5762 u32 32) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2241 107),(R Z6765 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,Z7469,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3324,(R Z7847 u64 64),(R u65 Z118 65)⟩,⟨Z899,Z4692,Z899,Z899⟩,⟨Z1771,Z6094,Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6932,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z3560,Z277,Z277⟩,⟨(R u87 Z1070 87),(R Z5082 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1966 u54 54),Z6318,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2681,Z7155,Z2681,Z2681⟩⟩,⟨⟨Z397,Z3826,Z397,Z397⟩,⟨Z1281,(R (R (R Z5465 u22 22) u32 32) u96 96),Z1281,Z1281⟩,⟨(R Z2099 u112 112),Z6608,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u118 Z2868 118),(R Z7336 u16 16),(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨(R Z589 u28 28),Z4220,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R (R Z5782 u32 32) u96 96) u112 112),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2301 45),Z6787,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3083 124),Z7510,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3143 109),Z7618,(R u65 Z19 65)⟩,⟨(R u45 Z628 45),(R (R Z4431 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1516 u94 94),Z5970,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2327 109),Z6827,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z177,Z3399,Z177,Z177⟩,⟨Z960,(R (R Z4859 u32 32) u96 96),Z960,Z960⟩,⟨Z1849,(R Z6170 u16 16),Z1849,Z1849⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7016,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z328,Z3656,Z328,Z328⟩,⟨(R u87 Z1178 87),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,Z6392,Z2018,Z2018⟩,⟨(R u118 Z2775 118),Z7200,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R u30 Z1324 30),(R Z5645 u112 112),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2204,(R Z6708 u64 64),Z2204,Z2204⟩,⟨(R u113 Z2934 113),(R Z7389 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3232 u64 64),Z7676,(R u1 Z36 1)⟩,⟨Z751,(R (R Z4556 u32 32) u96 96),Z751,Z751⟩,⟨(R u87 Z1609 87),Z6010,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6876,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z194,Z3465,Z194,Z194⟩,⟨Z999,(R Z4894 u112 112),Z999,Z999⟩,⟨Z1877,(R Z6234 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z7056 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z3719,Z354,Z354⟩,⟨(R u87 Z1194 87),(R (R Z5275 u32 32) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2054,Z6444,Z2054,Z2054⟩,⟨Z2801,(R Z7294 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z505,Z4108,Z505,Z505⟩,⟨Z1371,(R (R Z5713 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u107 Z2228 107),Z6740,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,Z7429,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3263,(R Z7811 u64 64),(R u65 Z68 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z4586 u32 32) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6056,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6916 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3522,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1030 92),(R (R Z5014 u32 32) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1924 109),(R Z6286 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2662 124),Z7110,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z383,Z3769,Z383,Z383⟩,⟨(R u87 Z1233 87),(R (R (R Z5377 u32 32) u96 96) u112 112),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2076,(R Z6492 u64 64),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R Z7317 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4168 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,(R (R Z5767 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u43 Z2246 43),(R Z6771 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7476,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z907,Z4732,Z907,Z907⟩,⟨Z1778,Z6102,Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z6941,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,Z3578,Z292,Z292⟩,⟨Z1077,(R (R (R (R Z5092 u22 22) u32 32) u78 78) u96 96),Z1077,Z1077⟩,⟨(R u118 Z1972 118),Z6332,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7162 u64 64),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z401,Z3831,Z401,Z401⟩,⟨Z1290,(R (R (R Z5469 u22 22) u32 32) u96 96),Z1290,Z1290⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6634,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u118 Z2877 118),(R Z7341 u16 16),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨(R u92 Z594 92),Z4246,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1466,Z5789,Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z6793,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7552,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3151 109),Z7637,(R u65 Z23 65)⟩,⟨(R u109 Z659 109),(R (R Z4474 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1526 30),Z5978,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2332 45),Z6856,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z182,Z3417,Z182,Z182⟩,⟨(R u87 Z969 87),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1858,Z6182,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z7022,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3672,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1182 87),Z5197,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2029,Z6404,Z2029,Z2029⟩,⟨(R u118 Z2779 118),Z7233,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z471,(R Z3978 u78 78),Z471,Z471⟩,⟨(R u92 Z1335 92),(R (R Z5665 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2212 43),(R Z6715 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2952,Z7398,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3237,(R Z7686 u64 64),(R u1 Z40 1)⟩,⟨Z756,(R (R Z4566 u32 32) u96 96),Z756,Z756⟩,⟨(R u87 Z1613 87),Z6024,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3491,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1008,(R Z4920 u78 78),Z1008,Z1008⟩,⟨Z1882,(R Z6244 u16 16),Z1882,Z1882⟩,⟨Z2634,(R Z7062 u16 16),Z2634,Z2634⟩⟩,⟨⟨Z360,Z3738,Z360,Z360⟩,⟨(R u87 Z1198 87),(R Z5321 u22 22),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2058,Z6462,Z2058,Z2058⟩,⟨(R Z2811 u23 23),(R Z7300 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z509,(R (R Z4130 u22 22) u78 78),Z509,Z509⟩,⟨(R Z1383 u28 28),(R (R Z5753 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2233 107),Z6745,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2985 124),Z7436,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3301 124),(R Z7822 u64 64),Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z4600,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1745,Z6074,Z1745,Z1745⟩,⟨(R u49 Z2505 49),(R Z6920 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3546,Z262,Z262⟩,⟨(R u92 Z1035 92),(R (R Z5019 u32 32) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1936 109),(R (R Z6292 u16 16) u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2668 124),(R Z7117 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z387,Z3794,Z387,Z387⟩,⟨Z1246,(R Z5392 u112 112),Z1246,Z1246⟩,⟨Z2082,Z6510,Z2082,Z2082⟩,⟨Z2847,(R Z7321 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z556 107),(R Z4188 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,(R (R Z5772 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z6776 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),(R Z7482 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z158,Z3355,Z158,Z158⟩,⟨Z922,(R (R (R Z4758 u32 32) u78 78) u96 96),Z922,Z922⟩,⟨Z1782,Z6116,Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6966,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3602,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1124,(R Z5116 u78 78),Z1124,Z1124⟩,⟨Z1982,Z6350,Z1982,Z1982⟩,⟨(R u113 Z2719 113),(R Z7174 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z405,Z3861,Z405,Z405⟩,⟨Z1299,(R (R Z5588 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6655,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u118 Z2881 118),(R Z7348 u16 16),(R u118 Z2881 118),(R u118 Z2881 118)⟩⟩,⟨⟨Z602,(R (R Z4276 u32 32) u96 96),Z602,Z602⟩,⟨(R u30 Z1471 30),(R Z5807 u112 112),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2314 109),Z6801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7564,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u45 Z3108 45),Z7576,(R u1 Z7 1)⟩,⟨Z609,(R (R (R Z4332 u22 22) u32 32) u96 96),Z609,Z609⟩,⟨Z1506,Z5954,Z1506,Z1506⟩,⟨(R u109 Z2320 109),(R Z6817 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z163,Z3376,Z163,Z163⟩,⟨Z932,(R Z4794 u112 112),Z932,Z932⟩,⟨(R u107 Z1819 107),Z6140,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),Z6977,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z305,Z3635,Z305,Z305⟩,⟨(R u118 Z1134 118),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1989 118),Z6374,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u118 Z2764 118),(R Z7185 u16 16),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,⟨Z1306,(R (R Z5609 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2178,Z6680,Z2178,Z2178⟩,⟨Z2893,(R (R Z7376 u16 16) u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3179 u54 54) u64 64),(R Z7666 u64 64),(R u65 Z28 65)⟩,⟨(R Z693 u16 16),(R (R Z4513 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 (R Z1544 u22 22) 30),Z5998,(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u45 Z2338 45),Z6864,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3439,Z187,Z187⟩,⟨Z986,(R Z4871 u112 112),Z986,Z986⟩,⟨Z1866,Z6202,Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R Z7035 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3686,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1187 87),(R (R Z5258 u32 32) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,Z6426,Z2047,Z2047⟩,⟨(R u118 Z2784 118),Z7278,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z484,(R Z4052 u78 78),Z484,Z484⟩,⟨Z1343,(R (R Z5671 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u43 Z2219 43),Z6725,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2968 u60 60),(R Z7410 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3244,Z7725,(R u1 Z45 1)⟩,⟨Z775,(R (R Z4574 u32 32) u96 96),Z775,Z775⟩,⟨(R u87 Z1618 87),(R Z6038 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6893,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1023 92),(R (R Z4981 u32 32) u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1888,(R Z6264 u16 16),Z1888,Z1888⟩,⟨Z2651,Z7070,Z2651,Z2651⟩⟩,⟨⟨Z372,Z3760,Z372,Z372⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),Z5362,(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨Z2063,Z6470,Z2063,Z2063⟩,⟨(R u87 Z2820 87),(R (R Z7306 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4148 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1389 92),(R (R Z5759 u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2238 107),Z6758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2991,Z7466,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R Z7841 u64 64),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4648,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,Z6084,Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z6929 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3555,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5075 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1961,Z6304,Z1961,Z1961⟩,⟨Z2673,(R Z7151 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z393,Z3820,Z393,Z393⟩,⟨Z1275,(R Z5448 u22 22),Z1275,Z1275⟩,⟨Z2094,(R Z6532 u64 64),Z2094,Z2094⟩,⟨(R Z2865 u64 64),(R (R Z7331 u16 16) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4212,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (R Z5778 u32 32) u96 96),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6781,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3079 124),Z7504,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3137 109),Z7612,(R u1 Z12 1)⟩,⟨(R u45 Z622 45),(R Z4368 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1513 u94 94),Z5964,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2324 109),Z6823,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z173,Z3388,Z173,Z173⟩,⟨(R Z957 u23 23),(R (R Z4828 u32 32) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1833,Z6150,Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6991 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3652,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1175 87),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2008,Z6382,Z2008,Z2008⟩,⟨(R u118 Z2771 118),Z7191,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1314 30),(R (R Z5613 u32 32) u96 96),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2201,(R Z6688 u64 64),Z2201,Z2201⟩,⟨(R u113 Z2924 113),(R Z7385 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u118 Z3198 118),Z7671,(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4524,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,Z6006,Z1585,Z1585⟩,⟨(R u109 Z2363 109),Z6872,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z191,Z3462,Z191,Z191⟩,⟨Z993,Z4879,Z993,Z993⟩,⟨Z1874,Z6222,Z1874,Z1874⟩,⟨(R u113 Z2605 113),Z7051,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3710,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),(R (R Z5271 u32 32) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2051,Z6438,Z2051,Z2051⟩,⟨Z2789,(R Z7291 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z495,(R (R Z4084 u32 32) u96 96),Z495,Z495⟩,⟨Z1353,(R (R Z5710 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u43 Z2225 43),Z6733,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2973 124),Z7426,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3260,(R Z7802 u64 64),(R u65 Z65 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R Z4582 u32 32) u96 96),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6050,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6900 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1027,Z5006,Z1027,Z1027⟩,⟨(R u45 Z1904 45),(R Z6274 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2659 124),Z7088,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z379 u16 16),Z3764,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1228 87),(R (R Z5374 u32 32) u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2067,Z6484,Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R Z7312 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1393 92),(R (R (R Z5763 u32 32) u96 96) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2242,(R Z6766 u16 16),Z2242,Z2242⟩,⟨(R u43 Z3015 43),Z7471,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3325,(R Z7848 u64 64),(R u65 Z125 65)⟩,⟨(R Z904 u22 22),(R Z4704 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1772,Z6096,Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z6934,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3572,Z285,Z285⟩,⟨(R u87 Z1071 87),(R Z5084 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1967 u54 54),Z6322,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u49 Z2694 49),(R Z7157 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z398,Z3827,Z398,Z398⟩,⟨Z1284,(R (R (R Z5466 u22 22) u32 32) u96 96),Z1284,Z1284⟩,⟨(R Z2100 u112 112),Z6610,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u118 Z2869 118),(R Z7337 u16 16),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4224,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5784 u32 32) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2306 45),Z6788,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7511 u64 64),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3145 109),(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨(R u45 Z631 45),(R (R Z4432 u32 32) u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),Z5972,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2328 109),(R Z6828 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z178,Z3403,Z178,Z178⟩,⟨(R Z962 u23 23),(R (R Z4860 u32 32) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1850,(R Z6172 u16 16),Z1850,Z1850⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7017,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u87 Z329 87),Z3660,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1179 87),(R Z5157 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,Z6394,Z2020,Z2020⟩,⟨(R u118 Z2776 118),(R Z7201 u64 64),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,⟨(R u30 Z1325 30),(R (R Z5653 u32 32) u96 96),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2205,(R Z6710 u64 64),Z2205,Z2205⟩,⟨(R u113 Z2937 113),(R Z7390 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3234 u64 64),(R Z7677 u64 64),(R u1 Z37 1)⟩,⟨Z752,(R (R Z4558 u32 32) u96 96),Z752,Z752⟩,⟨Z1610,Z6012,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1001,(R (R (R Z4911 u32 32) u78 78) u96 96),Z1001,Z1001⟩,⟨Z1878,(R Z6236 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z7057 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z3722,Z356,Z356⟩,⟨(R u87 Z1195 87),(R (R Z5276 u32 32) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2055,(R Z6446 u64 64),Z2055,Z2055⟩,⟨Z2804,(R Z7295 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z506 u78 78),Z4120,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1373,(R (R Z5715 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u107 Z2229 107),Z6741,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2982,Z7431,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3291 124),(R Z7816 u64 64),(R u65 Z69 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z4588 u32 32) u96 96),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1731,Z6058,Z1731,Z1731⟩,⟨(R u49 Z2496 49),(R Z6917 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3524,Z244,Z244⟩,⟨Z1031,(R (R Z5015 u32 32) u96 96),Z1031,Z1031⟩,⟨(R u109 Z1925 109),(R Z6288 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2663 124),Z7111,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z384,Z3773,Z384,Z384⟩,⟨(R u87 Z1234 87),(R (R Z5378 u32 32) u96 96),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2078,Z6502,Z2078,Z2078⟩,⟨Z2834,(R Z7318 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4172 u78 78) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1400,(R (R Z5768 u32 32) u96 96),Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R Z6772 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7477,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z908 u22 22),(R (R Z4741 u32 32) u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1779,(R Z6108 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6943,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3579,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1082 87),(R (R Z5096 u22 22) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u118 Z1975 118),Z6338,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7164,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z402,Z3845,Z402,Z402⟩,⟨Z1292,(R (R (R Z5471 u22 22) u32 32) u96 96),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6648,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u118 Z2878 118),(R (R Z7342 u16 16) u64 64),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z596,Z4248,Z596,Z596⟩,⟨(R u30 Z1467 30),(R Z5791 u112 112),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2311 45),Z6794,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7556 u64 64),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3153,Z7641,(R u65 Z24 65)⟩,⟨(R u109 Z660 109),(R (R Z4476 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1529 30),Z5980,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u45 Z2333 45),Z6857,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z183,Z3418,Z183,Z183⟩,⟨Z970,(R (R Z4864 u32 32) u96 96),Z970,Z970⟩,⟨Z1859,Z6184,Z1859,Z1859⟩,⟨Z2575,Z7024,Z2575,Z2575⟩⟩,⟨⟨Z333,Z3675,Z333,Z333⟩,⟨(R u87 Z1183 87),(R (R Z5198 u32 32) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2032,Z6406,Z2032,Z2032⟩,⟨(R u118 Z2780 118),(R Z7237 u64 64),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z472,(R Z3979 u78 78),Z472,Z472⟩,⟨(R u92 Z1336 92),(R (R Z5666 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2213 43),Z6716,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2956,Z7399,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3238,(R Z7687 u64 64),(R u1 Z41 1)⟩,⟨Z758,(R (R Z4568 u32 32) u96 96),Z758,Z758⟩,⟨Z1614,(R Z6026 u64 64),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6886,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3493,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1017 92),(R (R Z4927 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1884,(R Z6246 u16 16),Z1884,Z1884⟩,⟨Z2640,(R Z7063 u16 16),Z2640,Z2640⟩⟩,⟨⟨Z363,Z3741,Z363,Z363⟩,⟨(R u87 Z1199 87),(R (R Z5342 u32 32) u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2059,Z6464,Z2059,Z2059⟩,⟨Z2815,(R Z7301 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4132 u22 22) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1384 u28 28),(R (R Z5754 u32 32) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2234 107),Z6746,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2986 124),Z7439,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3314 u96 96) u112 112),Z7824,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1746,Z6076,Z1746,Z1746⟩,⟨(R u113 Z2506 113),(R Z6921 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3547,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1038,(R (R Z5020 u32 32) u96 96),Z1038,Z1038⟩,⟨Z1939,Z6294,Z1939,Z1939⟩,⟨(R u124 Z2669 124),Z7122,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z388,Z3795,Z388,Z388⟩,⟨(R Z1253 u96 96),(R Z5398 u112 112),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2085,Z6514,Z2085,Z2085⟩,⟨Z2850,(R Z7324 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z557 107),(R Z4196 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1441 92),(R (R Z5773 u32 32) u96 96),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6777 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3041 107),(R Z7487 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z159,Z3357,Z159,Z159⟩,⟨Z926,(R (R Z4774 u32 32) u96 96),Z926,Z926⟩,⟨Z1784,Z6118,Z1784,Z1784⟩,⟨Z2522,Z6969,Z2522,Z2522⟩⟩,⟨⟨(R Z298 u78 78),Z3603,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u118 Z1125 118),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1983 118),Z6356,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u113 Z2720 113),(R Z7176 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1301,Z5592,Z1301,Z1301⟩,⟨Z2155,Z6664,Z2155,Z2155⟩,⟨(R u118 Z2882 118),(R Z7350 u16 16),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u92 Z603 92),Z4280,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u30 Z1475 30),(R Z5818 u112 112),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7565 u64 64),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36686 ok36686)
