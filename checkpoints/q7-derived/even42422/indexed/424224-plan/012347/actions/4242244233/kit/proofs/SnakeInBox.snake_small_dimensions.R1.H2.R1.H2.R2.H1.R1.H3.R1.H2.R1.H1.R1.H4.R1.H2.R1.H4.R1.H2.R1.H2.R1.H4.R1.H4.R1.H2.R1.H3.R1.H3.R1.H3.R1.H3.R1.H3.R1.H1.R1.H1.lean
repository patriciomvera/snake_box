import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s27397 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202023) (lf 3589) (lf 3589)) (node (lf 17055261) (lf 12389920559128) (lf 17055261) (lf 17055261)) (node (lf 17062194719) (lf 34136980526) (lf 17062194719) (lf 17062194719)) (node (lf 54851) (lf 8174478943081510) (lf 54851) (lf 54851))) (node (node (lf 27017941639) (lf 218453) (lf 27017941639) (lf 27017941639)) (node (lf 23264578189) (lf 17338547059740) (lf 23264578189) (lf 23264578189)) (node (lf 8106588688450694) (lf 8954174695340104) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28087851) (lf 15968447265852) (lf 28087851) (lf 28087851))) (node (node (lf 27824823943) (lf 99880) (lf 27824823943) (lf 27824823943)) (node (lf 17064465) (lf 12392632707102) (lf 17064465) (lf 17064465)) (node (lf 10892383759) (lf 14311925774344) (lf 10892383759) (lf 10892383759)) (lf 64349875)) (node (node (lf 28635902613) (lf 17336668016656) (lf 28635902613) (lf 28635902613)) (node (lf 33201942183) (lf 12806026982452) (lf 33201942183) (lf 33201942183)) (node (lf 60951) (lf 11289874155540) (lf 60951) (lf 60951)) (lf 34560931519))) (node (node (node (lf 6836920372497540) (lf 213303) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 91811) (lf 6556683130660888) (lf 91811) (lf 91811)) (node (lf 34275686063) (lf 8951010915032116) (lf 34275686063) (lf 34275686063)) (node (lf 8530729332999330) (lf 8389845784776742) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 40704651) (lf 209257) (lf 40704651) (lf 40704651)) (node (lf 6589009423) (lf 33868019740) (lf 6589009423) (lf 6589009423)) (node (lf 31325523593) (lf 23912544306) (lf 31325523593) (lf 31325523593)) (node (lf 31871310509) (lf 16248963387452) (lf 31871310509) (lf 31871310509))) (node (node (lf 12853775) (lf 52528712) (lf 12853775) (lf 12853775)) (node (lf 32664021683) (lf 24200636446) (lf 32664021683) (lf 32664021683)) (node (lf 16383207115918) (lf 9776971914252) (lf 16383207115918) (lf 16383207115918)) (lf 17350251358388)) (node (node (lf 40185479) (lf 8878438315219984) (lf 40185479) (lf 40185479)) (node (lf 8471209515) (lf 52516936) (lf 8471209515) (lf 8471209515)) (node (lf 111317) (lf 15962810120212) (lf 111317) (lf 111317)) (lf 67501821))) (node (node (node (lf 43326085) (lf 215361) (lf 43326085) (lf 43326085)) (node (lf 12530342511750) (lf 7190414149841944) (lf 12530342511750) (lf 12530342511750)) (node (lf 50691761) (lf 33870641206) (lf 50691761) (lf 50691761)) (node (lf 64342725) (lf 9023439901874218) (lf 64342725) (lf 64342725))) (node (node (lf 27560057483) (lf 213919) (lf 27560057483) (lf 27560057483)) (node (lf 23802500751) (lf 47212572) (lf 23802500751) (lf 23802500751)) (node (lf 20748875) (lf 17624968783955) (lf 20748875) (lf 20748875)) (node (lf 17074789935) (lf 9023992342046782) (lf 17074789935) (lf 17074789935))) (node (node (lf 28097979023) (lf 6343651677450256) (lf 28097979023) (lf 28097979023)) (node (lf 15719492133) (lf 26885001246) (lf 15719492133) (lf 15719492133)) (node (lf 28105872017) (lf 12250873095180) (lf 28105872017) (lf 28105872017)) (lf 66451187)) (node (node (lf 14863981684872) (lf 8950044010512400) (lf 14863981684872) (lf 14863981684872)) (node (lf 8809174868251802) (lf 7471479764576302) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 113307) (lf 9023574388038676) (lf 113307) (lf 113307)) (lf 208137))) (node (node (node (lf 43855495) (lf 206155) (lf 43855495) (lf 43855495)) (node (lf 10488934797427722) (lf 27688737816) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 30791799493) (lf 7261750335934528) (lf 30791799493) (lf 30791799493)) (node (lf 119401) (lf 9020691928090672) (lf 119401) (lf 119401))) (node (node (lf 10615537167) (lf 42803216) (lf 10615537167) (lf 10615537167)) (node (lf 32128196239) (lf 17481623703580) (lf 32128196239) (lf 32128196239)) (node (lf 31864494795) (lf 11288263542792) (lf 31864494795) (lf 31864494795)) (node (lf 33873457) (lf 9023998784497774) (lf 33873457) (lf 33873457))) (node (node (lf 7400970914441363) (lf 17336668010512) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8470160935) (lf 47737896) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214411523140) (lf 11701385712654) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 6849983638762731580)) (node (node (lf 16005653) (lf 12527360030744) (lf 16005653) (lf 16005653)) (node (lf 8740697631) (lf 25815449646) (lf 8740697631) (lf 8740697631)) (node (lf 129757) (lf 9019453366887460) (lf 129757) (lf 129757)) (lf 211229)))) (node (node (node (node (lf 69253) (lf 203051) (lf 69253) (lf 69253)) (node (lf 7614993) (lf 11980314270744) (lf 7614993) (lf 7614993)) (node (lf 25954186911) (lf 8878992902876212) (lf 25954186911) (lf 25954186911)) (node (lf 124645) (lf 8174891259944998) (lf 124645) (lf 124645))) (node (node (lf 27017945737) (lf 214359) (lf 27017945737) (lf 27017945737)) (node (lf 31856089741) (lf 25786601500) (lf 31856089741) (lf 31856089741)) (node (lf 14114132549) (lf 33876408396) (lf 14114132549) (lf 14114132549)) (node (lf 62248619) (lf 17617720998972) (lf 62248619) (lf 62248619))) (node (node (lf 7259957204161670) (lf 13217511014446) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25950510737) (lf 17340435068958) (lf 25950510737) (lf 25950510737)) (node (lf 6020685853485732878) (lf 17610473240584) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 125557)) (node (node (lf 14592728181394) (lf 12804945900560) (lf 14592728181394) (lf 14592728181394)) (node (lf 50687641) (lf 17478951435316) (lf 50687641) (lf 50687641)) (node (lf 126681) (lf 11427313110036) (lf 126681) (lf 126681)) (lf 34291441343))) (node (node (node (lf 18092549) (lf 210235) (lf 18092549) (lf 18092549)) (node (lf 24338844293) (lf 7471476811786264) (lf 24338844293) (lf 24338844293)) (node (lf 34275683999) (lf 8954172010985524) (lf 34275683999) (lf 34275683999)) (node (lf 28625477) (lf 12117460672554) (lf 28625477) (lf 28625477))) (node (node (lf 44906123) (lf 211313) (lf 44906123) (lf 44906123)) (node (lf 6319525391) (lf 12805191785500) (lf 6319525391) (lf 6319525391)) (node (lf 31325522569) (lf 31165818428) (lf 31325522569) (lf 31325522569)) (node (lf 17349179197644) (lf 16386939738172) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 10876099081) (lf 55674452) (lf 10876099081) (lf 10876099081)) (node (lf 8527424343074466) (lf 24469072926) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 21274189) (lf 6202638773266444) (lf 21274189) (lf 21274189)) (lf 64874167)) (node (node (lf 41758343) (lf 24196966416) (lf 41758343) (lf 41758343)) (node (lf 5660817756472759322) (lf 17482172660812) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 111257) (lf 17612083853332) (lf 111257) (lf 111257)) (lf 34560669888))) (node (node (node (lf 51726981) (lf 222127) (lf 51726981) (lf 51726981)) (node (lf 8104935922943110) (lf 8949632767390744) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34410429616) (lf 8950049647657018) (lf 34410429616) (lf 34410429616)) (node (lf 118375) (lf 14317294483504) (lf 118375) (lf 118375))) (node (node (lf 27560057477) (lf 221565) (lf 27560057477) (lf 27560057477)) (node (lf 25682075279) (lf 17341768297500) (lf 25682075279) (lf 25682075279)) (node (lf 54367883) (lf 6202088480577544) (lf 54367883) (lf 54367883)) (node (lf 17486886587598) (lf 9023443391535172) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 28097979017) (lf 20438855696) (lf 28097979017) (lf 28097979017)) (node (lf 10844766129637396) (lf 27690310686) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 54893201) (lf 16786373244940) (lf 54893201) (lf 54893201)) (lf 66975419)) (node (node (lf 15482395) (lf 7262018771392528) (lf 15482395) (lf 15482395)) (node (lf 8202775069) (lf 6767929756511278) (lf 8202775069) (lf 8202775069)) (node (lf 104091) (lf 6696460157996068) (lf 104091) (lf 104091)) (lf 206093))) (node (node (node (lf 5507387911) (lf 216397) (lf 5507387911) (lf 5507387911)) (node (lf 25144679083) (lf 8951419473799192) (lf 25144679083) (lf 25144679083)) (node (lf 7473132551373956) (lf 28504533056) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 12673603213496360) (lf 9021516561817648) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 21378702987) (lf 12391423174680) (lf 21378702987) (lf 21378702987)) (node (lf 8386960926004366) (lf 54041628) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 28105345677) (lf 9018487536109576) (lf 28105345677) (lf 28105345677)) (lf 33872433)) (node (node (lf 7121154581) (lf 6132957760207888) (lf 7121154581) (lf 7121154581)) (node (lf 10915272581729302) (lf 13769684058152) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8600134121530564) (lf 12251141530638) (lf 8600134121530564) (lf 8600134121530564)) (lf 17626208790748)) (node (node (lf 5119330265992800268) (lf 14588952197144) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062723127) (lf 7262022797924398) (lf 17062723127) (lf 17062723127)) (node (lf 48719) (lf 16377276037156) (lf 48719) (lf 48719)) (lf 220445)))) (node (node (node (node (lf 99973) (lf 220463) (lf 99973) (lf 99973)) (node (lf 19799807113232) (lf 17340433496088) (lf 19799807113232) (lf 19799807113232)) (node (lf 34276212407) (lf 25817022516) (lf 34276212407) (lf 34276212407)) (node (lf 124647) (lf 13078997006374) (lf 124647) (lf 124647))) (node (node (lf 13764332424324) (lf 212315) (lf 13764332424324) (lf 13764332424324)) (node (lf 16241464267916) (lf 20508) (lf 16241464267916) (lf 16241464267916)) (node (lf 5912387943877872708) (lf 33876932686) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65918635) (lf 16381571008572) (lf 65918635) (lf 65918635))) (node (node (lf 74257) (lf 51213370) (lf 74257) (lf 74257)) (node (lf 91699) (lf 6556271619103774) (lf 91699) (lf 91699)) (node (lf 28105870991) (lf 8388192490790920) (lf 28105870991) (lf 28105870991)) (lf 34021427893)) (node (node (lf 77335) (lf 17340431398928) (lf 77335) (lf 77335)) (node (lf 47802520) (lf 17341780916278) (lf 47802520) (lf 47802520)) (node (lf 126663) (lf 8385995078131732) (lf 126663) (lf 126663)) (lf 17626476174526))) (node (node (node (lf 9710085) (lf 219451) (lf 9710085) (lf 9710085)) (node (lf 15692243223684) (lf 6556820569615384) (lf 15692243223684) (lf 15692243223684)) (node (lf 8950050334530718) (lf 8949636793922614) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 26511909) (lf 8315766725174314) (lf 26511909) (lf 26511909))) (node (node (lf 10342375949) (lf 218023) (lf 10342375949) (lf 10342375949)) (node (lf 14910510607) (lf 14179586563100) (lf 14910510607) (lf 14910510607)) (node (lf 31329718921) (lf 31999188028) (lf 31329718921) (lf 31329718921)) (node (lf 17349177612460) (lf 17624968783932) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 12853769) (lf 66160252) (lf 12853769) (lf 12853769)) (node (lf 92725) (lf 7190414955148318) (lf 92725) (lf 92725)) (node (lf 21273161) (lf 11288800413708) (lf 21273161) (lf 21273161)) (lf 17487962426550)) (node (node (lf 6564361) (lf 8878988071037968) (lf 6564361) (lf 6564361)) (node (lf 33738815147) (lf 55662676) (lf 33738815147) (lf 33738815147)) (node (lf 42571) (lf 8176263233570836) (lf 42571) (lf 42571)) (lf 203659))) (node (node (node (lf 10231303) (lf 206149) (lf 10231303) (lf 10231303)) (node (lf 6587436553) (lf 8879676339552280) (lf 6587436553) (lf 6587436553)) (node (lf 102083) (lf 7473268081597498) (lf 102083) (lf 102083)) (node (lf 62771943) (lf 16791205083184) (lf 62771943) (lf 62771943))) (node (node (lf 14041895736452) (lf 215423) (lf 14041895736452) (lf 14041895736452)) (node (lf 23533014671) (lf 17342305170460) (lf 23533014671) (lf 23533014671)) (node (lf 14649955853) (lf 6202225919532040) (lf 14649955853) (lf 14649955853)) (node (lf 17486885526702) (lf 9023582441102416) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 14317311564936) (lf 19337852944) (lf 14317311564936) (lf 14317311564936)) (node (lf 32930883237) (lf 34132786206) (lf 32930883237) (lf 32930883237)) (node (lf 58963) (lf 8319473550413836) (lf 58963) (lf 58963)) (lf 17346914925)) (node (node (lf 49102491) (lf 28491950096) (lf 49102491) (lf 49102491)) (node (lf 16794286645) (lf 7049679613228078) (lf 16794286645) (lf 16794286645)) (node (lf 24422989) (lf 9018903611069476) (lf 24422989) (lf 24422989)) (lf 206095))) (node (node (node (lf 9808654857) (lf 215375) (lf 9808654857) (lf 9808654857)) (node (lf 31590276779) (lf 21216902172) (lf 31590276779) (lf 31590276779)) (node (lf 101959) (lf 8880507415730248) (lf 101959) (lf 101959)) (node (lf 31333140680) (lf 13080607619122) (lf 31333140680) (lf 31333140680))) (node (node (lf 23526186631) (lf 23371471900) (lf 23526186631) (lf 23526186631)) (node (lf 8737021481) (lf 66123804) (lf 8737021481) (lf 8737021481)) (node (lf 31863442061) (lf 8174200038640648) (lf 31863442061) (lf 31863442061)) (lf 33858097)) (node (node (lf 11422415381) (lf 6766276462525456) (lf 11422415381) (lf 11422415381)) (node (lf 64843443) (lf 52465704) (lf 64843443) (lf 64843443)) (node (lf 8600133718083732) (lf 16786641680398) (lf 8600133718083732) (lf 8600133718083732)) (lf 130687)) (node (node (lf 25677346447) (lf 10878088920088) (lf 25677346447) (lf 25677346447)) (node (lf 8471211567) (lf 7473266470984750) (lf 8471211567) (lf 8471211567)) (node (lf 67482321) (lf 9020278000614436) (lf 67482321) (lf 67482321)) (lf 206113)))) (node (node (node (node (lf 75403) (lf 214325) (lf 75403) (lf 75403)) (node (lf 26147) (lf 7471064494922776) (lf 26147) (lf 26147)) (node (lf 25684700847) (lf 8880504731375668) (lf 25684700847) (lf 25684700847)) (node (lf 120515) (lf 8386959566732326) (lf 120515) (lf 120515))) (node (node (lf 11278859) (lf 220075) (lf 11278859) (lf 11278859)) (node (lf 8468586027) (lf 27425544220) (lf 8468586027) (lf 8468586027)) (node (lf 31325523653) (lf 34146942036) (lf 31325523653) (lf 31325523653)) (node (lf 28625485) (lf 16245742149692) (lf 28625485) (lf 28625485))) (node (node (lf 10876100109) (lf 50366016) (lf 10876100109) (lf 10876100109)) (node (lf 15450533427) (lf 6556683935967262) (lf 15450533427) (lf 15450533427)) (node (lf 32132402831) (lf 8601222870259720) (lf 32132402831) (lf 32132402831)) (lf 17350255036596)) (node (node (lf 14433815) (lf 6556269740055568) (lf 14433815) (lf 14433815)) (node (lf 8471737907) (lf 48846906) (lf 8471737907) (lf 8471737907)) (node (lf 111193) (lf 8597238751192084) (lf 111193) (lf 111193)) (lf 17347443265))) (node (node (node (lf 39129733) (lf 208189) (lf 39129733) (lf 39129733)) (node (lf 5299825134215644166) (lf 8878989144779800) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33849919) (lf 27428165686) (lf 33849919) (lf 33849919)) (node (lf 61196965) (lf 17615036643370) (lf 61196965) (lf 61196965))) (node (node (lf 9434636550935556) (lf 199555) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 5444222897855681550) (lf 17478134029340) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8177644761352328) (lf 34393335356) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33349199) (lf 9023167708319806) (lf 33349199) (lf 33349199))) (node (node (lf 23794622093) (lf 5569595485728784) (lf 23794622093) (lf 23794622093)) (node (lf 7126927893) (lf 8949633572697118) (lf 7126927893) (lf 7126927893)) (node (lf 28105874121) (lf 12113434140684) (lf 28105874121) (lf 28105874121)) (lf 33355379)) (node (node (lf 40185481) (lf 8879262948946960) (lf 40185481) (lf 40185481)) (node (lf 17205419664554) (lf 17488615111804) (lf 17205419664554) (lf 17205419664554)) (node (lf 6237280849675981850) (lf 8600949602963476) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 198921))) (node (node (node (lf 52236935) (lf 214345) (lf 52236935) (lf 52236935)) (node (lf 14105727525) (lf 8880226095370264) (lf 14105727525) (lf 14105727525)) (node (lf 13576213061) (lf 8951424037201978) (lf 13576213061) (lf 13576213061)) (node (lf 62770887) (lf 8175854674803760) (lf 62770887) (lf 62770887))) (node (node (lf 10611335695) (lf 209281) (lf 10611335695) (lf 10611335695)) (node (lf 32123999887) (lf 17480549957660) (lf 32123999887) (lf 32123999887)) (node (lf 5984585725245949964) (lf 8172963088050184) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 33873513) (lf 9023997979191400) (lf 33873513) (lf 33873513))) (node (node (lf 39660179) (lf 13213483677712) (lf 39660179) (lf 39660179)) (node (lf 64318101) (lf 45636648) (lf 64318101) (lf 64318101)) (node (lf 124627) (lf 8595176361568270) (lf 124627) (lf 124627)) (lf 6849983639570143324)) (node (node (lf 7616013) (lf 10878086297624) (lf 7616013) (lf 7616013)) (node (lf 11126791401141300) (lf 25010140206) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 24418845) (lf 8174890991509540) (lf 24418845) (lf 24418845)) (lf 211225))) (node (node (node (lf 4758337233296296964) (lf 211285) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8245948290253962) (lf 13215362726940) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 60658375) (lf 28506630216) (lf 60658375) (lf 60658375)) (node (lf 29153899) (lf 17616110385202) (lf 29153899) (lf 29153899))) (node (node (lf 27829019279) (lf 99868) (lf 27829019279) (lf 27829019279)) (node (lf 17064495) (lf 12528165343262) (lf 17064495) (lf 17064495)) (node (lf 8318658068976780) (lf 12112897269768) (lf 8318658068976780) (lf 8318658068976780)) (lf 12956659544530992)) (node (node (lf 24333593235) (lf 12388846817296) (lf 24333593235) (lf 24333593235)) (node (lf 64843431) (lf 55617576) (lf 64843431) (lf 64843431)) (node (lf 42567) (lf 9023161265868814) (lf 42567) (lf 42567)) (lf 6886012573489609790)) (node (node (lf 25543126158) (lf 7469964983286808) (lf 25543126158) (lf 25543126158)) (node (lf 17062196783) (lf 28499814446) (lf 17062196783) (lf 17062196783)) (node (lf 67221712) (lf 8389845516341284) (lf 67221712) (lf 67221712)) (lf 207141))))) (node (node (node (node (node (lf 5637) (lf 207143) (lf 5637) (lf 5637)) (node (lf 8139281) (lf 13214557425688) (lf 8139281) (lf 8139281)) (node (lf 17062190623) (lf 8954171205679150) (lf 17062190623) (lf 17062190623)) (node (lf 6381115388755739682) (lf 12116923801638) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 20573393541) (lf 221525) (lf 20573393541) (lf 20573393541)) (node (lf 31855040165) (lf 17475986537500) (lf 31855040165) (lf 31855040165)) (node (lf 102985) (lf 27702369356) (lf 102985) (lf 102985)) (node (lf 62773995) (lf 16243326221372) (lf 62773995) (lf 62773995))) (node (node (lf 27829026447) (lf 88099) (lf 27829026447) (lf 27829026447)) (node (lf 10700453750263824) (lf 14041900161054) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 14919441935) (lf 15961199507464) (lf 14919441935) (lf 14919441935)) (lf 64874163)) (node (node (lf 28635900549) (lf 17474107494416) (lf 28635900549) (lf 28635900549)) (node (lf 8668436843023510) (lf 14042977572916) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6165082517612825622) (lf 8174064210298900) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34560929519))) (node (node (node (lf 3412485) (lf 214327) (lf 3412485) (lf 3412485)) (node (lf 10277415441155076) (lf 6767789364766744) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 34275686047) (lf 28501387316) (lf 34275686047) (lf 34275686047)) (node (lf 117349) (lf 9023164487094310) (lf 117349) (lf 117349))) (node (node (lf 44898955) (lf 199021) (lf 44898955) (lf 44898955)) (node (lf 14911036967) (lf 34136456220) (lf 14911036967) (lf 14911036967)) (node (lf 31327621829) (lf 23915690034) (lf 31327621829) (lf 31327621829)) (node (lf 34019330733) (lf 16386402865212) (lf 34019330733) (lf 34019330733))) (node (node (lf 21242383) (lf 53577292) (lf 21242383) (lf 21242383)) (node (lf 25146779283) (lf 8878852511131678) (lf 25146779283) (lf 25146779283)) (node (lf 16383071587470) (lf 9016976244481036) (lf 16383071587470) (lf 16383071587470)) (lf 126583)) (node (node (lf 48050839) (lf 8948807059921936) (lf 48050839) (lf 48050839)) (node (lf 16524273195) (lf 14183637752908) (lf 16524273195) (lf 16524273195)) (node (lf 56994505) (lf 16237689075732) (lf 56994505) (lf 56994505)) (lf 34560932545))) (node (node (node (lf 51714693) (lf 217409) (lf 51714693) (lf 51714693)) (node (lf 15829952974498) (lf 7471889128649752) (lf 15829952974498) (lf 15829952974498)) (node (lf 67470015) (lf 34139077686) (lf 67470015) (lf 67470015)) (node (lf 64342693) (lf 9023577340828714) (lf 64342693) (lf 64342693))) (node (node (lf 23257750149) (lf 215421) (lf 23257750149) (lf 23257750149)) (node (lf 32124526251) (lf 12806265531420) (lf 32124526251) (lf 32124526251)) (node (lf 5948486421909898250) (lf 5005819820644360) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 34288293551) (lf 8177094309748804) (lf 34288293551) (lf 34288293551))) (node (node (lf 23794621065) (lf 6414020422152208) (lf 23794621065) (lf 23794621065)) (node (lf 15719492117) (lf 8880226900676638) (lf 15719492117) (lf 15719492117)) (node (lf 54894225) (lf 14312462645260) (lf 54894225) (lf 54894225)) (lf 66451131)) (node (node (lf 79387) (lf 7191375148781584) (lf 79387) (lf 79387)) (node (lf 8740173365) (lf 24204830766) (lf 8740173365) (lf 8740173365)) (node (lf 128723) (lf 9023986704902164) (lf 128723) (lf 128723)) (lf 198925))) (node (node (node (lf 52252295) (lf 211277) (lf 52252295) (lf 52252295)) (node (lf 10492234943714850) (lf 8880638412233752) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 30788651653) (lf 26893914176) (lf 30788651653) (lf 30788651653)) (node (lf 27577929) (lf 8177091625394224) (lf 27577929) (lf 27577929))) (node (node (lf 4865508142411944966) (lf 37783056) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6697148857535630) (lf 14183613110300) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28105348749) (lf 6696318960945160) (lf 28105348749) (lf 28105348749)) (lf 29139505)) (node (node (lf 76309) (lf 17474107488272) (lf 76309) (lf 76309)) (node (lf 10911423350197270) (lf 17479207775272) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 6128138514200037396) (lf 12113702576142) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34560407285)) (node (node (lf 16005645) (lf 13214557419544) (lf 16005645) (lf 16005645)) (node (lf 17062723131) (lf 26889195566) (lf 17062723131) (lf 17062723131)) (node (lf 58043085) (lf 13078728570916) (lf 58043085) (lf 58043085)) (lf 212253)))) (node (node (node (node (lf 71301) (lf 207147) (lf 71301) (lf 71301)) (node (lf 17054233) (lf 12392631134232) (lf 17054233) (lf 17054233)) (node (lf 34276212411) (lf 25011713076) (lf 34276212411) (lf 34276212411)) (node (lf 117443) (lf 8385997494050854) (lf 117443) (lf 117443))) (node (node (lf 10464723799172) (lf 217431) (lf 10464723799172) (lf 10464723799172)) (node (lf 12117892221068) (lf 26862440476) (lf 12117892221068) (lf 12117892221068)) (node (lf 10890807817) (lf 34144844876) (lf 10890807817) (lf 10890807817)) (node (lf 65920747) (lf 14319978842172) (lf 65920747) (lf 65920747))) (node (node (lf 7259959083474570) (lf 51210292) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25950509713) (lf 17477874023454) (lf 25950509713) (lf 25950509713)) (node (lf 6020685853485730830) (lf 7331424369671176) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 16807938645)) (node (node (lf 7471476828873860) (lf 14041896491024) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 50686617) (lf 12806295417910) (lf 50686617) (lf 50686617)) (node (lf 111255) (lf 9018626585676820) (lf 111255) (lf 111255)) (lf 17626477227246))) (node (node (node (lf 5511685) (lf 212283) (lf 5511685) (lf 5511685)) (node (lf 30783396517) (lf 24199063576) (lf 30783396517) (lf 30783396517)) (node (lf 34275679903) (lf 6768205708162102) (lf 34275679903) (lf 34275679903)) (node (lf 28625445) (lf 6697148158074922) (lf 28625445) (lf 28625445))) (node (node (lf 53302923) (lf 213361) (lf 53302923) (lf 53302923)) (node (lf 14910510631) (lf 13217510218780) (lf 14910510631) (lf 14910510631)) (node (lf 31329723081) (lf 31165824572) (lf 31329723081) (lf 31329723081)) (node (lf 17349179197612) (lf 16799258171452) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 12853773) (lf 17483234322467) (lf 12853773) (lf 12853773)) (node (lf 8527149196461202) (lf 8949358694788126) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 21274185) (lf 8172963624921100) (lf 21274185) (lf 21274185)) (lf 66973415)) (node (node (lf 48053911) (lf 8878850632083472) (lf 48053911) (lf 48053911)) (node (lf 5660817893911712794) (lf 54089806) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 56988313) (lf 8386957150813204) (lf 56988313) (lf 56988313)) (lf 197891))) (node (node (node (lf 69127) (lf 198981) (lf 69127) (lf 69127)) (node (lf 6587436581) (lf 7050088977301528) (lf 6587436581) (lf 6587436581)) (node (lf 35395) (lf 7472855764734010) (lf 35395) (lf 35395)) (node (lf 29151847) (lf 15966568216624) (lf 29151847) (lf 29151847))) (node (node (lf 11839114384516) (lf 210303) (lf 11839114384516) (lf 11839114384516)) (node (lf 32128197295) (lf 17479207775260) (lf 32128197295) (lf 32128197295)) (node (lf 8247326714725514) (lf 9638996088840) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17486886587566) (lf 9023580830489668) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 12114126772360) (lf 8876926486720528) (lf 12114126772360) (lf 12114126772360)) (node (lf 47539877) (lf 28495620126) (lf 47539877) (lf 47539877)) (node (lf 54891153) (lf 9020687096252428) (lf 54891153) (lf 54891153)) (lf 65918651)) (node (node (lf 15480339) (lf 27418204176) (lf 15480339) (lf 15480339)) (node (lf 16793237045) (lf 24473267246) (lf 16793237045) (lf 16793237045)) (node (lf 128667) (lf 7329778860313636) (lf 128667) (lf 128667)) (lf 197903))) (node (node (node (lf 5509489161) (lf 218445) (lf 5509489161) (lf 5509489161)) (node (lf 31587130027) (lf 33862776856) (lf 31587130027) (lf 31587130027)) (node (lf 8036082504795268) (lf 33873262656) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 31333140680) (lf 9023165829271600) (lf 31333140680) (lf 31333140680))) (node (node (lf 23526186635) (lf 14590446446616) (lf 23526186635) (lf 23526186635)) (node (lf 8386960926002318) (lf 17482429013020) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 29717011085) (lf 6203875186985992) (lf 29717011085) (lf 29717011085)) (lf 33870417)) (node (node (lf 11416121877) (lf 6344063994313744) (lf 11416121877) (lf 11416121877)) (node (lf 50163379) (lf 14044563013672) (lf 50163379) (lf 50163379)) (node (lf 7755433910044820) (lf 14312731080718) (lf 7755433910044820) (lf 7755433910044820)) (lf 17626208786652)) (node (node (lf 81439) (lf 39860248) (lf 81439) (lf 81439)) (node (lf 8740691487) (lf 27426068526) (lf 8740691487) (lf 8740691487)) (node (lf 65119) (lf 16789594470436) (lf 65119) (lf 65119)) (lf 213279)))) (node (node (node (node (lf 71303) (lf 198961) (lf 71303) (lf 71303)) (node (lf 18979) (lf 6345164579691544) (lf 18979) (lf 18979)) (node (lf 25954180767) (lf 26890768436) (lf 25954180767) (lf 25954180767)) (node (lf 118467) (lf 16240104994854) (lf 118467) (lf 118467))) (node (node (lf 13764334260870) (lf 217435) (lf 13764334260870) (lf 13764334260870)) (node (lf 16241060825228) (lf 33855393820) (lf 16241060825228) (lf 16241060825228)) (node (lf 5911824443228325896) (lf 34145369166) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61707947) (lf 16793889441852) (lf 61707947) (lf 61707947))) (node (node (lf 2285640201) (lf 14182024780864) (lf 2285640201) (lf 2285640201)) (node (lf 7933291059) (lf 6767377853209630) (lf 7933291059) (lf 7933291059)) (node (lf 32132931215) (lf 8599298724896776) (lf 32132931215) (lf 32132931215)) (lf 34021419701)) (node (node (lf 8139287) (lf 17477870353424) (lf 8139287) (lf 8139287)) (node (lf 50424984) (lf 17479219870774) (lf 50424984) (lf 50424984)) (node (lf 102039) (lf 8597101312237588) (lf 102039) (lf 102039)) (lf 17557085609150))) (node (node (node (lf 18098693) (lf 220475) (lf 18098693) (lf 18098693)) (node (lf 7394316839) (lf 6767926803721240) (lf 7394316839) (lf 7394316839)) (node (lf 8949980942916766) (lf 25817546806) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 62247653) (lf 16240641865770) (lf 62247653) (lf 62247653))) (node (node (lf 10342373893) (lf 219505) (lf 10342373893) (lf 10342373893)) (node (lf 8468057615) (lf 14591904996380) (lf 8468057615) (lf 8468057615)) (node (lf 8177645701663940) (lf 32779576892) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 122479) (lf 7331843934292030) (lf 122479) (lf 122479))) (node (node (lf 21242377) (lf 66668158) (lf 21242377) (lf 21242377)) (node (lf 8201201189) (lf 7471889933956126) (lf 8201201189) (lf 8201201189)) (node (lf 10891858449) (lf 6203875723856908) (lf 10891858449) (lf 10891858449)) (lf 128635)) (node (node (lf 9857674860046344) (lf 8949356815739920) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25145726619) (lf 17345807448148) (lf 25145726619) (lf 25145726619)) (node (lf 63051) (lf 9020688169994260) (lf 63051) (lf 63051)) (lf 206083))) (node (node (node (lf 37556871) (lf 209221) (lf 37556871) (lf 37556871)) (node (lf 14105727527) (lf 8950045084254232) (lf 14105727527) (lf 14105727527)) (node (lf 104131) (lf 27697650746) (lf 104131) (lf 104131)) (node (lf 64869095) (lf 17615841949744) (lf 64869095) (lf 64869095))) (node (node (lf 14041896524420) (lf 217471) (lf 14041896524420) (lf 14041896524420)) (node (lf 32123999911) (lf 17479744648220) (lf 32123999911) (lf 32123999911)) (node (lf 10891856397) (lf 9776435043336) (lf 10891856397) (lf 10891856397)) (node (lf 29153897) (lf 8601235755161704) (lf 29153897) (lf 29153897))) (node (node (lf 14317311563912) (lf 23123212304) (lf 14317311563912) (lf 14317311563912)) (node (lf 32930883221) (lf 88104) (lf 32930883221) (lf 32930883221)) (node (lf 42515) (lf 9023435875342348) (lf 42515) (lf 42515)) (lf 17346914877)) (node (node (lf 49100435) (lf 33860679696) (lf 49100435) (lf 49100435)) (node (lf 16794286621) (lf 7190417102631982) (lf 16794286621) (lf 16794286621)) (node (lf 32815701) (lf 12116655366180) (lf 32815701) (lf 32815701)) (lf 214291))) (node (node (node (lf 4757210232804084740) (lf 216399) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6556273527833738) (lf 23126883356) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 20746823) (lf 7473269960645704) (lf 20746823) (lf 20746823)) (node (lf 61197512) (lf 16241715607602) (lf 61197512) (lf 61197512))) (node (node (lf 27821153927) (lf 17948) (lf 27821153927) (lf 27821153927)) (node (lf 6589010449) (lf 66649116) (lf 6589010449) (lf 6589010449)) (node (lf 8318658068976836) (lf 8385306272746504) (lf 8318658068976836) (lf 8318658068976836)) (lf 12956659814027344)) (node (node (lf 4973805503337735172) (lf 21244165136) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 50163367) (lf 53516328) (lf 50163367) (lf 50163367)) (node (lf 45639) (lf 17611278546958) (lf 45639) (lf 45639)) (lf 6886012574028586078)) (node (node (lf 21381065870) (lf 11840996260888) (lf 21381065870) (lf 21381065870)) (node (lf 8471211551) (lf 27694505006) (lf 8471211551) (lf 8471211551)) (node (lf 34417520848) (lf 9020690317477924) (lf 34417520848) (lf 34417520848)) (lf 198949)))) (node (node (node (node (lf 99979) (lf 219445) (lf 99979) (lf 99979)) (node (lf 84643) (lf 23393754136) (lf 84643) (lf 84643)) (node (lf 25684700831) (lf 8950873476077620) (lf 25684700831) (lf 25684700831)) (node (lf 120483) (lf 8598065800838182) (lf 120483) (lf 120483))) (node (node (lf 11279883) (lf 197987) (lf 11279883) (lf 11279883)) (node (lf 6589011471) (lf 27693980700) (lf 6589011471) (lf 6589011471)) (node (lf 27030030985) (lf 8954176305952852) (lf 27030030985) (lf 27030030985)) (node (lf 32823885) (lf 16383181627452) (lf 32823885) (lf 32823885))) (node (node (lf 4464137) (lf 51216448) (lf 4464137) (lf 4464137)) (node (lf 25146780339) (lf 6767790170073118) (lf 25146780339) (lf 25146780339)) (node (lf 16383207118022) (lf 9023435338471432) (lf 16383207118022) (lf 16383207118022)) (lf 17350255028404)) (node (node (lf 14429703) (lf 6767375974161424) (lf 14429703) (lf 14429703)) (node (lf 8471737899) (lf 17342317787194) (lf 8471737899) (lf 8471737899)) (node (lf 23374409) (lf 9019451219403796) (lf 23374409) (lf 23374409)) (lf 33881665))) (node (node (node (lf 43324037) (lf 209815) (lf 43324037) (lf 43324037)) (node (lf 5299825683971458054) (lf 8949357889481752) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33849917) (lf 7473267544726582) (lf 33849917) (lf 33849917)) (node (lf 64346853) (lf 8316591358901290) (lf 64346853) (lf 64346853))) (node (node (lf 9434638162336266) (lf 201607) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 5444222897855679502) (lf 12805997094940) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8177645701663880) (lf 16798746208360) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33349167) (lf 8390123883911230) (lf 33349167) (lf 33349167))) (node (node (lf 28089589389) (lf 10464698314768) (lf 28089589389) (lf 28089589389)) (node (lf 15717393957) (lf 25811255326) (lf 15717393957) (lf 15717393957)) (node (lf 54894285) (lf 7330462833860620) (lf 54894285) (lf 54894285)) (lf 33355371)) (node (node (lf 40184457) (lf 8949631693648912) (lf 40184457) (lf 40184457)) (node (lf 17205419664538) (lf 6415948594047022) (lf 17205419664538) (lf 17205419664538)) (node (lf 113363) (lf 9023162071175188) (lf 113363) (lf 113363)) (lf 200969))) (node (node (node (lf 39657095) (lf 216393) (lf 39657095) (lf 39657095)) (node (lf 14103628297) (lf 27420301336) (lf 14103628297) (lf 14103628297)) (node (lf 5840188786643076100) (lf 33871689786) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770855) (lf 8386960908909616) (lf 62770855) (lf 62770855))) (node (node (lf 10615529999) (lf 13420736819216) (lf 10615529999) (lf 10615529999)) (node (lf 25681546895) (lf 14045636759580) (lf 25681546895) (lf 25681546895)) (node (lf 5984586550283113484) (lf 9017388024473608) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29151825) (lf 8601373730987116) (lf 29151825) (lf 29151825))) (node (node (lf 40708755) (lf 13763241588752) (lf 40708755) (lf 40708755)) (node (lf 32930876053) (lf 17478134029352) (lf 32930876053) (lf 32930876053)) (node (lf 108179) (lf 11289068849166) (lf 108179) (lf 108179)) (lf 6849983639570143292)) (node (node (lf 3899402765) (lf 20411594776) (lf 3899402765) (lf 3899402765)) (node (lf 97855) (lf 8879266975478830) (lf 97855) (lf 97855)) (node (lf 32815645) (lf 9019315927932964) (lf 32815645) (lf 32815645)) (lf 213273))) (node (node (node (lf 4758337233298133510) (lf 212309) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 23801976485) (lf 14039999593500) (lf 23801976485) (lf 23801976485)) (node (lf 52792967) (lf 8951425916250184) (lf 52792967) (lf 52792967)) (node (lf 28628555) (lf 8316592432643122) (lf 28628555) (lf 28628555))) (node (node (lf 23529856651) (lf 12391424747550) (lf 23529856651) (lf 23529856651)) (node (lf 12869137) (lf 13215362732062) (lf 12869137) (lf 12869137)) (node (lf 8318657665534092) (lf 6697143594672136) (lf 8318657665534092) (lf 8318657665534092)) (lf 30729779)) (node (node (lf 28628560531) (lf 13213483683856) (lf 28628560531) (lf 28628560531)) (node (lf 25683650215) (lf 66123816) (lf 25683650215) (lf 25683650215)) (node (lf 61011) (lf 9023436143777806) (lf 61011) (lf 61011)) (lf 6885977045520137278)) (node (node (lf 13078081645710) (lf 21246262296) (lf 13078081645710) (lf 13078081645710)) (node (lf 17062196767) (lf 8881053681887278) (lf 17062196767) (lf 17062196767)) (node (lf 67219664) (lf 8601226628356132) (lf 67219664) (lf 67219664)) (lf 208165))))) (node (node (node (node (node (lf 5639) (lf 197931) (lf 5639) (lf 5639)) (node (lf 17055257) (lf 14588952203288) (lf 17055257) (lf 17055257)) (node (lf 25954186935) (lf 6556824327711796) (lf 25954186935) (lf 25954186935)) (node (lf 118501) (lf 6697147621204006) (lf 118501) (lf 118501))) (node (node (lf 27015844485) (lf 210263) (lf 27015844485) (lf 27015844485)) (node (lf 23801973389) (lf 23365963804) (lf 23801973389) (lf 23801973389)) (node (lf 9816541705) (lf 8880645391555660) (lf 9816541705) (lf 9816541705)) (node (lf 65919723) (lf 16380765699132) (lf 65919723) (lf 65919723))) (node (node (lf 6132957785691270) (lf 88227) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25950510765) (lf 14179339115550) (lf 25950510765) (lf 25950510765)) (node (lf 6020685853485732934) (lf 16236078462984) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 65922739)) (node (node (lf 12389946041476) (lf 12392629037072) (lf 12389946041476) (lf 12389946041476)) (node (lf 50687669) (lf 14180416527412) (lf 50687669) (lf 50687669)) (node (lf 111315) (lf 8596276678510612) (lf 111315) (lf 111315)) (lf 34560929471))) (node (node (node (lf 5509637) (lf 219447) (lf 5509637) (lf 5509637)) (node (lf 10280713976038404) (lf 7190001832978456) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25683648159) (lf 33870116916) (lf 25683648159) (lf 25683648159)) (node (lf 27576901) (lf 9023576803957798) (lf 27576901) (lf 27576901))) (node (node (lf 44899979) (lf 203117) (lf 44899979) (lf 44899979)) (node (lf 8468585999) (lf 12392873352220) (lf 8468585999) (lf 8468585999)) (node (lf 28104297097) (lf 25523158076) (lf 28104297097) (lf 28104297097)) (node (lf 31869737645) (lf 16798721298492) (lf 31869737645) (lf 31869737645))) (node (node (lf 10884489743) (lf 54085198) (lf 10884489743) (lf 10884489743)) (node (lf 32664022707) (lf 6556821374921758) (lf 32664022707) (lf 32664022707)) (node (lf 107089) (lf 5780426305054732) (lf 107089) (lf 107089)) (lf 33353271)) (node (node (lf 41758355) (lf 6415944567515152) (lf 41758355) (lf 41758355)) (node (lf 5660817894048293914) (lf 53565516) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994457) (lf 16375128553492) (lf 56994457) (lf 56994457)) (lf 67501761))) (node (node (node (lf 43330181) (lf 219457) (lf 43330181) (lf 43330181)) (node (lf 15828877395078) (lf 25004373016) (lf 15828877395078) (lf 15828877395078)) (node (lf 34544647857) (lf 25818595386) (lf 34544647857) (lf 34544647857)) (node (lf 60132005) (lf 13080339183664) (lf 60132005) (lf 60132005))) (node (node (lf 27552717445) (lf 217469) (lf 27552717445) (lf 27552717445)) (node (lf 23802498703) (lf 13218583964700) (lf 23802498703) (lf 23802498703)) (node (lf 54368971) (lf 5216926054750216) (lf 54368971) (lf 54368971)) (node (lf 34288291503) (lf 8319481066606660) (lf 34288291503) (lf 34288291503))) (node (node (lf 28089588361) (lf 6765864145661968) (lf 28089588361) (lf 28089588361)) (node (lf 15717386773) (lf 27421874206) (lf 15717386773) (lf 15717386773)) (node (lf 54893257) (lf 15961736378380) (lf 54893257) (lf 54893257)) (lf 66975475)) (node (node (lf 8141339) (lf 7472850127589392) (lf 8141339) (lf 8141339)) (node (lf 8740173341) (lf 8949223403317294) (lf 8740173341) (lf 8740173341)) (node (lf 108187) (lf 6203878945082404) (lf 108187) (lf 108187)) (lf 199949))) (node (node (node (lf 6977933276680327) (lf 212301) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10492233332311050) (lf 28494047256) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 28642216581) (lf 27430787136) (lf 28642216581) (lf 28642216581)) (node (lf 27576905) (lf 8317829114798128) (lf 27576905) (lf 27576905))) (node (node (lf 4866634042318787590) (lf 51191824) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 8386960926004390) (lf 53516316) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 27567950477) (lf 8174062599686152) (lf 27567950477) (lf 27567950477)) (lf 33872489)) (node (node (lf 7121152531) (lf 10877015178256) (lf 7121152531) (lf 7121152531)) (node (lf 10915272581735462) (lf 48788520) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 6128983214411523092) (lf 6697144399978510) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34560404205)) (node (node (lf 24394253) (lf 13764315330584) (lf 24394253) (lf 24394253)) (node (lf 8740695599) (lf 8880229048160302) (lf 8740695599) (lf 8740695599)) (node (lf 66435797) (lf 15964957603876) (lf 66435797) (lf 66435797)) (lf 217373)))) (node (node (node (node (lf 75397) (lf 210223) (lf 75397) (lf 75397)) (node (lf 17054225) (lf 12804947997720) (lf 17054225) (lf 17054225)) (node (lf 25954184879) (lf 8949636525487156) (lf 25954184879) (lf 25954184879)) (node (lf 117411) (lf 8597103728156710) (lf 117411) (lf 117411))) (node (node (lf 7047339141565572) (lf 218455) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16241464267940) (lf 27400359964) (lf 16241464267940) (lf 16241464267940)) (node (lf 14112033289) (lf 28508203086) (lf 14112033289) (lf 14112033289)) (node (lf 62772939) (lf 15969252575292) (lf 62772939) (lf 62772939))) (node (node (lf 7259959083474566) (lf 14592999467062) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25816292524) (lf 6345165384997918) (lf 25816292524) (lf 25816292524)) (node (lf 28105873039) (lf 8175849306094600) (lf 28105873039) (lf 28105873039)) (lf 16807930421)) (node (node (lf 14592727393412) (lf 14179335445520) (lf 14592727393412) (lf 14592727393412)) (node (lf 50425012) (lf 14043246008374) (lf 50425012) (lf 50425012)) (node (lf 108231) (lf 9018901463585812) (lf 108231) (lf 108231)) (lf 17626477227198))) (node (node (node (lf 9705989) (lf 215355) (lf 9705989) (lf 9705989)) (node (lf 30781295237) (lf 8878851705825304) (lf 30781295237) (lf 30781295237)) (node (lf 8950050334534830) (lf 7471893155181622) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 30722629) (lf 9019316733239338) (lf 30722629) (lf 30722629))) (node (node (lf 7118946179815563) (lf 215409) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8468059663) (lf 13767268129820) (lf 8468059663) (lf 8468059663)) (node (lf 29180138121) (lf 31730751548) (lf 29180138121) (lf 29180138121)) (node (lf 16317982808236) (lf 17623895038012) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 21242381) (lf 17483234322499) (lf 21242381) (lf 21242381)) (node (lf 8527424074368146) (lf 6768202486936606) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 10892382737) (lf 8595176093132812) (lf 10892382737) (lf 10892382737)) (lf 66973367)) (node (node (lf 6414433838244998) (lf 6767925729979408) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684698795) (lf 17345002141774) (lf 25684698795) (lf 25684698795)) (node (lf 47691) (lf 8598063384919060) (lf 47691) (lf 47691)) (lf 199939))) (node (node (node (lf 3936775) (lf 200005) (lf 3936775) (lf 3936775)) (node (lf 5513169417) (lf 7472301445513240) (lf 5513169417) (lf 5513169417)) (node (lf 38467) (lf 26892341306) (lf 38467) (lf 38467)) (node (lf 27577895) (lf 16241447172144) (lf 27577895) (lf 27577895))) (node (node (lf 14038137640068) (lf 211867) (lf 14038137640068) (lf 14038137640068)) (node (lf 32124526223) (lf 13219120837660) (lf 32124526223) (lf 32124526223)) (node (lf 105037) (lf 8172413332232200) (lf 105037) (lf 105037)) (node (lf 16455422287022) (lf 8319482677219408) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 14313150027912) (lf 8947295231422480) (lf 14313150027912) (lf 14313150027912)) (node (lf 47539861) (lf 8951420279105566) (lf 47539861) (lf 47539861)) (node (lf 14390073069712) (lf 8317824282959884) (lf 14390073069712) (lf 14390073069712)) (lf 8954181570909370)) (node (node (lf 41760403) (lf 27686640656) (lf 41760403) (lf 41760403)) (node (lf 16793237021) (lf 8878992097569838) (lf 16793237021) (lf 16793237021)) (node (lf 17209452237978) (lf 8174203796737060) (lf 17209452237978) (lf 17209452237978)) (lf 200975))) (node (node (node (lf 9804456457) (lf 210255) (lf 9804456457) (lf 9804456457)) (node (lf 25144153739) (lf 34131213336) (lf 25144153739) (lf 25144153739)) (node (lf 8036632260609156) (lf 34141699136) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197540) (lf 9023440707180592) (lf 61197540) (lf 61197540))) (node (node (lf 27821153931) (lf 51195928) (lf 27821153931) (lf 27821153931)) (node (lf 8386960790473870) (lf 55617564) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31864494733) (lf 11425702497288) (lf 31864494733) (lf 31864494733)) (lf 33870385)) (node (node (lf 11422413333) (lf 6414432739015696) (lf 11422413333) (lf 11422413333)) (node (lf 48064167) (lf 50364456) (lf 48064167) (lf 48064167)) (node (lf 8600134121530516) (lf 16236883769358) (lf 8600134121530516) (lf 8600134121530516)) (lf 17419646130396)) (node (node (lf 16530959) (lf 17337741752344) (lf 16530959) (lf 16530959)) (node (lf 17062723119) (lf 8880503926069294) (lf 17062723119) (lf 17062723119)) (node (lf 48671) (lf 17614231336996) (lf 48671) (lf 48671)) (lf 217375)))) (node (node (node (node (lf 75399) (lf 201009) (lf 75399) (lf 75399)) (node (lf 20003) (lf 6415533324393496) (lf 20003) (lf 20003)) (node (lf 34276212399) (lf 8880229853466676) (lf 34276212399) (lf 34276212399)) (node (lf 118435) (lf 16789862905894) (lf 118435) (lf 118435))) (node (node (lf 13764334260868) (lf 218459) (lf 13764334260868) (lf 13764334260868)) (node (lf 16241464264844) (lf 24472742940) (lf 16241464264844) (lf 16241464264844)) (node (lf 5912387943877872648) (lf 8954175500646478) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8812479994762410) (lf 17618526308412) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4464141) (lf 50364451) (lf 4464141) (lf 4464141)) (node (lf 7932765715) (lf 23395327006) (lf 7932765715) (lf 7932765715)) (node (lf 27836386959) (lf 8389841758244872) (lf 27836386959) (lf 27836386959)) (lf 32943483573)) (node (node (lf 14430743) (lf 6345163505949712) (lf 14430743) (lf 14430743)) (node (lf 50423960) (lf 14043782879290) (lf 50423960) (lf 50423960)) (node (lf 126615) (lf 9019313780449300) (lf 126615) (lf 126615)) (lf 131713))) (node (node (node (lf 18106885) (lf 198973) (lf 18106885) (lf 18106885)) (node (lf 7392742919) (lf 7471614250740760) (lf 7392742919) (lf 7392742919)) (node (lf 98881) (lf 8950049110786102) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 16378081343530) (lf 64344805) (lf 64344805))) (node (node (lf 9431338016052228) (lf 203659) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 14910508559) (lf 45636636) (lf 14910508559) (lf 14910508559)) (node (lf 7614145052117128) (lf 32804497468) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152847) (lf 8317830993846334) (lf 29152847) (lf 29152847))) (node (node (lf 21258769) (lf 66684542) (lf 21258769) (lf 21258769)) (node (lf 8201201173) (lf 25005945886) (lf 8201201173) (lf 8201201173)) (node (lf 21273105) (lf 11426239368204) (lf 21273105) (lf 21273105)) (lf 33356411)) (node (node (lf 20574972553) (lf 6768200607888400) (lf 20574972553) (lf 20574972553)) (node (lf 33737762475) (lf 66148476) (lf 33737762475) (lf 33737762475)) (node (lf 38427) (lf 8388194101403668) (lf 38427) (lf 38427)) (lf 209815))) (node (node (node (lf 39654023) (lf 211273) (lf 39654023) (lf 39654023)) (node (lf 14103629321) (lf 7472851201331224) (lf 14103629321) (lf 14103629321)) (node (lf 100933) (lf 28502960186) (lf 100933) (lf 100933)) (node (lf 61198023) (lf 6909217270168624) (lf 61198023) (lf 61198023))) (node (node (lf 73231) (lf 219519) (lf 73231) (lf 73231)) (node (lf 25681548943) (lf 14182002491420) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113540) (lf 5850794512885768) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33873517) (lf 9023448223373416) (lf 33873517) (lf 33873517))) (node (node (lf 13380115) (lf 11976528377872) (lf 13380115) (lf 13380115)) (node (lf 47532693) (lf 12530312829992) (lf 47532693) (lf 47532693)) (node (lf 109267) (lf 9023985631160332) (lf 109267) (lf 109267)) (lf 17346910781)) (node (node (lf 49100427) (lf 34129116176) (lf 49100427) (lf 49100427)) (node (lf 16793233949) (lf 7260785847333934) (lf 16793233949) (lf 16793233949)) (node (lf 24422941) (lf 6697147352768548) (lf 24422941) (lf 24422941)) (lf 198933))) (node (node (node (lf 4758336132710927364) (lf 218447) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8245123388097674) (lf 11978407427100) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 27038279) (lf 27701320776) (lf 27038279) (lf 27038279)) (node (lf 61196488) (lf 16379155085362) (lf 61196488) (lf 61196488))) (node (node (lf 23529857679) (lf 83484) (lf 23529857679) (lf 23529857679)) (node (lf 12869161) (lf 11978407432222) (lf 12869161) (lf 12869161)) (node (lf 7754883078391948) (lf 8596412506852360) (lf 7754883078391948) (lf 7754883078391948)) (lf 12956659814015024)) (node (node (lf 4974931403244577796) (lf 8877338803584016) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 64847543) (lf 14596199980072) (lf 64847543) (lf 64847543)) (node (lf 61017) (lf 7331425174977550) (lf 61017) (lf 61017)) (lf 6886012574028577854)) (node (node (lf 25543128214) (lf 6344065068055576) (lf 25543128214) (lf 25543128214)) (node (lf 17062196791) (lf 8880641365023790) (lf 17062196791) (lf 17062196791)) (node (lf 57782480) (lf 8177090014781476) (lf 57782480) (lf 57782480)) (lf 199973)))) (node (node (node (node (lf 83603) (lf 220469) (lf 83603) (lf 83603)) (node (lf 85667) (lf 8878439388961816) (lf 85667) (lf 85667)) (node (lf 34275686071) (lf 27696077876) (lf 34275686071) (lf 34275686071)) (node (lf 124611) (lf 9020278269049894) (lf 124611) (lf 124611))) (node (node (lf 19682827) (lf 202083) (lf 19682827) (lf 19682827)) (node (lf 14911036971) (lf 28499290140) (lf 14911036971) (lf 14911036971)) (node (lf 31327621831) (lf 34157427836) (lf 31327621831) (lf 31327621831)) (node (lf 12815647313021004) (lf 16795500060732) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 6581132809) (lf 17480559688768) (lf 6581132809) (lf 6581132809)) (node (lf 24609384083) (lf 7190002638284830) (lf 24609384083) (lf 24609384083)) (node (lf 14321487285390) (lf 9023985094289416) (lf 14321487285390) (lf 14321487285390)) (lf 16868812368052)) (node (node (lf 40185491) (lf 7259957187075088) (lf 40185491) (lf 40185491)) (node (lf 8202774059) (lf 17479756741690) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 13076581087252) (lf 23374361) (lf 23374361)) (lf 33880641))) (node (node (node (lf 51712645) (lf 211265) (lf 51712645) (lf 51712645)) (node (lf 5299825684776764422) (lf 6768201681630232) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33849905) (lf 27696602166) (lf 33849905) (lf 33849905)) (node (lf 62245573) (lf 9020278805920810) (lf 62245573) (lf 62245573))) (node (node (lf 9434638162336260) (lf 211325) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 23802500775) (lf 14042952394780) (lf 23802500775) (lf 23802500775)) (node (lf 8177645701662856) (lf 17623895038035) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29138479) (lf 9023442586228798) (lf 29138479) (lf 29138479))) (node (node (lf 23794622089) (lf 11840188854288) (lf 23794622089) (lf 23794622089)) (node (lf 15717393941) (lf 8879677144858654) (lf 15717393941) (lf 15717393941)) (node (lf 28105874065) (lf 8174887770284044) (lf 28105874065) (lf 28105874065)) (lf 33355323)) (node (node (lf 56963733) (lf 7050087903559696) (lf 56963733) (lf 56963733)) (node (lf 17205419660442) (lf 6556686083450926) (lf 17205419660442) (lf 17205419660442)) (node (lf 113355) (lf 8601224480872468) (lf 113355) (lf 113355)) (lf 201993))) (node (node (node (lf 43851399) (lf 218441) (lf 43851399) (lf 43851399)) (node (lf 14105727497) (lf 8880500973279256) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336398889988) (lf 34140126266) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64868007) (lf 9020279611227184) (lf 64868007) (lf 64868007))) (node (node (lf 10611334667) (lf 26210220048) (lf 10611334667) (lf 10611334667)) (node (lf 32128196263) (lf 52465692) (lf 32128196263) (lf 32128196263)) (node (lf 5984586549879670796) (lf 5851894024521736) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 29151793) (lf 9023586199198828) (lf 29151793) (lf 29151793))) (node (node (lf 47000211) (lf 14038120544272) (lf 47000211) (lf 47000211)) (node (lf 16791892478100) (lf 12805997094952) (lf 16791892478100) (lf 16791892478100)) (node (lf 109141) (lf 9018488341415950) (lf 109141) (lf 109141)) (lf 6849983639570135100)) (node (node (lf 8194897421) (lf 23125309464) (lf 8194897421) (lf 8194897421)) (node (lf 8740697655) (lf 8949635720180782) (lf 8740697655) (lf 8740697655)) (node (lf 113365) (lf 12254094320676) (lf 113365) (lf 113365)) (lf 217369))) (node (node (node (lf 4758337233298133508) (lf 214357) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 23801976461) (lf 14589757504540) (lf 23801976461) (lf 23801976461)) (node (lf 60661447) (lf 33875359816) (lf 60661447) (lf 60661447)) (node (lf 28628523) (lf 13494536666172) (lf 28628523) (lf 28628523))) (node (node (lf 27824823947) (lf 51199006) (lf 27824823947) (lf 27824823947)) (node (lf 17064489) (lf 41439262) (lf 17064489) (lf 17064489)) (node (lf 8318658068973708) (lf 8174887233413128) (lf 8318658068973708) (lf 8318658068973708)) (lf 64875251)) (node (node (lf 24333593221) (lf 14587878461456) (lf 24333593221) (lf 24333593221)) (node (lf 25683650199) (lf 66649128) (lf 25683650199) (lf 25683650199)) (node (lf 60999) (lf 9023985899595790) (lf 60999) (lf 60999)) (lf 34560931575)) (node (node (lf 8141337) (lf 8877339877325848) (lf 8141337) (lf 8141337)) (node (lf 8470158879) (lf 8951422426589230) (lf 8470158879) (lf 8470158879)) (node (lf 52837) (lf 9023439096567844) (lf 52837) (lf 52837)) (lf 197927))))) (node (node (node (node (node (lf 4650039322884967428) (lf 199979) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 17055249) (lf 39866392) (lf 17055249) (lf 17055249)) (node (lf 25954186927) (lf 24474840116) (lf 25954186927) (lf 25954186927)) (node (lf 120549) (lf 7330466323521574) (lf 120549) (lf 120549))) (node (node (lf 27017941637) (lf 213335) (lf 27017941637) (lf 27017941637)) (node (lf 31856089765) (lf 24172843036) (lf 31856089765) (lf 31856089765)) (node (lf 14112034313) (lf 28507678796) (lf 14112034313) (lf 14112034313)) (node (lf 62248651) (lf 16793084132412) (lf 62248651) (lf 62248651))) (node (node (lf 7258857692533894) (lf 12805194150958) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 23802501777) (lf 45169694) (lf 23802501777) (lf 23802501777)) (node (lf 6020121941324106766) (lf 16785836374024) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 8813030826419378)) (node (node (lf 14588969297028) (lf 12530067991568) (lf 14588969297028) (lf 14588969297028)) (node (lf 48065177) (lf 47274036) (lf 48065177) (lf 48065177)) (node (lf 111303) (lf 9018489146722324) (lf 111303) (lf 111303)) (lf 34560925375))) (node (node (node (lf 9703941) (lf 220471) (lf 9703941) (lf 9703941)) (node (lf 10280715586651140) (lf 7260370577680408) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 34275684015) (lf 34138553396) (lf 34275684015) (lf 34275684015)) (node (lf 27576869) (lf 9023989120821286) (lf 27576869) (lf 27576869))) (node (node (lf 53288587) (lf 209261) (lf 53288587) (lf 53288587)) (node (lf 14911036943) (lf 12530312829980) (lf 14911036943) (lf 14911036943)) (node (lf 31329718981) (lf 27939086396) (lf 31329718981) (lf 31329718981)) (node (lf 34019318445) (lf 17623358165052) (lf 34019318445) (lf 34019318445))) (node (node (lf 4463113) (lf 54101582) (lf 4463113) (lf 4463113)) (node (lf 6556824359486610) (lf 6767927609027614) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 10892384841) (lf 5850795049756684) (lf 10892384841) (lf 10892384841)) (lf 66973427)) (node (node (lf 48049811) (lf 6556682056919056) (lf 48049811) (lf 48049811)) (node (lf 5660817894048289818) (lf 17344733706316) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 111305) (lf 16787446986772) (lf 111305) (lf 111305)) (lf 67500737))) (node (node (node (lf 51718789) (lf 220481) (lf 51718789) (lf 51718789)) (node (lf 15829951136902) (lf 8879264022688792) (lf 15829951136902) (lf 15829951136902)) (node (lf 67470001) (lf 8879680902955066) (lf 67470001) (lf 67470001)) (node (lf 8601235784829092) (lf 13492657616944) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27560059533) (lf 219517) (lf 27560059533) (lf 27560059533)) (node (lf 32124526247) (lf 47737884) (lf 32124526247) (lf 32124526247)) (node (lf 61709003) (lf 5850244757067784) (lf 61709003) (lf 61709003)) (node (lf 34288279215) (lf 8390124689217604) (lf 34288279215) (lf 34288279215))) (node (node (lf 28097979021) (lf 7469551592681488) (lf 28097979021) (lf 28097979021)) (node (lf 10844766129644564) (lf 8880501778585630) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 28105347729) (lf 16236615333900) (lf 28105347729) (lf 28105347729)) (lf 66975467)) (node (node (lf 15481371) (lf 26881331216) (lf 15481371) (lf 15481371)) (node (lf 16794286651) (lf 6556823522405422) (lf 16794286651) (lf 16794286651)) (node (lf 128715) (lf 11429460593700) (lf 128715) (lf 128715)) (lf 203021))) (node (node (node (lf 70153) (lf 215373) (lf 70153) (lf 70153)) (node (lf 5372024291182003210) (lf 8881050729097240) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8036632798268098) (lf 27699223616) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27562537) (lf 8388197859500080) (lf 27562537) (lf 27562537))) (node (node (lf 4866635141830415366) (lf 26212317208) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8385998717799566) (lf 17482160576540) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31864494789) (lf 8385168833792008) (lf 31864494789) (lf 31864494789)) (lf 28627537)) (node (node (lf 11416119827) (lf 11840994163728) (lf 11416119827) (lf 11416119827)) (node (lf 10915272581735446) (lf 17479744648232) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6128983214008076308) (lf 9019312975142926) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 17626208790764)) (node (node (lf 8194894349) (lf 14039194286104) (lf 8194894349) (lf 8194894349)) (node (lf 8740695583) (lf 8950597792862254) (lf 8740695583) (lf 8740695583)) (node (lf 66435789) (lf 16239836559396) (lf 66435789) (lf 66435789)) (lf 218397)))) (node (node (node (node (lf 83589) (lf 216367) (lf 83589) (lf 83589)) (node (lf 17052177) (lf 45166616) (lf 17052177) (lf 17052177)) (node (lf 25954184863) (lf 7190830224801844) (lf 25954184863) (lf 25954184863)) (node (lf 120551) (lf 9019316196368422) (lf 120551) (lf 120551))) (node (node (lf 13763258682500) (lf 210267) (lf 13763258682500) (lf 13763258682500)) (node (lf 8315629705185420) (lf 27669319708) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14114132489) (lf 8951426721556558) (lf 14114132489) (lf 14114132489)) (node (lf 62772907) (lf 16244131530812) (lf 62772907) (lf 62772907))) (node (node (lf 7259959083209862) (lf 48842298) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25816292496) (lf 6415534129699870) (lf 25816292496) (lf 25816292496)) (node (lf 32132931271) (lf 9020274242518024) (lf 32132931271) (lf 32132931271)) (lf 34021435061)) (node (node (lf 14592728181380) (lf 45162512) (lf 14592728181380) (lf 14592728181380)) (node (lf 25817606296) (lf 47798326) (lf 25817606296) (lf 25817606296)) (node (lf 108183) (lf 12114507882516) (lf 108183) (lf 108183)) (lf 17626477223102))) (node (node (node (lf 18094597) (lf 217403) (lf 18094597) (lf 18094597)) (node (lf 15691169481860) (lf 8949220450527256) (lf 15691169481860) (lf 15691169481860)) (node (lf 8950050334534814) (lf 25012237366) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 30722597) (lf 12254899627050) (lf 30722597) (lf 30722597))) (node (node (lf 72205) (lf 216433) (lf 72205) (lf 72205)) (node (lf 14914706987) (lf 14042147085340) (lf 14914706987) (lf 14914706987)) (node (lf 31327621769) (lf 31972697660) (lf 31327621769) (lf 31327621769)) (node (lf 17349179185324) (lf 17624163474492) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 10884489741) (lf 66143868) (lf 10884489741) (lf 10884489741)) (node (lf 8527424342803602) (lf 7049677465744414) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 21274129) (lf 9017388561344524) (lf 21274129) (lf 21274129)) (lf 64868023)) (node (node (lf 78361) (lf 24465402896) (lf 78361) (lf 78361)) (node (lf 25684694683) (lf 17482441096270) (lf 25684694683) (lf 25684694683)) (node (lf 63069) (lf 9020275853130772) (lf 63069) (lf 63069)) (lf 201987))) (node (node (node (lf 10228231) (lf 202053) (lf 10228231) (lf 10228231)) (node (lf 14103629349) (lf 25809682456) (lf 14103629349) (lf 14103629349)) (node (lf 101059) (lf 27429214266) (lf 101059) (lf 101059)) (node (lf 29150759) (lf 16378886649904) (lf 29150759) (lf 29150759))) (node (node (lf 14041896524426) (lf 213375) (lf 14041896524426) (lf 14041896524426)) (node (lf 25681548967) (lf 48788508) (lf 25681548967) (lf 25681548967)) (node (lf 10354461197) (lf 9016838268655624) (lf 10354461197) (lf 10354461197)) (node (lf 17486886575278) (lf 8390126299830352) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 14317311564940) (lf 10877012555792) (lf 14317311564940) (lf 14317311564940)) (node (lf 64318131) (lf 33864349726) (lf 64318131) (lf 64318131)) (node (lf 43603) (lf 8388193027661836) (lf 43603) (lf 43603)) (lf 129661)) (node (node (lf 41760395) (lf 8880637338491920) (lf 41760395) (lf 41760395)) (node (lf 8740170269) (lf 6768204634420270) (lf 8740170269) (lf 8740170269)) (node (lf 113245) (lf 8385310030842916) (lf 113245) (lf 113245)) (lf 203023))) (node (node (node (lf 9808650761) (lf 213327) (lf 9808650761) (lf 9808650761)) (node (lf 31590275755) (lf 8954168252889112) (lf 31590275755) (lf 31590275755)) (node (lf 8036632797480068) (lf 27432884296) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 31333140680) (lf 9023578146135088) (lf 31333140680) (lf 31333140680))) (node (node (lf 21378702983) (lf 51138588) (lf 21378702983) (lf 21378702983)) (node (lf 90673) (lf 17345794844700) (lf 90673) (lf 90673)) (node (lf 29715958413) (lf 6696456399899656) (lf 29715958413) (lf 29715958413)) (lf 27566641)) (node (node (lf 11416119813) (lf 6555170228419600) (lf 11416119813) (lf 11416119813)) (node (lf 48064151) (lf 14595394670632) (lf 48064151) (lf 48064151)) (node (lf 8599858840176788) (lf 16374323247118) (lf 8599858840176788) (lf 8599858840176788)) (lf 17626207213788)) (node (node (lf 5155429569463331854) (lf 17475181230104) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062723103) (lf 8950872670771246) (lf 17062723103) (lf 17062723103)) (node (lf 67484369) (lf 8175853064191012) (lf 67484369) (lf 67484369)) (lf 218399)))) (node (node (node (node (lf 99975) (lf 203057) (lf 99975) (lf 99975)) (node (lf 22051) (lf 6556270813797400) (lf 22051) (lf 22051)) (node (lf 34276212383) (lf 27427641396) (lf 34276212383) (lf 34276212383)) (node (lf 124651) (lf 8175853332626470) (lf 124651) (lf 124651))) (node (node (lf 3938827) (lf 207763) (lf 3938827) (lf 3938827)) (node (lf 89647) (lf 25009615900) (lf 89647) (lf 89647)) (node (lf 5912387943877871624) (lf 33878505556) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 121453) (lf 15970863194172) (lf 121453) (lf 121453))) (node (node (lf 6581132813) (lf 50415168) (lf 6581132813) (lf 6581132813)) (node (lf 7933290003) (lf 6415946446563358) (lf 7933290003) (lf 7933290003)) (node (lf 32132404879) (lf 9023160460562440) (lf 32132404879) (lf 32132404879)) (lf 17350255036628)) (node (node (lf 14429715) (lf 6415532250651664) (lf 14429715) (lf 14429715)) (node (lf 95803) (lf 14181221833786) (lf 95803) (lf 95803)) (node (lf 16934037458070) (lf 12251946837012) (lf 16934037458070) (lf 16934037458070)) (lf 33881725))) (node (node (node (lf 37032581) (lf 207165) (lf 37032581) (lf 37032581)) (node (lf 5299825684777029154) (lf 24467500056) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17071665) (lf 26891292726) (lf 17071665) (lf 17071665)) (node (lf 61196997) (lf 16790399776810) (lf 61196997) (lf 61196997))) (node (node (lf 4830534739116168196) (lf 215971) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 5444222897855681574) (lf 17340694551580) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 8177095005538440) (lf 32779583036) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29150799) (lf 8388199738548286) (lf 29150799) (lf 29150799))) (node (node (lf 19499129481) (lf 10464695169040) (lf 19499129481) (lf 19499129481)) (node (lf 15719492147) (lf 8879264827995166) (lf 15719492147) (lf 15719492147)) (node (lf 21271057) (lf 8174200575511564) (lf 21271057) (lf 21271057)) (lf 32831035)) (node (node (lf 40185493) (lf 25002275856) (lf 40185493) (lf 40185493)) (node (lf 13081846043802) (lf 66672766) (lf 13081846043802) (lf 13081846043802)) (node (lf 63003) (lf 8319474624155668) (lf 63003) (lf 63003)) (lf 220075))) (node (node (node (lf 43848327) (lf 213321) (lf 43848327) (lf 43848327)) (node (lf 6587435529) (lf 26883428376) (lf 6587435529) (lf 6587435529)) (node (lf 11428729413) (lf 8881055292500026) (lf 11428729413) (lf 11428729413)) (node (lf 61197991) (lf 7331429738380336) (lf 61197991) (lf 61197991))) (node (node (lf 6316368399) (lf 221567) (lf 6316368399) (lf 6316368399)) (node (lf 32128196267) (lf 50364444) (lf 32128196267) (lf 32128196267)) (node (lf 5984022775292528652) (lf 10188751906824) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 29153873) (lf 8601373194116200) (lf 29153873) (lf 29153873))) (node (node (lf 4938833749578622995) (lf 12526286288912) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 64318117) (lf 13217510218792) (lf 64318117) (lf 64318117)) (node (lf 108227) (lf 10189557213198) (lf 108227) (lf 108227)) (lf 16807942717)) (node (node (lf 12803069781130) (lf 8954167179147280) (lf 12803069781130) (lf 12803069781130)) (node (lf 11122667829094428) (lf 7471892081439790) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 32815693) (lf 7330466055086116) (lf 32815693) (lf 32815693)) (lf 202005))) (node (node (node (lf 4758337232222555140) (lf 221519) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8245948021818506) (lf 12528165338140) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54366919) (lf 8880644854684744) (lf 54366919) (lf 54366919)) (node (lf 120427) (lf 16791473518642) (lf 120427) (lf 120427))) (node (node (lf 27824824975) (lf 34332) (lf 27824824975) (lf 27824824975)) (node (lf 8737021457) (lf 12390725865502) (lf 8737021457) (lf 8737021457)) (node (lf 8317833031813260) (lf 9018899852973064) (lf 8317833031813260) (lf 8317833031813260)) (lf 12956659812966448)) (node (node (lf 4974933053048890372) (lf 8947707548285968) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 48058007) (lf 54041640) (lf 48058007) (lf 48058007)) (node (lf 45591) (lf 8388193296097294) (lf 45591) (lf 45591)) (lf 6886012574026480702)) (node (node (lf 25543128206) (lf 6766277536267288) (lf 25543128206) (lf 25543128206)) (node (lf 8471207455) (lf 8951010109725742) (lf 8471207455) (lf 8471207455)) (node (lf 67221720) (lf 8319476771639332) (lf 67221720) (lf 67221720)) (lf 202021)))) (node (node (node (node (lf 99987) (lf 210231) (lf 99987) (lf 99987)) (node (lf 87715) (lf 8948808133663768) (lf 87715) (lf 87715)) (node (lf 25684696735) (lf 8880642170330164) (lf 25684696735) (lf 25684696735)) (node (lf 124579) (lf 8177090283216934) (lf 124579) (lf 124579))) (node (node (lf 37558923) (lf 207203) (lf 37558923) (lf 37558923)) (node (lf 8468586023) (lf 88092) (lf 8468586023) (lf 8468586023)) (node (lf 28104298121) (lf 23644108848) (lf 28104298121) (lf 28104298121)) (node (lf 34019333805) (lf 17620136927292) (lf 34019333805) (lf 34019333805))) (node (node (lf 10876100105) (lf 52512328) (lf 10876100105) (lf 10876100105)) (node (lf 25146254995) (lf 7260371382986782) (lf 25146254995) (lf 25146254995)) (node (lf 16383207117966) (lf 6202226456402956) (lf 16383207117966) (lf 16383207117966)) (lf 8883330578753716)) (node (node (lf 41759383) (lf 23391656976) (lf 41759383) (lf 41759383)) (node (lf 8202774043) (lf 50419776) (lf 8202774043) (lf 8202774043)) (node (lf 23368217) (lf 14313536387092) (lf 23368217) (lf 23368217)) (lf 26405626247232))) (node (node (node (lf 39131781) (lf 213313) (lf 39131781) (lf 39131781)) (node (lf 31052357287) (lf 7049676660438040) (lf 31052357287) (lf 31052357287)) (node (lf 11267803901884464) (lf 28501911606) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 62245541) (lf 9020691122784298) (lf 62245541) (lf 62245541))) (node (node (lf 23257750155) (lf 212349) (lf 23257750155) (lf 23257750155)) (node (lf 25682075307) (lf 14592710305820) (lf 25682075307) (lf 25682075307)) (node (lf 104011) (lf 17624163474515) (lf 104011) (lf 104011)) (node (lf 17074802255) (lf 9023580025183294) (lf 17074802255) (lf 17074802255))) (node (node (lf 28089589385) (lf 6132545443344400) (lf 28089589385) (lf 28089589385)) (node (lf 8201194005) (lf 8950045889560606) (lf 8201194005) (lf 8201194005)) (node (lf 54894281) (lf 8385994004389900) (lf 54894281) (lf 54894281)) (lf 66976507)) (node (node (lf 56963721) (lf 25807585296) (lf 56963721) (lf 56963721)) (node (lf 17205014647962) (lf 6767792317556782) (lf 17205014647962) (lf 17205014647962)) (node (lf 128733) (lf 9023436949084180) (lf 128733) (lf 128733)) (lf 206089))) (node (node (node (lf 52240007) (lf 203083) (lf 52240007) (lf 52240007)) (node (lf 87595) (lf 7473263518194712) (lf 87595) (lf 87595)) (node (lf 5840189336935760900) (lf 7191381591232576) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60657319) (lf 8176266991667248) (lf 60657319) (lf 60657319))) (node (node (lf 10611334663) (lf 26210226192) (lf 10611334663) (lf 10611334663)) (node (lf 32123997839) (lf 17344184225820) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283110412) (lf 6203737748031496) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 33873489) (lf 9023998516062316) (lf 33873489) (lf 33873489))) (node (node (lf 47001235) (lf 37763088) (lf 47001235) (lf 47001235)) (node (lf 93751) (lf 47212584) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 9018625780370446) (lf 15725791765) (lf 15725791765)) (lf 6849983639568037948)) (node (node (lf 7612941) (lf 11977602119704) (lf 7612941) (lf 7612941)) (node (lf 8740697647) (lf 7261198164197422) (lf 8740697647) (lf 8740697647)) (node (lf 113357) (lf 8597240898675748) (lf 113357) (lf 113357)) (lf 218393))) (node (node (node (lf 20573393543) (lf 217429) (lf 20573393543) (lf 20573393543)) (node (lf 31856089771) (lf 41434140) (lf 31856089771) (lf 31856089771)) (node (lf 54365831) (lf 34143796296) (lf 54365831) (lf 54365831)) (node (lf 29152811) (lf 14319173532732) (lf 29152811) (lf 29152811))) (node (node (lf 23529856647) (lf 83496) (lf 23529856647) (lf 23529856647)) (node (lf 12866065) (lf 17475986542622) (lf 12866065) (lf 12866065)) (node (lf 106063) (lf 13074970474504) (lf 106063) (lf 106063)) (lf 65923827)) (node (node (lf 28628560517) (lf 37769232) (lf 28628560517) (lf 28628560517)) (node (lf 25683644055) (lf 45701166) (lf 25683644055) (lf 25683644055)) (node (lf 36375) (lf 6274108103346196) (lf 36375) (lf 36375)) (lf 34560931567)) (node (node (lf 8141329) (lf 11977602125848) (lf 8141329) (lf 8141329)) (node (lf 17062194735) (lf 33868544046) (lf 17062194735) (lf 17062194735)) (node (lf 54887) (lf 9023576535522340) (lf 54887) (lf 54887)) (lf 200999))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e58ed9819d16e42c4fd34248fd1818c33e04483817c2ce7a2f587ea3928ee9415df0a415605f39e87ea1dc605b3d0a0492b6cb4a2b660572149ec5814d0da42a604f2a78ac5812cbc280a5f377cd84025cf60474548ded810c8e624a515b45b915980fc8ae2484f67003912e3d94adb3898ad980ec3820d18719068cb5604482a60a8813e068808601f896a80dcb260e04fbb42d8fb980cc1f27795f377cd960d80bd132440602b2d48bed679c0be08459cf68a99ce12799e5436d19a4365f375cf9f36808602701c81157d2ce867d26023105941d7cdd73e0e88bc22d4833e7bd8bea0f9883e7cda01f106931d7cddf121c6833e0e88e8609f81d20e086b21a68eda1df843e7cd601b1ffa005805df3245460132bb8aea1b4515f458915d803c8467bd600b67d9c0a1269ba92b6caaa2f28ad9408d092408600711986d1800d1a6407d1624075fff2aa8ad97fedf2241f5ff70e883f57b9c80a3d29ee57fccfce44c918d7fbc7963ae5feb3969fe73d19fa97f8cb7e2e087757f7ca260855fdb2e09f4103fc10603f80417f5cbf20a088917f4c3921b39fcf1d29fcb4109fc746090557f0ce6a7ca503f466903d7efcd867ed5fbb239910b466910a2c15fb73938e563105fb32d38be5423d0924235faf46990e745890e57eace7e3c65fa73c69fa32ca83e97e7cf4e7e2477318987717e6dd327e5cdc67265f932119dd17e3cf427e2cbc22fb4adb0c08ad9337ccae3375f872079f8602983f17e1c81e7d19ef20e680417e0c8127745ecb2aa9ec97dfcbbe2a48be97dec6ce411d16e411517f460917e3af5f772f09f733a18ed17c0df024655f6f20b9f6b3c68b960fa5f672ac8e8a3835f633198cdd7d7c5627275f5b2aa8ad92b4caaa2b4412b0ae864d049c12600481297d5cd863628c417d4c6be1f9866219487967d3c6267385f4b18d87757d1c81e7d0c3560fa5f3f0e781d20f9504f424904d7cec33a0d080417cdcd1213a5f3346691957cbcbd639287d23ba5f2b2f58e4a2008ee97c9c8ee25d5f23460917d7c5d1867c58ac97c7d0fa3ae916e4615f1b24b90f743d90af46090ad7c5d16e43e5f1320d83567745eff2f58e6a3cc9efe3ba9f0f45f9f0b460919d7c1d0f64608fb53f7d1323f74fc74608fc57c0d19a41e5eff3cc9efb39a8eb97bdc33e7745ef30e783e9112c06a1125eef03b8ffb3fe91723dc4cbf32f8cba2cb5eeb3478d957b9ce927b1ce5a3c65e6b10e8cbe79a5e8310e871a1bc8b2e32f9ec53efd1323ef41530548b99069c4427a0419f06780160695ee33208e317b7cd061495edb33f856204d84c97b5c58a32b9e394f1c3fe4f15ed354884124bf5ecf04d85521325ecb2ee8ad97b1c0c61225ec300483097acc14a7ac5ebf21a87197aed00a3f95eb7110869e3808655428d12e4285eb316084e97abd00e3f95eab0d787217a9c07e0c25ea30d7871d33eccfa34e5e9f2209e9b164861d7a5c8821875e9323d80417a3cc223048cd97a2c8962af88b9197c4423078c2e124802a1975e871f087ba58b5e8300980321248c221975e7f0ae831979ec12e08b816979dcb462cb5e733198cd979bcc6a3365e6b031848d799c3aa0e980413e2d1763e25e634048d0e7885e5f30b8d953d5cf560035e5b0e9877578fcca278f5e573fe917240986053d6cf5a0035e5321a871d793cd222e651372258c5a2af88bd3b7cc06451917244d4ecf3b38b7e3b75e4b32b8cd9791c0be2cb48df22788dd790c0c62cb5e3f3c38d9578ec0ba122514f12084860098c1e13c4f6b3da914d403d1723fe500310d809232284613d8cca23364d0f3d8900128cc8a202f8a3232c8901342cd523428d0e2e649fb45d900d117c43615e9e3a1178c0a30389f978ec012005848a30784e978dc89e0248c8a2355e33227809232288d9402d17240249fb122802613a49ef27e8b7a27b4f9344b8f9178bcf8e427d16a4275e2b3808659065c082065514b4528fef45a8fed789cc56018844d44ecf6244e8c05358cbba2d08be9357cd5e3038d61788c42e028855211c5db73288cd5086cb9227a421708580260865daf76d9dad786d3524e88e1a4e95db776d9da636a9db176bddb676b5b077869b061a19bc9787c6821a299ad786c6821a29b4176fd6a6333974176dddb63728da67705db776d8db276f5e170528d1213c4ceb33a968142dd16242d5e132d38a962fa4ceb33395f9339ccea3028ce5783caaa2d08b2d672c4a612599c9782ca762628a39253c5a6781493325389322cb5e073478d99780cd1a364497b0e7804125bc97a2c3896d346cd1a3458b9977fd18243d50eb26089ad3dbcf6e43a5dfb2d38a7e7799dee2de8f0e2f94a7323b898a29c8a3977dce8677cc4d21de5def29f9deb23b8a41779c8ee29f8a39778ce923c74da32a28bbe2f94d9f3688c1e36747730e387921d2476f1dc8b961db5ddf0d2839a0fd5ddb31a8cd5775cd3e3518c41774c3a20fa4daf36d8dae7505dcf0ae8655772c4261125dc701f8199) (ReplayFast.packedGroup 6 0x87dcba22b2493b255893a2cb4cab32a8ca62cb61f32989f19875cc6a87561eb515a1ea59061ef22ba04d822e08a7be61eb1019351879c32659451af2039df1413d04e46b503780b9035878df0a1fa832a1899f7b3929f7a4685fcb18987ea392a05e7f286cd877c4124d461c787189650c7cfce41843130c7801a0c45aa76a99605876c14a0104f5f44e8f5d875cc663b361d339a9101873e10e28561cb05184e9871c07a23761c32298b9986fce1a7fb61bb1fca1097d2c3a27d25fef39b9fed138c4e21de61b732b801212361b3113a1af4298ff507ec39e07e83e586acd7239a9f3284d8eee06a87b60fc61a72408b2d868c2e26d4619f35e8de9866c1b283a619743591a9864ce6e444618f38da18b38682e21ea9b4d861c3327f0a18339290c24685ddb31a9dda85fcc2238c5aa70588d366a950671d29066464617b37f8e3185dce923c9617323b8a3585bcb6626d616b16c9e05859c98244461632c48b2a0e0615f02188d1856cb9227c6157021a15332088d9853c8e64f1614b079804107dc1f607f80413b7cede34e6147285823a37b6143392a0d184fcc8a237613b3308df184ddf324368e6a35c8ee62be8a15824cf42824613321483e984bd0e64698ef17c6c8ae2e89f1a813612b3829dcd849cbd60ca8e4a42f91aa3b961232829fae3b9492b8198929847cba60b68e1a2b2611b39688523c9411b0298119845c02a0c261133a48f19843d0e63f6610b35d8eed841ce6a3b9610301e806e27b60ff279808623660fb7cc90a983dcb663b950b72c190b624a51632d0916183cc0320c2463b3088e2d0d3c34e18e4d1b3db918d28bcd1a28b899583bc8ee28e60eb2398a0d839c07a23460e37eb8a09837c8ae81389aa43490fd836ca167eb8eed43dcba222b90f681351672828de642bcf6e459492324890ae26a60d70d28041834ce6a3ba60cf2e48a45832c3e60e88859831cd3637a463b18e82c1830cc8223560bf2628a35390cd7a2854e373908c1238d60bb3139dc9806c34a0b04c073d98c05672cf426725f8731b88d57d4cda62825ecf2ed8e6e1e68eb93eacf563ea5e2734784ed672ce5a7ea4f1739f8f154f1c98228251b32d98ebd466c08e235518335d87fe3bc517735c8a0945cc00e3e3516f01c807a2b5516b02c8b2d458cbba2f9514f2948d36450c9aa28290da431513f1cb9f5144cc3567e1512f392a01944ac4064f1444b3188449449c43e453512310a9ecd447c4a267250931099e2511cc42a11c447b10a847911bc42a11b44cb10b84c9130c42e13044c710b84c5133c42e13348b722588b522ec89622e48bf22588bd113c4261134a0f2f48a0d2b2ca9e2b24ac32a78ac12b3ca9e2b34eeb2f58ee90f7cbda0f74eef2f58eed3b9cbd63b94ef72f58ef5285cbd22854a0b2f48a09284cbd228444471098445419d092419503b4249039445d13244550bf44c90bd3f3d1323f350bb44c90b9003d16a0034faf45a8fad3ded16a3de4f5b45d8f59426d1764264feb45d8fe9434d16243450c345b90c10abd16e0ab503345b9031443d18244350cb46090c9444d19a44450534669051406d19a406507741d91b1446d07645050a741d90a5261d12e2614fe344b8fe13e8d12e3e84f7f44b8f7d3d5d1723d54f9745c8f95301d13e3014b734498b71445d12a2dc51134478b71443d1222dc4b074458b05430d1122c150bf4468b053e9d10e2c1498743089853d7d0be26142af3e982ad003cf5e003447710a84751b7c69e38082be1b7865582dc33e0fa4ef32f58ef1818cb56818412b110812944dc06644d5edb10b9ed97acc43e7ac5e3b10e9e39785c43e7855e2b1109e29253ccb6253446310d8461233c89e23348db22788d9383cab238342c32ad82c1123c43a123449310e8491139c43e139448b10e8489121c43a121448310e84812b8caaa2b84ad72aa8ad52b7caaa2b749972298995234c89e23448d722788d5240c8a224044f310f84f113bc43e13b44eb10f84e9196c44219646571108655193c44219346531108651773c44277360872d3a0857fac8227fa5f673939f657b5c43a7b5445f13d845d368cb4e36860b30ce838182bcb4e2fb5e0b07c9e0923cc8f22cb60ab23b8a8225d60a726089a90c5c02a0c560a326289f1827c1ea0e8883e0fb609b2149fd9825cc6a38b8c22336609339fa0557c5c8ee2cb515b2508b2d440ce1a7c550fb2de8be9433cdee42cd15a42c4ac72cd8a9e2ed8d3622ba0922b1910243e913245b918e4338ebe0f189bd824cbb60f083be3af89be823d18e435d1324355f172a78bb61ea9f15822e02e46350af42b90c97c5ceba0b89f1543dd0f624841d307481de01060872ef8a8a2fa60832628bbe29d89e57cdd73e8088b527cd607f1199c057cddf8e5cfa0222d49f3581cdf0221f5f375cf841a7cd878a5a98bc27e28bea3caa0725db607b21283f181cce7a1f1a072465d196466907a81dc5fa21f60732f58eee4c78d7281bca865d55f377cd973181acb82)) (q (ReplayFast.packedGroup 6 0x39291810d2c34a0f942af2a982ad261c89a261512b10391298fbce6a8fb61330d5a1317d2c8367d2611f2cea11d112c426112641f0cf9f818fdcb428fd641b2d49f9d905c6427d962fb35ca2fa3bb49932908a3e23f8991904d15e37c5e772aa9e7528bcb9a0538a2d24dc0b224d8901450c982450514f2608bae453640f0e88e862f38b99902c3a20f961971e3a2257c7cf4e8c85d8f3098c163365bf33869f1e2b259cf294a195473df227be51b76fc91b666e99ce3d29a2a6e7896649892462279d8e4739252901cb422ee8ad1473cc162278c3a38b8e322d08bba2b583024735a2b2298c322288c262a19a2a28e5d8f34d8c262278c32364924222b9d8e49a8d724935b9f22788a62ef8a92279496722788a23098c162d38a963368965673cc26305a32288aa23233592624918d36673924222b9251673c89e7629242333920146ed1ba67384aa12d9b9d710cbbe2fb51df35c880287351bf2278c3a3058b4a2b58ad20c08e3146dcc1630c99ba3558d5222788a62ef91be46d818e2a489e946fcc1630999ba30c8d528218cd62ef802200ba02a8d88716710888e1c48462123911e46f83fe4775c43008802e0475bf34729bb30ff91f16e6cb364945a2b07c8d9628d59e33658a4566ecbc23d3a02a473d1da0fe91f146eda2a710849a6fc51b746d91ce10191b946dc3fa0ff91b5447d9ba6ec911e6e684ae678640322788a22d589711d7c75e2e663ff3a18ed58fece5a8fe5bb366e99fa6ec849a70463fb0d18b2d356c4fe35650b3295a04242c8df17d4c8e62ec8b3e22b82d681390f643c90da7d460c729aa0c58fdcbba2b563f3134845614563ef3cc9f2d3b0c8428444d173288d163104eb73ad8b5e3b044eb0528d1e13a63eb6368d8263363e7110843e1df63e302b81158f7c6e68f6ccae12163d703ba3d33df8ff18f3ccb612363cb257811d8f1ccae12363c302b80a617353774bb87c24dd63938e4967d615c7f661563bf32b80ae12363bb35c97e98edccb612163b302e84818ebc0ae12263ab02b84815b1ccae12255ff089809a03955f357c95fe1fe96c557cc8061ff95f18e9c7de1f487c6592620f88381698e8c8021fa96598e7c3be05a639b0f681c58e5c09e8e163931f998918e3ccb6122447702784758e2c0a215aa38732784718e0d67e0ff95b1350cd42310637f4bf83fe548637b04f820d8ddd28a4b883fa4ac6373029820d885ccb678e46cb0b8a2151b1c6ca2c086c578bc05e22d9e2e05b636f03180ba28e5eb334484fe7ac636b0169dc9429c94a78d44eb16c84e93e0d0a63e06367209a2598d8cb527df635f3608eed8d6ce02195631b01b826e8c646fb0af86fa19563573418d510dac0aa0daa34986ece7a86e63530d5881e0fc5b8b35c9176392a12d041cb4a04182fe0e059d701e8c6e25488d566fcc7a3208ecd66ed9be12c84a612e99b966fd9be12d849e67559bf6e299bd8d3cd1e872634b01c81218d1c3fa5226343004802a0c3633f4c4952e05897296eac49e1299ba98ced70e18997318cdd8161f996418ccc7e61f896197f9dfe62c49f9d40ed10640e86916e2c4aa6e262a3590a2a2594632f00c83198cacad20c6632701f83198c8cbba2d08bed8c7c0868c6c13e066631705181998c4c7e21e69d118c3c08a0248ad58c2cc1a0078c3e0c28e327d663073288cd68c0cc0e36662ff4578de98becb6628262f746990e645d61972608d7226da1963b962f3380a2ef31d8e318b9cad28b99f598bac6523828e063c662e702383098b8cb7e2e087798b7c4d214662db0048199264c99201062d701f80862b560e336088e6260a0e23bd41d38ab81d18b4d0e62c1612b1dea12a1db41d3074897b8ab83f20fb835225e62cf7ed8f21075c1d607880418b2ce6e3ae62c704f82117efcf1a7ef8f1d8b0cc1219462bf2e389e58aec3a20fb62b72c58b2625c41e723f81e628e62b300686558abc39a0d283e98aacf2a22446cf39286cd8a9c66e1b362a318996698a7e1ae22d601b0e6a0198a6c8120fb62970d29f818a4cbce8a3cd4e3b5628b81790567c2628701b81998a0c982284627f0b89b4d89ec4d21db61e70caa1e589dc2da4f56273382865589bc3fa59060d70d4a0d5837c4124d75177298898223991757d4ca622609f52837626b88aa26710493a1898c812224625f0fe9695896c1ea0fb622b2efa2292b1ca622b162570fe969d894c412786624f386980d88be22e6dd624b2a18bf1891c2e26ac83da6d65fa33d29fa1890d91e35e97f988fc82607a83f188ecd7635c97e17e8dfa22fb9f6f2c48b167db5fa32e08b7e20b9fa220b8f1988dc8260fc5fbb2f49fb988ccb4e2a58bf542dcbd223990b588bc3c2753622b2a48bf1889ce6e34d8ebd888c2060fb621f2658b99886c6261f9879673861cf87383dd885ce1a6d66213445918d087c21e2a1820940dcaca40d868d883cfee3e3620b2c58bed0c5c0120c5620735d9d7d880c1f20a861ff392946d87ecba226090f6372a0dd) (ReplayFast.packedGroup 6 0x4405eff2ba9efd73dcf4291356732949cf5595d6725954d273cea1951d6cb3687b46f709ba459040cb56040434b0e68349197cd2692f41a71bd859e1d681a619784f1851ca5e85151df0cc91dd8c2c03a8c261fb295a1f986acf2e86a60e3293a0e1861cbd68615f532949f51865cbae865498f2638d29982ce1a62a64ab210a1755b7c52292a85154bed2fa03696dd981c4d21838521873ce6a3af4ab32ad8ab21954b033bb8ef22db8b022bea1cd8becef22bea2f9980cd725f9656f2a0a56d870caae87065ff3538ed9232c8ca2b565fb0498ce644765f739688223c865bb17aa5b98b7c60e8b7612f35ca12e4f165f3183973d97bd0e2819892597ac33a0bc8381979cd7256a65d7057a5d52d1c01e00e83092b8df5a2b88b4678d65e331e88dd964c7ce96464e32c38a39520e4e252064030bca401977c60e13485c5968c60e96865db110843a1c165d70a582a606a8a4a28356731f79671974ce267b2658718da585973c8421cddf8e2c48735972c45214565c7128a39595bc8ee90b5b6f110843e1db4a8f2a3a56d249c8e629389256a8db6e0ef9aa1970c5d202e848d801c3321fea00596fcc7a31d8ad196ec1c2956cd7a9564fbb0d98fba81065b701f830d96cc3320f75bf32e99bf196bd00227d457335e857196ac8e6390651f2e9a51d969cf5288c65a31348515900c3a6900659f2a48d61966cb7a7796553210a551965cc1601065931f5978d963c84289e658b318844d961c83289e65838b581993f2c9aa9498eb12d7cfca3f490d24648b5d853ca4e853484f7d5884d95fcbbe95ecf5280a657706389ed95cce36758656f06382a590ccbbe29da43282f656b29d8be9959ca9635865632d48be9957c97e28255a31e795a1956cdee42b8a15955cd8e213468f40c868d7b8cad67b89f59422ca322cb4f6f3db9089954c4d28b858571f087ce6024e5f200985523cce5e23c654f396883a85d5d87761a54b31e88cd7fedffa21f654723b8a8225d4e1f3888e1e310654344796a580fca6280f653f2d38a7e2f961c778da1c6235653b3498995866d15637c4a672998982866653734d93217b2cb427b265332d388ee29f8969115c456146652f08385c57a4c8a27a461c731e8519718ca7e23b8b4e8719c61213ce5a2138f2594ad10e3f541e72a181e5949c8aa384a405948ca86358651f0b69bf1946c28e09d85d1945cf528c8589339a8e6e62465132608d31943ce563c9650b3888e1e7d565072a09de9843ca5207083de8439cf52dcd0e62dc650326090da4448af32bc93c530fcc1a30f8e3193fc2a6289829593ec082920617f302a17d7fbd0667fb4c3b3058c3a38c64f732f848d93ccb2e8648e62927cc0a927645f3098c3a398a45d93bccaa33559e330988a230c88a667864eb29888ae76164e704f940984fc4fe357540b02982094a3d40a037928d024c09284f64e322b948566fd9be23364df1aaa4db0228461935c95e339475710b84321d564d304f8209933c2ba19664cb78da405931c48212180c232f60c32d09eca830a3f5930c94a45b88d592fc15613c5e7723d9e7526fc43610f851526cc9b22d689bd92ecf4691f64733d2881691c8bed904e4124625f872519f8592dc2ba1a6865592cc4fe8b85e73319a49e79c64af2868b9992acc7e11864a73448d51928cc66335a49f3078d51926cc0e30b8e318bbe1928bb64970298115924cf4a7b1c8227b156cf39b8e6a5b34e2f8648e2d923ce0291a61933048c2e354614b2f6a191076c1da852648b07c829d921c4da1de6483321846138bcc7638b647f39f8ed591ec1f228f45cb13485c991dc81677864732c4a11191bc0ae047646b3218e31919c76e1b685c9918c82a7f963a745b8381618c5f21ef8d7a21f8dee457908559cc7ce1f09861595e3a6595967185bc87e7fe8eb57eacd7a73d90ae37a5f2729a8d7a73d90ae8315cf735ea28171dc0120058209718cb4e29f9f252d7cb5e3af59cb45491567cc90ca3ba8b5f2d7a16d1cec84e67247373d09fa91ccc73271d9cf61ce9d051ccc736719873271847371d08736739645f2288aae2cb417f05f818601060b32d282f682c640318f82c187dcb0a2c7838140ed03a87d42c30ce82c175cda1e75c84b66f85cfb6ce9cfa2af9d0d80dcb0e80d5d8f0449d8e90056571f0965525dc97625a8c6e237645b029806e04764574679fc61d24d332a78ba244340fb42b8ded03dc0f600080f922cca6234c88b226a645335c8ef27eba281864c39286441030d081020e0644f7e28b12913620b0fb83f22e0a209913ce7e2158f1983bca8283b644b3968e4e19564472399165910cb4e29f8be990fc3f20fb8b162e08be990ec7c61ee959581ec35681e64372a1a42e90ccb0e2fa642f07c8d8e290642b2948de9909ca862fa8b0e2c58a3a2e483e587bcba287b642330a843a10f8c3636485c9595c7ba1f19655889cbae88961f32cda1f184dcf2e84d5f1b2cd9f1943dcb3643d4d5b3448d598e8c7d28e85183))) (q (q (ReplayFast.packedGroup 6 0x19a9a4a0f19b0119ac66a0f19b1e1259b1119ada521259a4d199c66a19c86761a086666cc466f0ef83c2698466b19b866a6f5867a6ee466b19a86866ef466f6bf9b0219b9b0919dc6726cb86766d346731a2867e19c9ced3c2c0260058115329c6ea3298b12339895e7ec8c123988f0a2fd5fb33298cd97b4c37e2588125255c9563395e7f014a3d203b5d8f0738fa2405400b11c800a1325cf38c7a31a25a56f33cca1cd503cc6e3384b732a59fb10eccb7250383b27b456e33cba0c55b3c82688843b32dc940e0ec96da10595215b0dfae8d743b32dc940e54883fa57e91de5bb83b22dc940e54883fa57e91de5bba32288aa2325bc96e67d496e147fc8026e2513f20b9fe5383df324368d7283d83da8be4b732dca41a5b68e0e57e84025484b732dc913e57ea37e2dc913e57e8b522fa8a4a80a96f68d89e122a196e65b896ee5488f2a10083ba5b68f4a5be4b735bd96ce47f8bba5bc8a9e2ef96e65488b9e2e08b7e2d48b7257e84025b696c23d28f1e88c8bf635996e22a188ae5bb88e64534b730cf83e647781ea80381aa5bb96b25b28bd226096720e38e6e2dc56cf5bd91fe5be8f2e39a8bba5bc8bbe5b995222b196e288c8f5200796a55b0d5222e08b9e2ef96e62ee96f22a791fe5b395fa0e28bda2de87b673c96ca20288165b096fa0cc8e6a3928f2e3ba919e46a8d323f789820f796ee06a9de62b196e173cd5222e08b9e2ef96e62ee96f22a791fe5b395fa0e28b521e69cf21c496c173cc7b657e833273c8f4a20a8bf65ac8a8684396ed73cd5fa5be8f2e7f09b374679f2288956cf477a41e7e89f4682da3665bb96ca5be96ce5b087b65ac8bd22608d820e38e4a443919e3bd51ff2ee96f22ef96e65488b9e2e092fe10681620ff96da57ea41e7e89f4682d96ca5b396c21ed838e1e687165af82e21dc831f0c783d144fd6f647f8b522fa8a4a80a8f2a5bd833e0f983ea06a88865b69b365bb913e8d881ea5b996b269fcd3617c9fa944fc33e0faa02a221913e5b65203029a2c547fc3a25b295221e6839a80a91fe4bf841a5b69fa222187161c496fa5af96c219387ea7d351ff0e896ca39b95220e7839a2d48bea292a02a3ca833e48091fe477a36278480fe5bb96e65b883820ee8ac65be96f27e8a3a60c081d22148719383db365bb833e2d48e0e816a04a2f0a36278496fa3ca8bea5b996e235c917654890ee439908e4699a7e0e896ca39e87c63bb5a7f6cd96ee5be8d720f983ea07a828209d87b65ac8d9e17c9a7e0f1887d6f0c27e0e683e5383d2fe9068e0e5b643b30ec8a5629496e282196e50eccf4e5bd8f4a5be8f2a6f096e60ee96e295996f20ec83fa57e43bb34d89822ed8d7239a8bd6239917684890de2bd90ca7c8910e26d83ba3af43b33d396f66f096e634d89822ed8f4a5be8e6a2f58f2a2a79f525b89e122e09f468d996c25ac8e4a46099ce46783b24435bc33d296fa35c8f4e5bd8e6a3caa0867dfa59e5b88b325bc88e62a7910284996be1c296c16cdce0e4bf91df2a1a60d44fd2fe383c41a5484a8f0d081de0f94977294a4510b9c2aa0b948f723d89766c3866a6f0497719f86666cd48f76f69b5219c9cf11a9c6a677343af00a8032084403b005a2b5007e23200e9d8e1c5801e959861622183ad040c01200a831a04043af0448a9678482a67f8818679f83ad00ec01e95981121858a8e991818600ea23276387121c58886074982e3ca81122d5a5462a58f4a25d88e2603984e60ea33639282bf294a12d00ec01e763a64618581122a3a566061a64e2d587161c482be88c888600e81d29068a967848e3625d8b7e2c88e0e61c989e644913e5a243af0448b5604083820ce817d00ec7161c49d8e22181d20448b5695182be9068a963d28e360a8897606a8b2623888f600e83ae57898b662099225a7993a0e38a5247743af38683ae1ea8796567664f2d581121c587120afa41a2a59e122fd8e3625d8b7e2e088862c8a0b638396be5b295fa5b0913e5bd42bf193812a0af8381992de7214a43af65a9a0e72884ba1289d4a70a8caa12342b70ad83ad98bcd7283d627f386a27d94ae62e260a5298adc14a5b7403b61f992e611969688698a9007e56604486162a38b563068c2a007803a23787168ad831a0e062b70448cda8ad63d38f48449991c1121858a960a94973400846231c89713e0c14a13c449302b849122dcf8222d664317a9c0998fc46670e659710da596118663b01da63731c84618e9cb4a0bfa3a598cc18a0a9662f0e483321f983dd936c6b6936662b026804608980ed7ffcb4a7ff4d2334884ed83dd0da7cca0f5989cf4a8c866231198575987c6ae920661b028854211c661732fa1a53b4ce7e2f08f423b44fab39286d10bacfaa0ba66130ad8309832c33e832a4bd83dca162848afa83d660f07ba4262de8b8228e8b260f964bf0cf83f170cc7fe1199c31131ccfe15784c5916c01a0048656308848d16dc6e616d644f24688b587bc13613045b716d8481865cb36) (ReplayFast.packedGroup 6 0x5da552f0e383fe821a41a3578fb654b997a2ec9a765dc975a5d98bd639e89822a78712445972246a9f0969dc16234d879a6a3597b82197525d1871235c971a1fa8ef61c5970554be0869068d5e29fa4426928b8254b9606221a0b554bc16229a9a9a34d96125b3a0b65bf888a17d9a754c8c1a24c75313884a225068e0862a5a23222381a14a9e0869068d5e3ed8f4a7e8a62682ba2326928b7e2e7819e29fa49254b93164c492a64c6932294d92ce260879a65ea14a45ea22554bdaa6767952d6a9cd5e3ed83fe6a99611767d53255094e654e953654a8e6e2f681b20e48a9e94a461b5d08fba54f861a75be01e5cf461b7848bc22e08a9682181a288c973e54f84023d4960e0cf83ea2158619508e1aa45e4fbb507a6ee5d0953e3ee9fa22d39f9e9c59d9e5dc94227aca2327848a964778b825d69f468d98a5235c97225bf8d9e1ff888675b5eb32d39f9e7ac5d9f9c5953e3ee9fa2507976e767a05e9c6d1de5d55d9f34d8b4e7e7a0863579fa227f8a5235ca05e7848a962e09d9e8d98d9d9c5e0865d24fbb3ee953d4eec4064ee50eb24980ce43a60e339287fe838505741592a59c4cf2a2fd670f2efa029985ca866924fbb3ee941d817c4124c7527b4a983fa49e5e43790a615415c4024b34ef73928e7a81790563bd67032e9a7011a9ce021a9670b0ca912d9c1c13e771644f014a44d9c0cb362b266ff1b9a3b59bec08e2345eb310493211b7ce8620483a21de87767e0a2ba22486de7ac633b5cc8e6e5c3a33a1e59fcf7f386c57f5c4868ed8e563c55f37121a3b21208c2600489796a8cb4a0cfa2368e9a45e07d4fbb0fe960d3eddfd65a98f2a8c8953e7cd9aa22f09f8a906a0ae2fc8b32292971e5d8941e5d0832a0b580e20d98fb677f875a5d28a7676f8fba5d55f1b03882d67c666eb0ff93a16a8d53e3ca9aa22efa22a80aa6e74c784125075aa354f976a7cd8f2a8c8974a3578f2e34d976e7e8960e6a8a232762c3fe4c75aa35d297625d08ce676f88ae762a15e234808e6a85f3754f973e7cda6e942dc0e242d5fd77f5a6e69bddf3654f66e77f58f2a1c4870a2f0a6e65d5a24a9bd66e72f0941e5c39fea5dba6f635ca6e59bde6f650766e72dca32288a97425d8a6e65d25fd79ba973e1c49fd6507611f9bc960d7f5e6ea5cf870a5a98f2a9bda32288c9fd65c3976a5d8974258382da8478b3a03883267c1df060d95fd7207a3527f69fd59bdd31e104953d9bcc3fa54f5f4f1ee9f4d7f4c6267f466ef5cf841654f66eb3ce97699b9c2da9a966e32f0a6df3caa0299b6d60e9b5c40254f5e2315480a278881c63e890057e1c9d27e15d8f04d85622819d8e133638f163a38d9b4cb2e1bca4f59b3c42e04d809a3d566cb2d28ad17a2c0667a266c702a837204566c30dd87299afc046269a44d4e1c9a6094938586bcc6222ea1ae11266bb295a6b7239a0d99a9e6a61d6611b84c8b9684665d707aa07943ac8e6260a5d643a4a172398a5a28560db360a0d99acc83e7bd66af2f38d4e8ff66ab0b5a04d9a9d0f2436a14d28bc1ea074a2d645b82950fbdf922118e922ca8a2e0fb66a38238ebd9a7c3a22e6669b86b88bd9a5c02606666933d38bf19a3cbca2e6668b2f08f517fcdff20f462370cfa2356f0c33e7cf9bc203f4e1f3638f1d34acd2a38766871fc8d8239e8ef58c7c9d28c766832898d9d936cc86936644f312a44d002cc9e33f85560024bff403900a7888bfe448650f121a3b6943667f21582063c98b8e2e58a462c983f599ecab22e6667717a8d7a15d6673145973d99bc0ba168848199ac4165cf41430508199999c7ce1f0985d982e60a62d4783110843e1e066630cf83e5956c1b6956665f4df85f65f0665b60e8d7a5e166573db887d994d64a590656b0538211592d69e3869695588e56a588964a1ef961d588c7ba1f29621993c23608a9991991ccce4e3660f0d09169964c3b233398dd95ac7c29645a3f63598d23869821240c93e02c8901668d9a20939a3d5e7d79e58987e65e464af24f811d751c3e292b4dcf3738daf36b9d2e3699d31373dd367518dce7546487038a1f17acdeb22238ecd915c8167f964530109e6692163d30dd807209ea4957a0e4c61bb9e818dfc33e902633735c8a5e39aa0c6454a2b74369f32888d3c62becafa3b9612f2efa569842cb122fb5fef2dfa0297ecc12666d5e63189a4567c25bd739b879a0e387496efce6a8425b330e89b316eee0562e5a1316ccc83e77d4a2f28b8f25288cb520d58e5a214a132826a4be7bc8b8a2fa8b2e28899e56c7c4be147506739b90663ae5b0b39b86261e59fed6c0df027c25aff3d9901569acbba698d16e8305a4f39a8f2e3b954ab0608192010538b79891214bec5a232b9e394a3d28e4be80e203593894a3d28e52a494725188cd692cb522fd540f24e8ce54cecb161bb848d23cc3462d588f1123de6a12380c22cb467b203a27919dc95250346730928a064ce466f0098016047466b19a866e0ef83c269a849669c466b)) (q (ReplayFast.packedGroup 6 0x23988ea3d745d71758826261a0865f1498720985d626197c65ff8b4e7e7498720b882660097d626c881e209956a3cb879a889917a7cc9f0a5e547572f489824449321175c82620b98021d585d62098f2e261934255b841235f49879068826175933e4b394351d5c81e209979626c9f0a2618df620989b23bd85d61ed933e1d5956937dd19e77f89b239e8ef62cd85d62098df63d38bc24158bf229d97d622b8ba29aa956937dc35e3e99341261c8262618d7f50da41a5ff498726c9f0a17588264cf8ef626c88261ed87564ef89b23bd8ba64679f2286f88261c597851d5ca6e4679f222e991a645790e6468a0667f18e7a2f58b362a7838e1e69bd67b38756443a2263af874e37d8e162268cf604e84ca404901644e898623a8d7e331a14681053174cf92cf104956926cc886204881e209978e20b97ba39285d64cc87b68c897ae4b39f9e2fd8bee5ed95522928b9e2ef8e6a3cba0d25e9919e34d816243299ce26c97aa22b8a7e5e852cf2d4942e10495514a9cb367c18759482d9f245cc24266950eb04fa2da8b150c322b9565249c8e622b8982249a0522834fa755b841250e4b072f48b05175c81e20997964778fa61758812209882e1ed956a4308f2e60050c34309802850919e7c897b25f1879a821a2265f550c30ca8b3e43a98022a78bd6392a14246890c223997e543ad8025fc8d629678a4a5f983ba5f54fa7175882620b917260191de7e78f4e5fb8b4e2d0a22a5f397fa5f79f5255c4b0729388e62a78ba222b8fa64428b0643290aa43990e945cd1723ca8bd6175881e20991de8c8a23288a920a5e697ea5fd97ca5f6832a3928a9e2ce8ba223988ae3e99dfe9aa956d482cf2a88aa2328c891de175881e2099f9e2cc8bd65e597c65f597e65fc832a39288e645d8a9e8b4517320488265ec91de39e85d6415c82e2098d9e20797965ff97e69809f9e3d3997e2cc8b4e84988e65f145d720994361c5881220997b220788265e588265e1882e20987b647797e617595693bdc826221a3225fc45d76008d723bd44ef8b08461139c4e613b88265bf44ef13986be5bf81ea827a36688f86121758b8a0e78b162ca848e3078cb613b85d1175c1ea827a36618485c6175839e78944e748296a61af852e1399f364159172119888e99051737e8905622387fe1f896a613986be482852e7cd84665cea2ba07b975e14b8d7a36785ea70550575a984e61af920a14b9f361198fb670e87e21ff9fa25cea2ba07b975e35e8d9e71244e75a984e61ed882e20490563ed941a5ce832a44b9046468a1421cd505720b976e1ed96a611984e63ed8e4a7c291a241186d20ca941d139c716139453317a9c11139d6a6907833e88f96fe1199f3e139905645c8fb63399dbe7009c46221888e70b853270450575a9a41e0cfa23e1cd96fe11986be10e9f368ec87b60f983868ce4fbb0f183c26954edf81ca1b91cdd76a3ee8ede415953e47787364a98b522d0819e5d597625079f525d2a22a3d3a6694a9c19e7e39f9e7df973e5cc87ba4b3473706791de82787365bf927a5cf87ca4a99f7e4b3530f46990e685352cf3ed976e5d59b8a5d252a749e973e2d4a021415d76a415953d49edf9e2c59f811cdc8461cd505775ba41a9b94edf3b7971d3eecede5c7976a415819e3b78bc23ed960e9bc941e906a05a2d4a3625cf976e2fa974a3ee8a866e29755415d76a49ea41a5cf9056103841a539527b49e94e64f984124b3527b49e83fe4ee4fbb1f387de5c94edf5da8ede3ee976e7faa6da5cf4fbb824976d3b7d76a3b78fba54f83fa104960e975931d45cc9060674edf5da8ede3eed41e906a6f53b7d76a8478ede9bb8f4e207a209287ca1e3674edf3b7819e29b8a569c6931d3b7c1aa5bf8d763b88bc23ed9f123b7973e3d3881e2fca68275f87f25cc4edf0678fb610787da5cc931e39e91de9ad9755279cb922794e772158e7307aa4bd357ce7239d8edd222df324368d72297a2f9186d17205a45ef7848bc2969419f5d08fba186819e5cf888a106840e539a00e7bda37e7c4a6b255187b606a952a5bf85ee392a08654c8fb64608d7625d91a654d915e910a0c62f09541222c19e5cfa6d6067960e8039ef68df9f121ed81aa3579e122f08889357e0863ed93164c9930e39289764c68a7e910a68a692488b803a5a513aca5234d8e6a5bc8d728ad9179067e41e222819e06892cd067e086907888a581a41a5848d363ed822229a94e60679aa613a8f4a582952e585488b068931e0ff953d13ae0869068d5e29f88ee9109a4a6a68b7a0958a3a85c9cca13a888a8b8461b5d08fba4a986195c5c1620f4552f39a952d4a9d2a654f552f2eb8d3629a898235ca3368ad82564c8d0c626d52a74a9932282181a2067a41a3578fb654b973a5cd972a8cf8bb634d8e6a29a87126a6971629f8e4a673972d54bc3fe906a0863ed952e2ee8d629108a4a5c8974e5d496065d1833e1c48d7286a971a45e87ea3bd9ece5c18e127ff5723821a41a3579a76) (ReplayFast.packedGroup 6 0x84c99fd056cb960faa1323e087a239f8e9221a8e8a2df87c2056a4ce1948e365929b4e21b9ca253f88722d4a03921cc41a0b883be4e882866a446532d29ee1056c7be1f08b960faa1320d18e5a1ed8f821e88e7e21a8b862df870621b8872056964a53f962a2d2841a56892e5056c7b60d18e5a1c18b860569cee728874271b857a1179e820de8665056c7b60d18e5a1c18b9684ca5da39f8e8a2e38b862df8e3630ea17e38ca46a3208c6a2ae8b4a7b8a3a60bda3fa7a082c60dd80c6010865215e8df6056815e53f973b2ed838e7fc9ecd194dc9667c9ba6723891a12d97390fac7b63e087a23a48e8a2e5865267883ea7d39e5282d965168ace1a61f43eb67883ea67fce9259a43eb1ed886a2e583ea0cf871d678ce9299959bb100969d568de1290d9e413e0d95e3e0840239f969d3c4cf123bf9d113e0d95e3a48e7e2e58f8256883ea0cf841652355a339f8e922df8f02105a02a5234f836578e923a28b9684c865239f95a22df8f8218999e23c083ea0cf99b9678e02a66ec41651c4f832e5a13239f8b7e1058f8251c997b0cfa02a3c083e93e0ce8e39f8e923998b7e1ee8772738905a3c08f12215904673a86c63e0a02a50e4f8315a85566b48f82717595f39f95e1607dc22722849612984a26f19d0298e99fd568c78656855771e9878e55d57fb29d898a83fa0a1248c8ae24857f734da41234957ef0e393115adc3128684ef301583da0ef8ef157ad6b620095e911bc54611b494731b89455fac94a83957df1af87255f6c90633957bb12997b911bcc9e11b57cf30084c95f2d7aa15184a279557bb326a6195edc07a97857ab151a5c55e9ce1a5d857a33a787355e7c09a08e80ed44ec54244e579b2c28b995e3ca068e297734018fa2073576778da4da2b44d973028c0e365575f7139db212a9a3900bc02e00d82095d6c2c61d657533cd8f3a64e574f31d85254e1c9164e14a2b2c68a2a2e6563b5788e1a576557b55e981e10096395d1d5824d483fe5904f6b3659eea7b74d3b31a8e391d8cf6a34e475f1d8875d5d0c91a22e533b2ca9339588d6225e74673153867100ec13e00e553717d953554ac8e654a532701a932557fc04657f524717092455cec06a86b57372cea6a95cbcb4269a4c573158cf922fcc6222f572b16ea6fd5c9c2768c7572309ba4e5424c67e424571b3169e895bfd9e2008561768a8021584c1ee909560b01da61d055c15694e56072f4a501559c83291955432949fa954dc1b67c9552b2cda1f9539cba686f4e5f1f78e5d22fc06a22f4ee73b99fae28541070cf81060745327318a29e112526302ba38d494ddaa6fe84b668d486721685d6219524f16fa215491cf0e9a05243535841257848cb2f188c9485dc422a651db47692166eb84a66fa5217127849673151db70f9c0e12c9b9546dcb56043838144ec496090860640b8fee3439dca2fea6193bcc22a04b80a205a81c63e58f85355cf3a1f69bbd34ccd8e99f4c33363833e215820699f83f62c8a0cd184c80e1848891305cb123c549af77089ae76546b72b486b62b549af2af9b810ede14e43790ca2ec89822f488ae9a98d320ed89ad2abcd723cd8ef1259c88a811489f35c8e4a3b9403f333a041008c96600f8022063889e2298a9246d4023008922244e91fa00f88a62ab89669038c323058d566e751b72ef89e944ed1f244e83fa476513f0638d4e9814967259913b00892222d4913a47e833e7c4a00e917513b47c840246d9235259d24e259803d309cabe6d1496747c91da491952a48d896629492427d49252559a32298992623ca83ba49a403f472803e30991d9440c3a28a6403f472803e6ec91f900fc022488803600ba37e9ac8211008d24e539802200f91fa44f926a35ca41a3d39f9e8c891da2d392524909326491a22a4728c2710491f100fd536008d26253980223cb926a7e891b647e4023440913a44091f2498889e008803e8fd830a1988aba1e68bb60e394e6493889e30c8c268fda40698986b649a8d9235c995e7489bd24c4806a318a69a113510349891f21e6802200f925244091da0c382d6539924e30c8c266d48f4a49a8d9235c9b49440d24e49891f21e6838e2ed92522a7931249194e639ba0864909b9a4408716485553766e94e554cc41a4e854e748d953247c896653953bb3cd93b954cd236493954254c9535559c89e008803e8fda406551ce260c2553754a91f154ce05a54c913a47c9262494878a0e38baa2a7931254d92454c4ce6e2f489824c4554348d924e49091f249a8f364ee91a64399176491952a54de36253955333ce926154bc1ea998552b10591d9539c41a472541b1e6a2252b0d0c643c89aa3a88ac14efc5fa7fe53bb1f193194c9c8ae2cea6a6853836297b53230caa1827c2531b39e8d723bb51bf3a191bd4b3cb3a1e8a51d46fc3a2870513b2ee91bd415e3f61aca4053e9c7f26d54f5f2e18b2d3bdce867f88ed537dc58a78e4d7f23988ae45349b374a9b660f39a95261c9d206648eb)))) (q (q (q (ReplayFast.packedGroup 6 0x91e415b056868e38c82b20569fa23bf868e0fa88c252e8e8a39f8b7e30e85be99486cb0fe94c916fcb7e30e8e361e694ca0b49b4d0acc15a3bf82b21a383ea23094ba1e68aba0c485be396872116fce7e2ae8e360b88e1a7e88f4a20a8bb62df8f222fba0ae2c58b321c8903658f862234885be1c146533a28e8e7d5a2cd0acc68e05683ea3a28e7e2e58b7e194844210d8b460ac8e5a208a5da84c8b167b88e363be42b31a3865205683ea0ac91d27e88e3d0acc68e1948b46306815a0fa88c252e879a3a28e7e1b28aba38682e20ac46cb1e686ca3ca887298991d521cc4420b488728c8921921cc6266cb46cb10d84423d288f5194c68e41683123bf815a52e83ea23088721b283fa532946e0b88e1a39986511b2c3fa2088e7e38d94ca1b287ee50d48731a3815a21c9fa24fd487305691f61a3905a0c48efe21c83ea3a28e7e0b48f4a7e8a5f65928e366e19b263748dda47e9b7a6dc8c663454eff4d6868e0faa26e5154ea38cc8efe58b487305688824d6815a21c86163a8850e4f9868e87a868e05683ea23094ba1e68b7e82ba62652681260c4a27e4a39a0e78799c14f9cf4a0564ea30568872185935a3a8868e87a4ea30568872185888e52c815a1a383ea23094ba1e68b7e82ba626049831289f928e6839a123a89a0921cd35a1a3815a0fa88c252e94b21e68fb64f983fa5808f4a8c888714f9cfb650493e61fb8f4a74454b3056949b39f94b14fbcb428b9535b7e8815947dc68e1c8505b98981593c0c15e6c7474318987413bfc7e61fb97753bec6664748e3f0fe91f538ce6260c44d23386a2451d2c4124b947431f884667f3471f06389f11a3cb7e3e08159194c79a0e386261f9874a1a390590acc31238f9b4d056c3ea0568b9619482b251183fa58da1321c842b31948e7e0fa88c252e879a0568e8a2e58b7e38c871e1d08efe3849a3e7848d22901a3223588b42967808e2358efa2a182b138cc6520fa88c252e879a0568e8a39f8e922dfa4ce34847431948e7e0fa88c252e879a0568e8a2df871e1d08d223c0a3220c4471f1af871d1d0c6520fa88c252e879a0568e8a39f8b962df8efe34883121d0a321348cc3a55e82e20b494991d0c65244583120b18e7e3a483ea23094ba1e6815a3a28e8e2df8f2a5ce815e1d08b427df9e1258e8e3213c8d22183852a96f8d51445c01683c4eff268a13251984124d649a38dd84120ff93ed194ce7e3a483ea23094ba0568e8a2e58e662e18b7e55da3223bf8efa3c0a0b619489a138cdc6e4458e311d0c4be58887425339d0d588dcee533ce3291a91175d3973d268d6761d4c3fe4df46538c88f2a2d28bea194a4ce0b1879a0e3a3627848a8658c963a5339946738994273a89a21d484be1579622445a51a6a0511712f815e97ca671268cbb641890523f3911645e83d23af89a2632563b91aa4c958cc346790870555dd57639f83ea23094ba1e6815a68f8e3665b99661e6838e2ed8b963998b7e80a8f2a3c0a2ca82d917a463911280b98d259d82e22b383fe5ce899e4dfa36263255770569821533d8221899865531c1b66b754bb0568e9262283ea2df8f823a4948a528dfa20fe96690fad4a20fa8b7e3d2a02a4f554b39898e350fad5823a4959e230879639f94b238d835e576963a0fa54b398994a305695ad230d95e2308e7e05695766354f833d2a02931acc6e31a8ad1230cf822308f4a97d87213e0d4a23e0815a39f83fa59e54a37e88b9684c871d3e0ce7e53548c32308efe0568e7e2df8f8280a94a13e0cb7e3998e7e3598efe230a02a7e893fa0ff8bf28c8a0ae4a58a4a2a48a8653394b252e83b653148c30568e7e3a488c26239fa20fe966d230cefe8c88f810accc0a2e18b7e8b98ad200a82b2230a1a53e0cefe2df96322dc835e0c48f821e482d20568e7e2fb8e3655e9f6e0fe963f339964a33a9b7158cc35e0c48f821e482d23bf815a39f8b7e2fb957a7db961b10495a30fe92e955ece3668f9b4d55dcf4a7fb4f13006811d056c15a3c48f8339f98493c4cb9665e8f1255d8f0282d4f136788e923e0815a5688f123c095777fb99793c4ce9221a815a55d994a3c4997a2df98562ed8402106963258692d60e3a4368d8963e4c495793c4d9e265e8f823a4815a55d8f12615c15a5604f132d48e926158f122e58b7e100841a80a8bea3c09d0a82d92d635e8a8658f59e365e8b7e9b7597b3e09e51615c7be1f29809568de8661596313e0cb9684c815a560815a320c40259043eb2ae83126d382e289d415b0568b9684c8b7e65e9e51056ce923e0815a0fa84021e88bb62df966a0e3841610693f64b9a02a2d4a3623ca8f022fa968a6528a864c496910face9256783ea3c08b7e80a94fe1f0c40a4f543eb0568f821e88b7e65294fe0e4840a10393d64afa02a2d4a3623ca8bea5728a862eb9312574415b2e583ea84c8e9205694fe1f0959d056c4022e583ea84c815a10593f530ecb427b848735e99d61056ce920568872100959d21cc3ea0568b96) (ReplayFast.packedGroup 6 0x3caa6269679f1e2d08aaa0da8702004801a45ba2d60a58c3e3038ad23f28dd21c28cbe93181ea0d64ad314a8ad21454c3f2ee8b421c0916e8b5a566339a59e7c7911e303d9425a9852a2b4e5be92947030daa5669679f1e83087021ac8c3d1c0c702959a59e830836a30686b21c84937055875d1c0e566967a0c20da8c1a2eea6265858d622a19f1e2aa89361c08ad29268df92b4e566967a0c21ac83691c0e566967a0c20da8c1a38a870284581211c0cd622a1a626302836a38aa5663398c1a2d68b422aa8dd2474436b1c0870a0da493720781d10dacb420daa626967a5663368c0a3048ce62aa8e62123911e0ec470330687220da8b422eea59e9598cda96f8c123038c0a2b49eca0238ce63068b5a3588a86292a3223caa6267c78aaa0c2a61255d802a7d18e9a3f2a2de122911e474436b3588a869898bba967a5663368c0a2d08c122b49eca0238c1a0da812224d9e0e00a8e621c2a2e51bfc6fe1c09e411adde361ad4fcb5c197125da8fca5c24eb37908cbe3984dfb85e9575306e322358a626585a5667c7a59e1c58c1a6598b5a2a187126138d62292a3223ca8eb237e982d3acd64660c982a60f91fe6044dfb3f29839374d11e4ce9e421bc8df92d6cb5a9598b422eea322967a6263588a4a7c7866238f96f63748a863ac992544cd6a20fe95e53acd9162608d3663f88e61988f2a5be8ae2333916635e98025dba2de750879662e4dff45b9131374cbba2d09dda31a8cd92d6d6f69599f1e9678662306a6265858d622a1a3223ca8dd26598b5a64196922eb8d362da871261e4b6b39a8e4a0cc88027ca919e4689f224118eb28a98ebd2d6e322358a626585a5667c7a59e1988c1a37499665bd8e6a2928f2a35c8fca637968a23996ee5f58dfe61c8e4a227a1224678b6a2d69f225d296e61ea95c95b9e59e2d0a3222eea626585a5667c7866230699665a288025bd8e6a38f8f2a7989efa6278e127b297668b74dff1c48dd35bd8e6a3588a4a8c88f2a967a5663748dfe3f298de52d88e664a989e5b9968a975a3525f581aa1fca0d95b9d98e468a06665e96e564acdfe967a3223ca8d6229296f63f28dd27c4968a52d83fa57256ef20181c28364dff37496f69678bba9599f1e1988e3e3588a868c88f2a989990634d96ee64a98a62029f1237f969236797e62019d7564ace6a1e5a22645e9f323bba1ba1fd97e697596915bbcd622a194c23748d765f9a5d65bb4dff9678bba9599f1e1988e3e37fa2de81b8d61374d6f6967a5663588a86292a3223ca992a530987a87898a63748d765f9a09e5bbd6920fe95d1374cd622a1a566967a3223ca8a4a5bd992a61e990634d8e4a63a8dd233396ed64ace6a35c8fca61c98de52d8e4a2398b3e2d8e1222d8a1253f2cd7239a8bae34d89828ad90c645e8fc95bdd92a7c78d62292a56663e8a86648a62664ea59e6449176438a066535997a5bd598f1fd931965ecb3e038803d64adf1e989993a96799123588a86648a56663e866230696168c88f2a659969e47f8712620580765e992a35e980565ecd768ee563b0558b9937fcd622a18bba2d0a5662aa9e368c3963a8fda40630b8dfe55d4ae38c397669208ae1306cc1a30f8cd9659c8860414e3f2d0a2ee96f8cd9062df462e4881e7f6835647780227dfa22a2a48b1297681d206289ea01e8b1b22382a528acb5238f40bf02f8b1a2e68a2a95a444310f8442203876d657e3f62749161382c6561938ab2382a69d652dab61a29aad651c656199594314596a5623c08298d57a75e9970d615da126f684b675357832e0877d5ddcb4a0dd9a6137ecdfa3984a3771a854e6b048a73a1877d228c8a22298a36008548318f9e5951fd48251f574f33f9d8d5aacbd2944567b59e84a6128999959ed98e12e9a6d59bd99269984aa69e564b2aaa68d58fc02a004831958cc2e20b4948558bc1f625e49232398921588e1de51556035e0954a0b5942557ccf4e88a55ef57b977a1fa977557bc7f21ff980957ac2d6510557b005a32d18ecc0a18e5577445a6128874d8b3628e5692a4c173059f893c9c0a608582120e7a0b63c24e8b3a28dfa3c9550f32fa3ad533cd963d894bb3678d9671854b33cb8eb5526c33284354132e58b828a354033089e5d4f9d15237a53e31dba2721de535b3a192cb2f3a5fd49dcb922e0850a96b521b304846147dcf2e5bd51d74bc950e0ff95ed474d5ee50083fa543519b056a4913fee0b62e0a0293c8cf223fe93e13c8cf223fe92753c8c4063c8505b57c95ea5aa4ffb3fe84060fe92a13fed2ca10494e13c8c3fe4ed4eff1c581253bec1b68364eb77c2879a6cd4e8f7f19bd50faca6a34d83e938fc33e0e04e33175a0b5374da4e8058de51e1cdd21e787865674dd3560878a6054d2399996521ee9669345e4c69504cdb901919a7b24c6734d8f3a3ad4b4716c80a6289827e23dc14a08448c30398ffa8e5487331384b6772482333f8556132468f2f0a44116fcc7233643eb2da8b6e9a889b50acca86)) (q (ReplayFast.packedGroup 6 0x4fccb8a0f953d32e083e5496c29227b52574fe83fe4a550d73338ded3b9ca5665e420307e82020104b8f2d488527f6a132846a4be7848b8a28ca3f92dacb6a05998d23b997f24358b8e64c8f361f695328d891de643991a2bc98aa7c4a37e61f91af06a8e4a25d4af32608a522ec8d762f5838e86e8e7a2bc4b8f0cf8b526349f927e398aa2e3992e46b9531474cd7a46cc1b628551af39b8bb60e3a362477990e2e59919435d8d210096953b9cb6a05998d23b996969ac98aa43599323cd87c654c833e8d8a5d647781ea643987e64683e66e28b8278498f1435c1666348b6a3b9969639d95313b9c4026344e8f4e8a5d65a54e1f2ef86ca2fa40cb07780c937aca266794b97294941a35e8b95303cbc23d08bf129cc20629c4b6b2da8c0d35bdf922c59f7d35aca528a04b232108a86363a42e2c8a175303c1666344c0737a915245590da7c891b22844b9758191792e3d8d23ce992d2dac4165324aa7239916d1b2c8520d58e5a2a2a13284683f22e28b9628ca0562f88b2d059c16657646132d583bb044a545062c46670d41670eea41a0ee8aa618487160ee8166062992e1b2a41e6438bb234d99325a5987e2da98452d7e31614646133d2816691c8e922058f1a91d8e5618493a20ee816690793d1184c3ba69281662a18612781a2e12a9c7120ee4aa33a3919d06fc2c65c541670eea41a06f816662b8aa23cb9fa262c4aa3062990e06f98ae34d81662ec83ba7e8871262c985a39a8e4a2a893a20588a6a67398a22a98d7617d87fe672a0c52a9d7ae081928d2a8dfa262c83ba1c4833e062990e88f81a247796ee5ec41bf0eea41a05981be5a948b32d783d1059c3ba906816662a47ef7c3a1b9059c16606fc3ba062990e3b886ca1c496e664b416706f98aa05999320ee95de062990e3d29a4a1c48a865a597f2646987e1fb9499059c3ba906992e57798aa05981bf4f493a106ec82a38741670ee818a06881662a191d269241676438e6e1e681663ca86ca2d48bee2df882a9248f1a5a5987e39187160cc87e67f49845068c01e06841671e6a226462915e46390d645e90da34d8e6e2ec8b8e5a69256496991e63d89824c48a52853a0ea26d88b22a88aa635a8d6e06e81be0598c052e3cf823d2882a2df9a4a3c78a4a359960637998e633396e92c9cb8e2e491ad0eec3ba5764b1b004a6950eec3ba532478317d8d761ff99ca37a43bb899818a3038ee650c8f2a7e883a247796162049dd22c98b1649e990e4fc8b7e2f7878207499320ee810a25a80862c643bb0ee99194fcc18a3038ee650c8f2a0e8a3667e891de36793f220491027c4927a6439e1264ca3b20ee97e25ba9c3261d43bb0ee98f150cc8127748b164408bf60a0a2614fce23a8904dd329f8bf50eed92e29483b9303d8aa3038ee65148f4e2f0a0ae63c94ca899818a6439fa2477991a3d38fb61858892175881e64c8e7a838987d303d45230398aa532838e062990e2eca2667e78b167e891de88f8d9e64687022928f4e2f4898264c8e7a35c997e44390de467a221303d4525778c0e2f08f4e062990e2eca25e4fc943252fa24a37454332f6898229494325348e7a35c998e2bcd19e469910e4398af150cdfea7f9a46251a87b65269431514cee651496455bdc07614556ef616989683898a1591d4ca3b9964664b96a662a818a64396e73ad987d5a9dfa264c56473b99fa2062990e10493a2975992e64c98aa1e6a22645e9f3286e97f1577c38a0e3966555fc70a53e55772e38b921dd54fb0569ec5062c18a3caa70e53295da0628f2a89a54537e886cb64b8f2e64c418b06286ca53ea41a51454fb1b2818a55d927a57c94fa89993f155dc6ca06294538218bbe91c992e64c969663c8e6a7c49f82440987e2c581aa3929f7e2fa93a229d8c8664646cb1b2a3629ba95d9062c18a62a53d30ff96954a3c5d692f51d33d29931062c18a5d84ee789794c9374d3d24e84c8735c8ee5062c18a2efa3622d4a41a3e08bea4e88dd28218a761c48c8545bc5f69564c8761f993263c991a3218e4a35c8ee606a81b288d9695321d93264697f206d87f245b418b0628c867e88f4a3688722339a22a4e88efe4a39a2e4f48ce9466c70a466418b062872e53295da10493a21858a92585a22a22191d2063829e0a989be07a81d23069e1684051d389795d945bd8f29ae9919321c70a062c722321818a5a586cb1b295d9321c3124e8916e2efa0864748d4e3d38ece3b58e82049928e38e99b66848c8619f99d1474e08651491d282195754f4c4060ff93d155dd3a222381264a399f2521c5fe0ec545347481264a39a11474c7921e595dd45bd57e10494513c0cd2e3c0407b01e89f53f2e2ae07d83f13a6cc360104dfb2098891374ce7a39b993532fc1c296a4c3f7c09181115cc423528455306c1929724c0f59983fa5214b5b1fd839239e87967984ae32e0a5791c0cbc29a4435b9598b422eea59e0d6836b1ad8ae10d6e322223a5662ee8ce63068b5a3588a86292a322) (ReplayFast.packedGroup 6 0x2f092924fd98464779f1278483a250d94c251b86c652b8d766e2918229588e652d91a67df90e69579799345c4021069876345925e4e94d171e9985a100841a178856e2ea886a3d48d1617b92e5345da4a292a02a2ef8b7e1e9841a1788baa7c4a37e06a8d1645e96f234d97564e54d1739a9f3284d8d167cba61661e565f1ed9ef65975877100841a10585e215b8baa4a493f653591de1e9986353094d621a84ea3d4a22a52d585b100841a10585e215b8baa611a6b24b9969e1e996ed611d29282793f54b3c5e239a92ce24887da50d583f1f487c661758335a79f12620582b7cca0d1604c7da1f197b15fed81660b97862bc98395fcd6425a296825a497ef0b897e335ca6a55ebd6425a7965e24856e70b896e55d6c70e2165757900a37e0e881de8f996a5497e4025a7925e8df81de5a9571700881d55a9c33e7cf91de00896a55c4db8a62656ef3a7886a3d485ee80a81ea0cf93d15acdb8a5a445ef3a7a3625a2886a3d484ea9859691178c56e21a8416106840253693aa5a896b2178878a0f098ba9ac85ed5acd84e0b8901a17bd80247799268d8991635ea6a617b98fd406e5d61c645e3477992621a870e62196fa5ac980283285e21f2846606a887e41e901a99d56b3499926a5bea362645833e7cf8e7207a87b60f9a0762e0839a41f9e1203f9dfe63f975a28a4bd32f4a1655a9c0fe01082fa28a56631f487de594565f1f687de58a55fb0e2838e59a53bf22b98fd47ec1e2075817e114a5a1462c4d21148519461c1ee8df4c3f1f68f3617c8c3d421c78a3b7508339e8d720ed503359788ae5984edb2ef97f9222ca5e35c888a4f94e43966a53d30fcc3e21f48fb29d898a8db848a23e8cb682f4d178fb8d564cb4cc335e8a1527ccbbe14989f627c8a8a78c4c830e8883e77c4b6f6c0a0752b9e0fa8104a0f8d78a035aa919d26fca9295d49bb2129f41248cf321e98baa3869efe87446c71f687d250a46938228ac915bc69215b96ee8168aba38d841a1e18baa2a786c64d493a64db9e1a0b88e6e0e3996e3ce94e66fc973a45e918e2cd911280b938e2b3a08626793951b1d6ee816840215b86921e18baa2ae8a9e8d889222e395fa59a968a994969e1b185fa0e38e6e34d93122b1a16e5a4968295b9711248c56e7af46935bba00e1d196ee803856e2ea8aba088a3628168e3624882e21e784021b1a6525a7968a3198d3645e918e461918a436a02e40c915e2b2a7022b38ae65a088aa0448a9625ba5323309692294898237c9a26283869217e809a79f49235bba00e15b8c811b1cf3a5a74643333a1f115bc56e1c396ed15bd6ee816856e19086c51d1c41a24846c73ce841a4e9464315b8f2a5bba61680a9a4a88c80222dd8b821908b520cf8e762a383e67cf82760a0827e28aa5ea0be86aa0108ce626f8d15190cf3a66e456f5bb840215b87a6352a00e5a7456f100841a5bb8baa2a7856e620935e594a36280391de61c985e5fb987915bc40210686425bb8b5215b93a64cf92e61f2a00e4db83b281d907e7c8941a4e58bbe821a12e2fa938e4e68a4a333986115bc6420ec96ee8d8892a26e833e80391de5a9a07641e907e421901a40f9f224578b6e11986c628098b664499220e38d7a5aa874615b4a034778a0234d8d266298d7a90a4a0340691de0ec8baa2a7989e641838e39b8bd299d911206a8a020f998622e09e129644b6f5ec97fe50697d526ed6ee8d884022ea969e58a968a1f2846634da07685b907a41f908640f8fc64329dfe7c8915e8048ebe2db8b6639083be26e4e438d8968a2ea83d21d6a04e5a088aa26981122a5a13a25b4c335ec989e2efa08684b8bea62698a629288e606d8e4124ac5f217e96b1190c642352840210696ee24a8d2259a92e65a7a3625a283b24ef941924acb520cf8e7630c88565c591c2472939a82d8fca2e082fa46d8bea0ec8a2a4e38a4a81d80ce2cd88e6333892a4204d4b1e287a662d492310092e5190ceda95496ee9ac8b522ea841a1008bea19092e62928a862a48a965a4968a5a08cea2608d362cd8921350cd4a3504edb47e841a100960e4c796ee3b6a3624778baa2a787365cc97565fb974947ed6ee80391f926ecabe26e51fb100960d3b6c7a61cd4d2b22b9681190c8423a484d21de8b9296386426dba55236291fa5a79dd63b6a50a34a576397085c943dc8e629390f55a9d6a661787ca5ec57174d787ba4db570717c86024cf56ef10596ee105971652297065d894361ef878a39688520d5841a84ca09a8469bba0fc92922e281ee78494c252b8a322958b2e2f89cfd5d8d6ee97596e95c5c4165bb9f125c1571358a87be59a570b4db87be4cf570721a87255bbc4024fd4cbf2958cbd5bac41a4a456e70b594555a9c7be1ee97955a6c85634ca2ae008962d34cc85634c82062ca83f1591cb122c59f693c5cf1634f9fb5577dac67d79c5154cc06e19b8199534c51a623852152fc02a0cea1a551ac51a93e8521514cd8e0089f55452d14a31554332158fc9))) (q (q (ReplayFast.packedGroup 6 0x1b194d9080e3223ca840210682025a2476321a81061c647471d88ff51ced4c26e294ad1bfc7ba60f98b90fbc3a20fb42f707a897628b42032ee8b4204192e6594a52278496927e3968230f907d041c1de041820210684023a3420304182021068416100a32296792924b98f2a0bd439f31a8cd50c1c30623242f7975884a0d58b429ac8e7292fa08684ba2ae38781aa00881f648791c2499a5da492923e39e8e4632142032ee81060808356212a5d6106857681ea2ae8e991c247281f5080c74604184161008d628c8a5665a293f65a08a4a2a18f2a2ec870e5a490820ec8cea59085fa1e7820259a80fa5a8873a953969e3598d362d940fb35c80fa45d42035fd969e1ce96a28bd93b9041c1de2da82022ee8b42041886a0bd8bee3878f510bdc202106840296792e5080cbba2d0810621a841a10584022fb82024cf943658a8b8e3d442032ee8b422fb8f2a2fa8402106810621a82f60d58f52396a1328468852783839e0fc820237a42f7292969e4b9968a2ed87a67848a86420969233a8d3635e8b65080c8520d59e128468a320fc41070778b6a2f08b42041841610085762fb9f8e50d93f67df96127c48f2a53694b65308af252241072d08aaa2f0886a0d18ada041a3f67b28bea0e0a3a62529e8298797760eca362274861e19a41072b68b422f0892a041841a1008bea2fba05a4b9962a5908a4a3ca96a27dfa52278487da35d879e5a29692420887e3db93c5041c92a2b68b422f0a04a8249f123ca8bea1e1841a0418a924ea933e4db970a3b741071068b422fa8aaa08093aa499980249a961295981066f08d9e64986fe5be97663398d7a46e42031068b422fa9f120bd82fe2aa8202488936e48797b2584a5660419bc235d8d9e1bf96ca5d98ce646e42037c49812106878624a838e39e820221f907a7cc8eea2bd88fe3458bb22f448ff86e97e5080c3462a181fa47291c2010820223fa4be1ba9e0d421c3462128fc9360cd8246c4e9b2608e99420d69223996813c0c74e3c08ebd41fc4025a846531949fbd342cd0a81e4c6734d90ca7c889aa9498c65407d08e81d4eb713497613a6ca4e83a4e730bf88c92d9cde645991562d9917d0ebc3ae7774d0b0bd82fe07d4c3f1f49b892a3cd824c3a35d273caaa96f8d0926ec33e7cf83a23a191862a38b9a3a6899525dc43a10f85c5248d80a5de84665ae456f2738529077c1de15b8416178cf363ca94da812975115dc4165ba41df178857626e9812077879e10689224cf936e5c18edd248c9ba25d8b5215d81de1988402178a362248962a59a97ae5a28af22f096922a18be9248c97607785e215d89ba60489221e782e215b886a4778c3e2f09e128d8981224a887e41e907e7cc9dfe345875a626a1ba5f14d17627a1ba5f54c3f3678f526019d5d26ec97615d81de1e7866210685e221a89ba406936e1f1a28a4d7a07a081939a0ec91964c6497715d81de0b88662100841a10585e215b8aba4a483124fd948a477838e39e87c68a294c2248946e535a5d62f094367848d9e2838d8252b94b617bca562a49b6915dc1de1e7840210685e234585764b9933e7c48c3e4d7457707785e215d8d1659789222d4879e0b88662100a36225d85ee5eb49778df81aa7c491de8d8965e39c8bc27848eb625d987a30f97e525dcd729a98976392986d3add7d630f987139cd7fe30f9831345c5769ac89bb100841a4b9a3622d481de1e78662178856e2ea96ee5a785ef2f09e122fa8a865fc45770778402106841617898461b192ce53541df100841a10585e221a81de4d49642515a36240691de60b978660e87da15d98160e38e7a283457760b9f128df91ae60341df10685e215d89ba60481de4cf9706421936d077c5e226e981217b8bc23458b522fa840215ba3622a181de58a966a5a28af25a441df21a83b224a870e216a0ca8ab81de09f82828ec96a610da00926ecd1610685e239c936e1c3878a1f189ba4d74e7317b8bc23458b522fa8a4a10085e28d88a867848e7259a968a5a490825a04e7317b8bc27848d162d48bea2a1a36229285e239ca5d60ec87b63ad901e1e283c262997e2626501f178901e6298b6e61e501f1788d72407985e61b8e7a0ed501f2db97113add89e61c878a2db4d1717b8bc2100841a10585e215b92924fd948a4779e121e28e7a53094ae35c8a560ed94b62a48d163679d35345c7c6975946e26ecb6e0ec45ef100841a178856e2ea8d4a34585ee26e8d1615b8eb5249cb3629389253adc86a3d4a02a2e0975a82d49bb3458d4a100841a178856e2ea89ba17bd2e617b969d26ecd1610685e215b886a3d4a02a2e08bbe54b89ba4e593a64d78eb64db4d1735284021068416178856e2ea92924fd91de6184577100841a10585e23458bc21b18b522fa925e59785764b9a3627848a865a296825a49b8a1c3965115dd65e3a19f4a8df975606a933e5c1935e35d9182469901e15d84660ec525f2f0a6b24b9a3621c39e122a1968a59496625ac96811b1ce86) (ReplayFast.packedGroup 6 0x284cd722398b61265c14e02f835e9458b6a0c49a3e38d82d66d34783104937d06fc5ea988414f06f814d13ac75a13a41bf02f878290681be59da41a2d48bc23a7873602f9b322fa8a4a2658b6a4068baa62298da608937e0e3a28a0b8986681e81aa08198ce5b68d7217fa0f63f091520f48dee0588cce6328a8a631499790680be48d988a48b98da6088a2e30b41bf90680be59da41a2d48bc202f8bea284899606f8b6a2ea97c262298220e3a1ba2b882e246798ce3f191de84b83d24df816263241bf28489962d48bc22fa833e90680be8e997c2622838e86e919e3f18ae263391de1a3a12e4df98ca8308bb206f4ae386e91a643980be2bc98ca8d88a8a4df8d826314a132d48bc22fa8a4a812a41a02f8e867bd83a28df9f1206a924626597c26198d7646099624698b9a75190e625f8a1263349979068a211e0c9ba3d39f9e2d081660c496e66d441ff06d8995053c14e1e0941e58380be5cfa6b21c4882607f888e3fe414f053878128bc84a0cf9fda8e9908522cde664f8414f0538a2e22c8ae2182a5d61c48706059831238d94d65158e1a0b89b26522929209597391c1e07a0818022206a2ae7f687120d5860a2d0a30a4fb8fca85f9e2a8b5a30e1458ad214a85a23508e521c148b302f96762128af626e43eb29a83ea22c4a2f28b814d2b8c7124fd414f2b88c32182814e07fcc8607f96422c7965107fcb5214b833e38c928e2098b822e2839a08181fe2fa864e9088a4a6a88e3693d8c6660398165af87ea6074c670598baa319988239a8e1a3ae942261e4c678a2a60a3194c875a88b5214b833e38c928e2098b822e2839a08181fe193a4226a8816638da4f66138c6a319988531ace1a64e4c677439cee1b09c29280ca027c24c3302fa51668f8f5295c4c2f8a298652bacbb67be4ae31348ae22d48aea182880e8b8876e2fa8ab23079dce195802a00c801a0ce96de0e0828a066a0860474c1f1348c2230b8e063ad848e3648a261714c177738c392bac0be9ac96752b8c4d226e8b26203a2e21db93f68a58e09227df0e22747831e08a2e2b88aea1c48b6702f98212bac71202f98d628880be5f0988a1fc8aea94598d12bae1d25398aea60a91792bddfda95e4ae35158a2e26e93f67d18b820e694da5358bb6522943686e919e7c89efa5398e124fb816528bca2e1c49f1202f967528bdf124fd47831e08a2e2bd8ae12c7e28a59a4af72bd8b1e620980e2d48bb6617979686e919e4699f224399efa5069a2a61c835a821a12e4d7986e36098792c7caf62c7984a57b8bb639aa14246791a67c890e63af8b525e18d3660ba362821a12e4d4982636098392c7cb528a28b6662da28a2ed8b1e85081664678e1a4734b671ff97b12c7c35a4db97b217d8d7646091a6439915e5b88c312bdd886613993a2d48bb62bd816638698ba0e3862641987e26004af72ed835a4ea98ba600838e39b87e21dc9b0a41790624148e124398fce45e9eca50682c664583d2821a12e08a98fe33099252b8c782053c14e51b4a2f02f8a2e2b8964e596967e8a296352b8c85a2b8a0b528bc0be51e9446519a28a529478328b872290796a25a7965258a8bb639a8e4a1ff8eea4679f227bea6520d68af65a7965258a92e65a28e4a1e04af72d4a12e58a92e608596923678d765314aaf5ad81651e0cd3629a81621e04a2f02f967626e80be288a57e6359ef61ed80be2ed8e6a28b919e7c88ebe28ccd366324a2f39aa1423bb8d765e44a2302f98d926ec0be52749975b09671264c1625b5498720c84d289e9df61929dd651aa06907bc02207b96fd25dcbaa2ec990d24acd963b649031f48aad23fe0e69be8a29077c60e07748eb4f4a029106ca5210648cb0218985105cbae10548a35c1a65d226ca5e45b487f228899121ccb8e28847a731297411e7cb1e4ce478b3d08c151d8c04e21c473b1a8a48d1bfcbaa5cd45b702e85b51b1c0867e1457716682827f744eb22688e9106cf3a69f44173cc84e90edca4e0ed440310e9f350fbc13678843af2cea51d080db420ef9a89077e27a134863e47e85d1041d1160eb9ec208440bf0778b6a1d8a3223ca8d621058b4204180be08083ee7e38ada15d946e52d94da9598a861bf87390fbc20202f87628c88f2a35884022ee8b420418d4a10683ee0cf9ffe0c0838238aa4c28fd43ef04184168c88f2a02f820235294d651b948a52d8d261ee83ed106cd225a7966a5a28d260fbd19240783b1080c0be1d8a322100841a2d08aaa041886a967830615d91ca4d791c24b9936e2b6833e1e28f5250c97064cf861e931a07e0ec40bf100841610681061b1a59e0fb80be08043ef35886c62a1a566967a3223ca8a4a1008bba2aa886a3d483ee5a7968a5a48bb61e98d3626083b233a8c6617ea1991b1c7628c88402106886a15d92e62b6a00e3d4414f52294568a294d902fcb427e3a3223ca8d622ee8aaa3a191be0e88b9a1b19ef69ac833e8dfa3a60539d462658c1e30b8e622cb80be240a0b226e46c7)) (q (ReplayFast.packedGroup 5 0xdac0be6088e9e1cd8b522f080be0ff836a0f7cb6a0b882d22fa937e6329e122a198c65f898cd0dac0be2d48bc20b48bea292937e6329e12948836a5b698c66338cce2398d72260916696e8d2e8b797c10b4c0be8d8937d068c1060b48a8e2b381060f787120ff899661281660b893a6620a362068991263e91fe22b8a626488a866cfa6fa745499705983fe2658e6a4d4a362068982e2b19825265e1d23868b362ba917a7cc9fc24d781a261b43df04183de0d683fe4e943df0d681067628712358835a0ff83de26593524d78b5a4db43df39a8bb60e2935e0cc88027f0919e46a9f223f78ebe0f7933e34d81c24e58a764e64acf51582d20ff8ace0598e360c4a27e5354acf0d692912a3d84e04182d25368ace2a38e360598c6a64e93aa8d881a2059a27e9be9d264ef99152b3c3fe04149972ee8d622aa8b52203860a134876e3078c15227c35a0ff92990b4cb6602f8a223d498d639a8bb60e28bda02fa32268f8e362da8aea66082e2874917a46391122cd8fce80b98c60f48ace36882d117be3222da42d326798c9053cd7235a410705381060b48f4e7c7835e17b42d302f9822041814e02f96767a882d202f9ea27c48af6636899662247ef1fb92f603893791fbc0da03596d10b4c35e0c48bc20b480be2da8af64779e129758d9e288889e63387ee6314af702f8781265c0be477a5d696798ce5f08af2632489f35d8d725ef47ef9a98a566da8a926324107053810626547071ed85d6850904e9c24693468904644b45ef05983120b59b51041c10659081065a7835e2bd81060d68749041c70661287060d78bb617b890606787ee20781067f681667848b3a0b5984e89486911fbe0862ed8412613980e60b935239a8d364778ebe227983917bcbb61c1835e2cf9f1210487ee05983122ce82d661386927869826477a5d660e8d9e5fea65a17b4b3f1c1984e39a84121fb81662a78b3a609980e4d491de60e88e635ca1251fbc35a4d447071fb8b3d084c4124e941072079fda9109e120d59ef20fc9f121c182120419e763948c392d8c4d223d4b3f0b4835e1049eaa2079f1264e8b3e0c493a662d91de975992236797fe35c8fa52cfc35a4e94b1f4d8a28a4dc4ae339a8ae11fbc4121fb819e2cf976e874931e0d681651fbcbb60d79eaa2079f127f6a2ae2c78e6a0eb81660d687064fb936e4cf8e121fba2c92c7c35e2a38af7059831238da27d2b8ce6e62e4a8f0d693a9284ca562cf8e4a2844a2f1fc8a8d) (ReplayFast.packedGroup 2 0x2ab9b5251087f6744881a58083fe4a095f2892944a2bc944d227cf4e906945e2278aad0f7c36a3d3a41a2f0880a8ff9f727448d467c78aae38e945e380880689e94250dae41a1c842d32888bc202f89ba2d4836a0ff98220f78bc202f82d24df988a6329e1294898c663391767eb998d))))) (ReplayFast.packedGroup 1 0xf7ccce73542d33929182413a005068c1060688e9e1cd82d23d3a41a2f0836a0f7889e7c78312))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,10505161318092839),(3,7154040715702963204),(7,13838564274833),(8,105667),(11,13423693340815),(14,12393173556875),(15,5911824444034404872),(30,4259152724738773637),(36,28507736741),(47,33309),(50,3572702457211719815),(61,9293627408785417),(62,1182883114010994315824),(63,3500503712831706249),(64,14595554095751),(65,8949217211989021),(70,7047339143139972),(73,26883465353),(74,12806297577109),(80,14039614823044),(83,22969371630094),(84,8811239545853579),(85,27702433451),(86,66975412),(89,55673428),(95,3500891359399975558),(98,2253931361294928862761),(101,11841933744778),(103,88136),(104,8949217211988504),(105,25682597543),(110,9024756330103471),(111,5444222898795205134),(116,6838846670840452),(117,3500961728144154244),(118,3735817411837107844),(119,1125715986425781528380561),(121,27836097159),(123,17480965242513),(125,3500961729889246852),(126,27824827531),(127,1182883747260700057105),(128,8172963624941597),(132,17336668011033),(133,14179607584911),(134,7754883076798092),(135,7365512199476358),(171,14816060118673427),(172,16383071575697),(173,12803069782666),(175,2310319543990651966),(176,12252776573075),(180,4512334395232799),(185,4973807084423358980),(186,203411527983025379720301572),(189,1040916718497013652340369),(193,14872049183365),(196,28501422229),(197,14592728181383),(199,5677776619786741772),(210,41756302),(211,12599998097555),(214,55935633),(218,34007772340),(231,8213793760979656),(235,2310249450925222425),(236,40),(237,2201632750865519133),(238,1996074709655455343236),(247,4619860904578932777),(250,310076303415921741281632780),(251,1838984329988415503),(256,13081173905055),(261,4477015813292604),(262,4403485701594638),(272,25953132195),(273,20073077033476),(274,39209685029),(275,20079522630148),(277,586227255525830418658317474),(279,23801450149),(280,30648912516),(283,10351840516657191),(284,10351220965264902),(285,10351222039006729),(286,10351222040579590),(288,24473325190),(289,30917876903),(290,30915776134),(291,8671190059674791),(292,15829952974473),(304,20486200776202),(305,20493318779947),(306,20492643227146),(307,10492234943714826),(312,8812267649719962),(313,13285986214455),(314,421175749938619684512678291466),(315,6556824359488132),(316,16105367754378),(332,4185544325091578406),(347,3772235646164617356),(348,5443132182320927758),(349,16452052925583),(365,50155151),(367,61197477),(370,4294124750164023974),(373,25954172462),(376,34125152792),(379,67151901),(388,3826349694823768708),(390,311990287556227868658692),(398,33887211220),(400,2995972835911688),(403,12806297577106),(404,4620673727438872226),(405,16654588274322),(406,16655125145234),(407,27295046827),(409,16791486146613),(410,3176386033330704925),(411,26881365641),(412,3717098084220822031),(413,31333124745),(414,13288004476589),(419,66428617),(420,13484349277884950),(425,32931145365),(429,3970782161138707109),(433,31327619725),(434,17551571906207),(435,10915891057026070),(439,17626193819295),(445,26881104521),(446,16655796233879),(447,23376048437785),(448,66429121),(449,913181264054587588629017),(455,4259152931316128401),(460,8316592448919611),(461,88188),(462,33887184549),(464,1126334332071501910554),(465,10317556894713932),(466,10877012556313),(468,13213483679261),(469,577126495305366597022732),(470,23376050819604),(471,7755020111804075),(472,39219120649),(475,25550480554),(476,5660817893913029149),(480,13213483678233),(481,25011716669),(482,66976494),(487,60378775),(489,11406963394220548),(496,20418149916),(507,7050087901442569),(520,20493313527306),(531,2356471999337510821538),(537,8949980942916654),(540,17548074106521),(543,4294759441364491396),(546,2310318856791941137),(550,4510757074525713),(552,25815490609),(553,17411173078170),(556,469962195697757664014044292),(557,9330740770671108),(558,11406619797654020),(559,22276404709925),(560,524607676662008246438916),(562,14388849351306),(563,15696548434117),(564,14595962014340),(565,15695473642116),(566,15696547383940),(567,15696548432516),(570,17613566848142),(572,15902437633689),(573,7259960828305030),(574,27836898471),(575,7473132551356057),(576,13449173369913911),(584,3357094071358744615),(585,2996110820121608),(586,2347050256713058193582),(588,8671395410446998),(589,3970570573867480747),(590,8671395412546198),(593,16040147130565),(595,32132126375),(597,61190865),(601,605636263304514061754385),(603,15970888681608),(604,3898195767496872068),(605,28507683357),(606,6838846670838916),(609,612804401725381185166465698),(611,8812479994763946),(612,3681697098798211597),(616,6766277557256221),(619,2365587142040608627797),(620,4618592344663427101),(623,16245362612881),(627,4547982267906365594),(633,8318658068973723),(635,16245767637132),(636,4258871249770730636),(638,201515),(640,605636478808724117155354),(642,11759150178276422),(643,605636478808724117937690),(644,2310319818867502617),(645,11759150042456590),(647,17486880018094),(650,21380802696),(651,1182883747260702946863),(652,14044575881792),(653,4293417954743442986),(665,11757019470249489),(668,14252499099295),(680,13484212781605917),(681,2309507692091432465),(683,1210884657609004249279005),(684,28367743155),(688,996765215220675970566755396),(689,2310249450929689117),(690,11970670340647444),(692,1192069394149650388568204),(693,15147331848340),(694,34013014681),(695,16796599290004),(696,34140125819),(697,6903179861900956168),(700,2310316863657893405),(702,13449243308645447),(704,1805126879781321694526990),(705,832476018731502141739542),(710,27418237575),(711,610178654503883294654085648),(712,17551298748049),(713,13976006909613),(721,16452051345033),(727,2180396942353668053636),(728,3717557481992429190),(730,55617565),(731,1182881740580977405481),(732,34417513105),(739,17548070171281),(741,310076432543201798257392154),(756,7444245411029359130),(767,26737658318351),(769,310076322151425337835151374),(771,66976464),(774,7225258171257989),(777,4256613390003505724),(783,2310316863661572663),(789,12815647305127461),(800,17205013863071),(809,33212956297),(810,16042699105430),(815,22962927590943),(822,16798209906888),(823,31332602023),(825,119496),(826,26885018142),(830,12815647311435819),(834,1968079487948692468373),(835,203559),(838,195407),(841,26130198594107),(842,7047743523818014),(844,34279874207),(846,16868813678772),(848,4367838968524921506),(853,26267918565935),(854,16317171196587),(855,600886461070150986662946),(856,109264),(859,17551030304401),(863,4405617082800713),(864,11760318273576465),(866,34286171823),(869,34154072750),(871,34154060974),(872,67214025),(875,16248989605436),(883,16386971770940),(884,34416467657),(893,30916562575),(894,17618136293023),(895,1040916718497220746886793),(899,14539958832373279),(907,17350253717708),(909,33887201460),(911,4547982267501351092),(912,34414105230),(919,6768205724679711),(925,17546996429457),(930,17556413734078),(934,22962928652814),(936,3284965694113609268),(940,1201717041194788030336662),(941,2199312554334330379949),(944,17626476148399),(947,34426185964),(948,66976500),(953,22550610727449),(956,2219781777530381),(957,9024617007642290),(958,605636478632801317969425),(959,13769846890633),(960,63240340393445830122564773761010906125),(962,20438914697),(964,13763663172230),(965,1211282345517047767194274),(968,21246320680),(969,7261060742585993),(981,7009925527627107332),(982,7081983121665035268),(983,17281662946454),(984,62771940),(985,7298155903778819076),(986,4584082115216623756),(990,203529),(991,207625),(992,34283291289),(994,201485),(996,207629),(997,199439),(1000,207631),(1002,10915891057019926),(1003,203541),(1005,88193),(1006,8172963624942109),(1007,219929),(1009,213789),(1011,219933),(1012,221981),(1016,207649),(1018,201509),(1019,203557),(1022,34409627289),(1024,51734693),(1026,199467),(1027,199463),(1032,221999),(1036,1885177330382583133214),(1037,1071571583011992658964),(1038,1071499419315082643476),(1039,211767),(1041,215863),(1043,196407),(1045,55937205),(1046,8949360850665000),(1053,208769),(1058,4439965969907002511),(1060,20080732949013),(1062,201541),(1063,203589),(1064,207685),(1065,14389802781321),(1067,189263),(1068,1182540840989068910600),(1069,285798432680011037745099286),(1070,219977),(1071,7732335187937758230),(1072,3825179865969351708),(1075,11584469301502000),(1076,217933),(1077,6633809821015760937),(1078,211791),(1081,217935),(1082,7262022815260301),(1085,3665026476184084),(1086,56729803),(1088,25953123982),(1090,7444104811786046486),(1091,7516303143849202714),(1092,7444245549811274778),(1094,208745),(1095,8174891275718697),(1096,20492642438671),(1097,12806296000167),(1098,25809665553),(1099,10915890115400214),(1100,34132786201),(1101,22280833894933),(1102,2255172312243716),(1103,8915758775884433),(1104,1016519721563463126084),(1106,10317556886820389),(1107,4405616276966468),(1110,4439754863674731657),(1111,217969),(1112,67218128),(1114,8670227165942407),(1116,5005534751367688),(1120,26268053302831),(1122,4257989987711933061),(1126,66945719),(1133,13833189533829),(1134,4295601049061874729),(1140,22962927590929),(1141,12390749988904),(1142,4186670920545378345),(1143,54345361),(1149,33856749096),(1150,917867135022908597412495),(1151,2310316863661567519),(1152,7259957204163209),(1154,6202225922679304),(1157,9022070767325328),(1158,32662178436),(1168,33862776849),(1169,17693038444175),(1171,62738063),(1172,2365442813545666369577),(1173,4545198019899832856),(1174,4258624337328019593),(1176,32124522121),(1181,4258623237823744667),(1182,34007774879),(1193,1533938089839831048),(1202,17419646114477),(1214,31317642895),(1220,605617491527142007141914),(1221,23391656985),(1222,13449243297348667),(1224,605635974511324186832409),(1225,5232362016805),(1238,17418830575277),(1245,2346092744527199895056),(1249,3681984076846471689),(1250,3736558609911311),(1272,3429327725530789010),(1273,14504772185923632),(1276,28361698446),(1280,34155126446),(1282,6132957785691273),(1283,16936319165078),(1284,17626196957851),(1286,13378874284209693),(1300,8988677133917858),(1306,8636413163690666),(1311,1959036858785806447640),(1312,17205419666067),(1313,25105),(1318,1425850946901786138),(1320,8985302721378841),(1322,3699789372880132742),(1324,4477015540133405),(1326,4584082257763996334),(1327,2273100447006618366611),(1331,8953282973242030),(1332,8319547656460970),(1342,17626462252724),(1347,7614278859041929),(1354,4544635778404884),(1356,14045654620809),(1357,4512200185372177),(1360,2309648360585321998),(1361,4566277651749479556),(1369,8386755707362986),(1373,27296102066),(1374,28501420683),(1375,34426684087),(1384,4545197467434758672),(1399,4293630996130062383),(1402,1718795144460206357013),(1403,3357094071376838196),(1404,34010923665),(1406,25005931035),(1407,9291426235685385),(1409,3811454284453059009050),(1410,64309897),(1413,66684561),(1414,8877338803583513),(1416,12389944682525),(1419,3501490389229839492),(1420,3825607230377703957),(1422,4511354648022570650),(1423,28501420679),(1425,17626468547743),(1426,17419637986458),(1429,8949636802314815),(1435,2142998696932736520716),(1436,22962928639502),(1438,4185190698959786508),(1446,17546997218948),(1450,14680278366460442),(1457,31318429318),(1459,14250881662618),(1463,6345304868198532),(1464,6633775671463403537),(1469,6204360810893957),(1471,34142510222),(1477,3717134510257938052),(1478,22280832846357),(1480,11978432912009),(1481,28103220877),(1482,62750375),(1483,14664681465993),(1489,24200683572),(1491,2002452160196910598),(1492,34157429313),(1495,2365586928871181183017),(1500,5316995104567464966),(1504,17209580414122),(1507,524930602805904386298886),(1511,4758337853920645636),(1512,129708),(1513,14592733411957),(1514,20218437193225),(1517,16315023723145),(1518,20217631886863),(1522,3909869935271945),(1523,20487408735754),(1526,119369),(1527,50409527),(1530,14596634151561),(1531,2290824721524353565),(1533,1182847085213703763504),(1537,8954175513229423),(1557,4619860081033377833),(1571,31320001165),(1572,8950049647425088),(1617,2254868677379136496693),(1618,2959578416509118990),(1623,17620828235917),(1635,13449243297347103),(1640,3175539957498389006),(1647,9024613790093509),(1653,31326309001),(1682,67215513),(1683,26267918593134),(1727,5388629661773728772),(1729,8174064213741621),(1740,17411172293279),(1755,49903267),(1762,2310316863661571127),(1770,3428939450392531495),(1774,34426678943),(1821,11978433175173),(1852,1996002546301737705101),(1853,34291932831),(1854,4402422449830132796),(1884,2365369278208000687145),(1889,1121344505137535272394820),(1899,9023998812868724),(1901,32139233480),(1905,14038809516682),(1906,20079519484420),(1907,16654588274325),(1909,4566173758381447842),(1912,17626474052795),(1913,27836125838),(1914,16383207117454),(1915,31998186126),(1917,8914727983733402),(1918,17551302426254),(1919,213845),(1920,4584082121400360090),(1921,16454879108267),(1922,14252498312849),(1923,33073499286),(1924,57774737),(1926,8881054492453392),(1931,923708835992394799626),(1932,28506688165),(1933,27432946341),(1935,9058839049895598),(1937,8670227165945479),(1938,61196455),(1939,8283473964521114),(1941,10383794401464336),(1945,6838640511356036),(1946,52260007),(1947,64344806),(1948,33885115084),(1950,9432782736202244),(1952,7614281278381223),(1955,124649),(1956,7085755747341444),(1957,25682074768),(1958,13219821592719),(1959,25682059407),(1961,12389946041485),(1963,151333),(1965,32931145362),(1966,153381),(1971,13378874294433309),(1972,31329689737),(1973,31319215759),(1974,40026002959),(1977,34276210359),(1978,17486885510315),(1979,5316783586016496644),(1981,25550470809),(1986,26268053304887),(1988,49114783),(1989,8670227180917398),(1990,960764735757178124825),(1991,66431681),(1992,213885),(1996,211839),(1998,6836921315431556),(1999,21380014731),(2004,2996110820129305),(2006,16797136956052),(2008,31870799048),(2009,34289608370),(2012,17626207205563),(2013,34426185915),(2014,13484350219510806),(2015,56728209),(2016,25953123990),(2019,66976472),(2021,8315621367390780),(2022,8317829115598908),(2023,66433217),(2024,66945695),(2025,9024756325629594),(2027,196431),(2028,2364791479351119980552),(2029,8989020060222626),(2030,7444104398663094806),(2032,13449243309403679),(2033,213819),(2034,4472477100292630),(2037,9024756726193319),(2039,8423450695245967),(2040,29712021170),(2041,34291942078),(2045,13081841052814),(2046,13414050599303216),(2048,196399),(2049,10915271640109599),(2051,34274623129),(2054,23932512403),(2057,10465396724358),(2058,67221657),(2059,219989),(2060,14252096446097),(2061,26749511816),(2063,5912387944550011462),(2066,67238553),(2070,66976409),(2071,23123212825),(2072,13833995626641),(2073,215881),(2074,34021169307),(2078,24607800974),(2079,3176378873998761513),(2080,31729752772),(2081,105161),(2083,195405),(2084,34291936927),(2085,33887212244),(2086,34283548319),(2087,25144671889),(2089,5984586550283639364),(2090,8177645567419016),(2091,67221705),(2093,25543128217),(2094,20080190573060),(2096,14664681465988),(2101,6836922120737924),(2103,12526286289433),(2105,14595962014345),(2107,14252096430734),(2113,13449243309436014),(2114,67235548),(2115,1425850945823847446),(2116,17626476149947),(2118,34288004767),(2122,3429327725530789013),(2123,56729293),(2124,34273574554),(2127,17349171307179),(2128,13449243309407287),(2131,22967089928777),(2132,16864778488452),(2133,16864778488461),(2134,8318658068952716),(2135,14595962014349),(2136,33191962760),(2138,16454879106703),(2140,16383207118025),(2145,1182883853432964804127),(2146,8595174071757341),(2147,2328115149145671756317),(2148,33886689996),(2149,2310249450928630301),(2151,6633809683578380335),(2156,22347265362436),(2157,31320526469),(2158,26268053304879),(2161,3681987731756766340),(2162,16103756617357),(2163,6849983777409644604),(2165,34426180325),(2166,3500820990655270020),(2167,12388846811673),(2169,24469058071),(2170,12390752133172),(2171,20486200776207),(2173,28360124552),(2175,12527379213848),(2176,7332597994431112),(2177,4620072972898303023),(2178,34409627278),(2179,10310947318273028),(2182,3429007132901272095),(2185,13378874284210235),(2186,67213969),(2187,9023162071175197),(2188,67211921),(2194,34417516177),(2195,6415942033910326),(2197,17338547059225),(2198,13080230442129),(2203,12390725859865),(2206,13081846046381),(2208,11759150178277902),(2209,14038137640073),(2212,17626208770733),(2213,25953123987),(2216,6556824353924638),(2218,25953919105),(2219,49888915),(2220,16654588274309),(2222,25550470798),(2223,8847524773337796),(2225,7259957204163206),(2231,8316385888651409),(2232,29712021162),(2234,4620671115022919859),(2236,17350253701299),(2239,14962169023078448),(2240,16454885153966),(2241,16455281774766),(2244,2364610489349119434269),(2246,27417975433),(2248,131285),(2249,14592727393421),(2250,2254473557982238286980),(2256,28494080647),(2257,12802238987805),(2258,13764335571590),(2259,16447354001037),(2261,17349448419532),(2262,16860746704530),(2264,53818001),(2265,13286388872337),(2266,20079519484429),(2268,7258857692533897),(2270,7258857692535430),(2272,8950045889560593),(2273,10351839440555526),(2274,20218434833935),(2276,2346201817042747686455),(2277,10351839440555529),(2278,4866107376249082886),(2279,9430856979715076),(2280,6768202503454263),(2281,15146913442949),(2282,24473325193),(2283,30915776137),(2284,24473325199),(2285,32125836455),(2287,31320526473),(2288,8385998717784711),(2289,31320526470),(2290,8212340430670980),(2291,32125832838),(2292,23795670665),(2293,5280754788997532676),(2294,31320530087),(2295,31322889383),(2296,11496591528580),(2298,8951012521705519),(2300,4131889198145559180),(2301,55937172),(2303,17626205108411),(2304,25146241683),(2305,64072388),(2306,25140472974),(2309,17556279490229),(2310,66421401),(2311,25953123993),(2316,62496461),(2317,17553048821393),(2318,8949346196026908),(2319,27967176334),(2320,57777865),(2321,1182577011623223661641),(2322,17556665624210),(2323,22279223282185),(2324,1182384384219665763208324),(2325,34291942075),(2326,12531150966405),(2328,34291942063),(2330,17350255012005),(2331,13766347526788),(2332,34283291323),(2333,17626474054331),(2335,17626478008540),(2336,32930613892),(2337,1876493417822040596),(2338,7332597994431116),(2341,10464725373572),(2343,33885114060),(2344,17349178923208),(2346,17556546614959),(2347,7367228305771652),(2348,8353908739891885),(2349,32528492181),(2350,17557485631681),(2353,14871640497319),(2356,6132957785692806),(2357,61186697),(2358,64309909),(2359,59853461),(2360,14940098106510),(2362,4186672286592703049),(2363,8213655783575702),(2364,1201809653428906928729238),(2365,7614279932783750),(2367,8423313521318024),(2369,16383071298190),(2370,2356526148842069253794),(2371,8989220301003943),(2376,55942801),(2379,498976313784963450101896326),(2380,27835861128),(2385,1996074709655453241476),(2386,16315023724741),(2387,34288006839),(2389,17557075357359),(2392,57778329),(2393,55939729),(2395,17551302418065),(2399,17488623796377),(2400,3970782161124006538),(2401,12875151531693),(2402,20075361880580),(2403,17548612034221),(2404,27432899148),(2405,6344545321684100),(2407,55941777),(2408,6591526751773324),(2409,17488622747793),(2412,10066998415078414),(2413,14588969297037),(2415,16317309628629),(2419,34291938991),(2420,34013014676),(2421,24607800977),(2423,3429327243553874574),(2425,7261191864614940),(2430,3609083580868796457),(2433,8316385888641676),(2435,8670227166728839),(2437,34414080657),(2438,10351221367918095),(2439,64309892),(2441,66955969),(2442,9293627406424585),(2443,14539958832373262),(2444,7332460547608709),(2445,31320001156),(2446,31320001161),(2447,2364611826561819893289),(2448,3428939582056190502),(2449,13763250246160),(2450,4547840425527167116),(2451,6202088480580111),(2452,8881054496123422),(2453,11795569483216944),(2454,14180417068596),(2459,24472538767),(2462,4511354095039243930),(2464,17486880005263),(2465,13449173369910831),(2473,3876132708717076),(2475,17626196965037),(2476,25144671897),(2479,11406962991569417),(2480,25817066121),(2481,20304695940),(2482,16797136160921),(2483,7009926146103710212),(2484,7614282080267398),(2488,66400897),(2497,14038809517709),(2498,10915890115400217),(2499,67213977),(2500,56729729)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27397,get4 s27397 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27397 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x319cc664884edf2458ee9328c22e3b74b6f2cda03d0e5cf362db42af0e582ad2e8ca4e2e8423f08f91ad16cc5b23284e730118e71234c5a22344e3f2ee8e3d03eca5203e4b6f1f18b6d50ccab652f52773ce97f52a9ca6e2a94ef359e966d143c50e49d4e971598ef107dc20600881f5138ce9613853ff17f93fd06fe00206f542b8ec84820d49ff515cc1b615c5427467a68518bc7ea1fc94290abc62e0ab54235679f1253f54071f995992e5c38e39b8bb62e542ef3eb82ed4fbca9e2e9910d4c4cbae4c453db7e8874b4f6874a4fd53db0ff93c70fe9291442d37a59d4bdb53f92be10395ad2e8c8ae2e893c50c9cbda57693d657495ba2a78ba22ce832622b9109374c85637496462fb511339b838e44453cb4f68e8e03793c930ecf2e30e49a302f89a1442c9822398a4e44290c626a4c3f3cd8c3d4f6c35e0358e8d4f4cf2e63f53cf64e98fa61297ee64845e3178949d4f1c8e6450539738693954efc3d630753bb6368f2e63553b757880be63553b35358f2e536539b4e6969d397d656397539b3cb96a14e5cf2e613538f33399b11d3ce7a1d3538310294fd1e0c782527537b0fe949d4add37a02f92b54cec3fa5a84d17345968937fcb422ee8dfd4b1d2c61019505495d61a4954a230e48a214c8cbd64c8533794c98cd433ccce4338ee5490d2424e94c6b4af8c6a53f530f4c392bd495d2564f64b5b2d692ce104930f10194fd4b3d2be4b0c3fa4b947f7579959e1fd94fd2d6cb5a4f552bb0ff969d28bce7a28b52b34aca64e66852b3098824209599854a9c0e24a94e5f397a39261a528b4e0922348892e1397ce5e4a2529f57995ca56e95d2335a6a52a6e2ae58b43070c18a994a3ca9298c528b8e8964d4a0c2c60fa499f2f5899d49be3621f0520302f92024af526b52b94ca5309436499cd7a35f4d175a48d168294c671f78c65497e08e26a4c3b34d8c39492c1f22a18a3d48fc0be21a9e1230c52231fd9369487d6760fe95ad482c3fe59d520310394fd290c0be4af841e4f54a3f28f8a4143ec4125274a3f28f8b0e43e51cf8fa97c146fd1be03580de52b51bf4e380e24a451b356e80e24f551af026974d46ac91e8f5876111cde5611c5197006807e6514f6f1bb8f6d1e9c0521e9518702f92f5097c26e480424b092825e461519301d8461092c24a69051876b18232724424b69c824a6a1464f006864d097c25e08b9ad53c5cd463c5517f02b83721c4837e93d453b8eca3b614e517732d85a67ba453b14e95dd417d05e6e999f212d9c9545cc95e01da46d23cc07602b817623c811d065c146140819528dd20a28d82366b1516f39fa291328cca22899e0545ad33602f92a902ac0aa45a51677b4a6c632a49e72e089e5419c09e419512b1aaa6c1432d0ca690823666551172e0a159437cc7276d4dcb36c8dca75448f71549c650c5cc0a0c548d302e88f5233c8d223380123028489432c22a09399a5249d91263e992e2499921423d52655b846656449370aa800d055cca27ba41530558936054508731c8f61420c5028d343170c5848941fd09e5c6497325c8b561c8417b246979d05dc0768f8400705d800605e507b08380b6791506701180ed418cc7279240b702d820d002d00a0024a37098917114eca3614e85366b74f3302b806e0a28f31417d05e67084ba6f2505f12c84ae681426b09a9d31414c5468e15033167a3dd3c9c06e0a1a6c520bc2921668a2615da682187882e3c9501b1618d1e406501f026823e073501b13ea1c93f7ccae15ea3ad3b6c0a63b64fcb0dda3493f0c0ae3c04fa7013a20e1d84f6f1bc8b2d3cce6c6047893e256a6d13c0c06e0a2a3c93bbc49e2ffcbfe3f984493bac2522699e2d3b7c12e5ee80a25dc4edb09f811d3aed55e57181c253d4e8f4a893b6036951539cc12e0898169396cabe6d44b072cd8b05394ca2685a4e33118851938ad55e5588a4e5564e1f07a88568824e0b97995b137acdea90e95a61f4958537ad59a56c87ea5624dd32e08b7e2159fa51f2cdd21f295521ee954d374d59a55587e256247cb1ef87ca5614d6b29a8a624ad4d4b2d38dd1330ccc235c8d7655848eb0cf88e934ad28a52580de50141b357395c229395d506bc1ae06c9561348c82a2244d175a28d2a5a54d1340c9665335cd725744cc355c8d7a575465f344865e054c15213c4c873869d6131ac4064f54c671f192dd30ecbae8734c3330c94f24a7841e4ec4c3344a92b2102926d30bcc1634d8c1f4b0950210193d9305d3ce53d84064ae4b671979e4d2d6d2922cfc3fe4fd4afb0ff93f92bdc0be63298c67d498cd2badb8a6334acf7c498652a8c38e2ed9f0a1fa919e3f19fc67c88f020f44a8f2b19749265c98235c8a522654a2339e96aa467998d0facbb634d81620fa499f0b58a9e0e38bb6889917a46391123f3a02e0f4899e1bf49bb7c287ea2a849972f5910e437919e2be8a09207c81e22449870fe87490aec3fa59d41a30aea325041c1060fe81a1227c60e20ca5de11f8985) (ReplayFast.packedGroup 6 0x82b8b4e8a180222df9fe28b88bf65209eb61a584de84fa4d65fa8c8e06b80b24e693b20fe850710192bd02ccd9e26b80b233089b24eb8e5906bdfb6844410300b8716040869a1aa9fe21db84da06b832e030911e3c840c3121848279a8cba8d080c2783432f339a086771a64906bc6aa1c58efe01ca0862d38116273a341040c02e1c58f2206b88923d28f2a00b8716040a3b20cb86961db85024ac92ce4a4432f12184820309e6a32e9e0e18e86ba188874a27892be53f93be4b184064f0410300b88923d28f2a1c58101082d2c24a441af00b87162248f4a3c8a3aa3ca8103040832e050c4122cf410304093c64bb92d24b692ea4139271040c9c2278402f1c88b5215d803200b888e0eca32280a9a4a9c3816638d8b762de9fe28b8a4c613ea13e13d81020db837658fa4b649f940e082940246e81424e6818a43283fe5609dae36a8db21a09bed050ce3651e98564949d725d78eae99483fe0f6908e6af410338d9a4a2d4810280d83820d0833a08286567a3940246e8a46050939a06281ae996414361592525d78eae601410338d940a93597ea040939a06287663c4865650085060ff814276b47674e68e3635294ba06b85070ff958106bc3fe06b9dae6528ea6578418b38d9e1a4d7818a4cf410338d80b2786a6520ff810256081436c18e1a33395bd040c3fe35294ba06b89ae6bd8da66bc40b37139b866be9d823a59aa900bc0321c885762248f2a141810202c802e58f848227d9dc64ac856e7868e362ca876a04187aa5a79342062936100bc02e0ec40b31c8850604085762d483760dc802e02c410300c8b520508bba27340b32248f2a15b905a00ca286502816638d96be1d9900201d846273e8c12365810277b8f12047865602c9576291476738d905a14a824a864a49e5ed8ab63c48e6273e9f16040cb9a5429526547953654640330ea803100bc5061c88b52040a1f6931802e0508bba358a3f62b486c6447402f1c88b5204083820d089f687da4c614188923ca857600b92b21d9402f1c88b520e0833a0d0a1f6931802e6db8776339911e140808222c49f700e82091ddc7222d483820d0a1f6931a036934877602089711ddce364479e727a38b5e465808694c8d9e1da8a360cb87765e18d7617983c26c8477761098525e2953660d476b38d9e1a4b5932a0629349040c5060408d625cb894a8fd41031c883728ea85062248f2a15d8b5238d810219b95322b58f120928076118a5963028c1202c8e62195a60e3d78b8a1dd424b14a86668648655040c7220dca3aa1418576224802e3ca9b6e04091b679980328a180425b78ab60b0876a27d940a2f78766092832e38d83c60f083fe9949a592e6c7aa4ae476738d9e1a2ca81061d983c26964b2b27093a927de44258e403300c93e1141c5060ec456f4a893021a992f1141e0863398bbe1c88b5284b8576141836e0dd856e44784861209e6a32e9e0e58f456f1c894669378c0a3048e6250c45071c88b522ef8bea2ca8506050856e8fd45072ca87222d4a12e08588928218ce63ca8576141a1f64aca4c63bc93aa1d989c351a92ad1d9c3c6041450738d87222d48bbe2faa0862248f2a8ea8ad614196f65b745071d99576199900214189f51d9c76a1d98ab22e689c214a8076047846200a8c121954b2b1c88b5215d802e6db81920608b2a7ce83812cac7222d48bbe2faa08606088ca8fd8e3627689c606488923caa3aa047802a2b58b2a1db851a48686552cac502199876a1d9a6792b5cb2a5e18ad66034b2b339803515dcb523a48f4a91ca1122248f1e6928b7a7f8a2e22ca8e56912927e15d838200a801a7819de6047527f381a4b544bc4861208c2200a86552d2d2864a6927e1ff8b4a44b418b1fe818951ad2aa17a93fd4b1c3322009f7a7f0504f9c287fe2d2d04e85046930cc86927f046a71ea81050cbd4fe5638ad655a4037594962a33a92c5005c03600541432d286a60504017009801600c832d4f7cb1a8f3a52d116c1e2075817e116a5a14b1c46617a9c462239c11380c5ea17f932d2b5c7fa119a641278d2c64f749cf9608ad11a9d002936a4822b5801a8d69fe1050cb4a400a6ca2b79fe20bf921a773408f2d284d28b8876e02386a6380a35a91a946a2b583a614589e2273408f8b88b4a9b29f5a400808e84a8516050851900bc02e5bf53f35af8cce609414327881410cbdb6e91442af0cb82ad3c4c02a3c4403f037803d06fc1be46042fb1e49821032c1128188b560cf9f3e0be82f21c393f20324b5f2d78529032c0427a480c9209c8262a654971199c294d3c07696542033ee82012c7cb1e4d5879a4d34b1f1ea8b1d51ede1a38d975d4fce3b24fca4c5519e4da400808a8ca53af0f083c66974b1f2c793ad4f8c4da4f8545f1ffa205516d4421e69459513c7fe1f89491512c0be622879a4ed42af0b382ad511c3c21d653ff11987fe702511344493a9488d4da1fa946d14ed12614e51af17d93fd444d36e7c2935d15cc5f615c4eeb2ed9111)) (q (ReplayFast.packedGroup 6 0x78845a075817e981a5a28d5934e4a34027004880e134a2e20d6876e18287222ac8b528d880262fa827698196de864a2b1008c02e008924100be41e00b4023008801218284d2110880e00c9f1290783a24408722138a2965b381f64628c1a9278d923ad403300b801220384d21db860a00c870a55986e21b685c600e8036023930e030a1e9023c2024f540372aa8b423588a2641e4033004880e18288923ca802e00884d21db862200c913226194fe4b1958d00cc80e18288923ca84d21db86224fd94da4b1946d00bc01220384d21dba2e218287161c48b5200c8ab22fa808e009802e84b8a263ad85ca302a49e9168e3100bc20e02da37258f8381009c7121c585d21718cb645fa3ce123963e8584023004880e134a2e218284427e88e923d28d8a06e9ee63e0a1123c780161c880223938d8651484564f7a3f1004c3b20049f820d48b1644088127c4942a7e8a41e009888e1858bee2fda2e29a084f62d88a7e0498ce646e80364c58d7600b40374ec94da50d945e51b40270049f820d48b1644081aa8a588126db9f1250a9fa2907872200980360d691de07b817e7df81d2114852a79c911e033810a249403700980129079241009c0129079f1220488921c88f2a7e083522c5a2966db942a4409fa2009803647781ee05f9f7e074845214a9e72447827e0428072476866a38a81b2413958d00dc0260049f1220488923ca80364c5904e837958d00dc0260049fa200bd3aa10495e5009c0129079f1220487227e083522c5a2966db942a7e880260d691de07b817e7df81d2114852a79c911e52d810a49a4027009801220488923ca9f820c89f1250a9fa29078b4a46b94364ff946d009c0127e8a41e53640130ec8036004861602c835a0598026202870a00ba2560d780c289b402f38d95e20d7831257994fe560956a0b68e1a2019b59009c0120d6816600d861602c802689582d62ce8a9e4ce8bd60fea1e6594962a392a70a41390424128f2a77f8fbe42fa2321bf83662429681009d5e25798026563802e55a4037004835a18580b204080361c287125358203030945500dc01218580b20d682024fd87160078b5238da65233a8ce64e699769318035080c01218580b2040835a05982020878716535421f1858722007a36233997fe64498fa4f38cce17a8a622a19cc5080c01218580b2040835a05982021c594da51b94364ec8691080c61602c835a1c88e360078b5233981ae613980e00b978506bc7aa386a18a65a9ca2752837693184a612e99e9040c1021c493d5040d5e253f958e55a802e57940b32058f4a224401300480b210480b24b0801102cd30e004c0127b987121c293d64a493b202c8105030c1660c4a18d02cc3fe4fa87aa4fe402753b802653a402f3cb82d1009cf2e413401300487162d6401300488868c88882205872238d8b5280a9a4a9c38b76009802e02c836e55e963e771a4de27d92b23028c1231f8c727868e622cb8a1e76b40b300488161c88b522219a4a80a8b76009802e2dea32205988820e0834227d872280d9a4a2d4a32238d80b203092162918d9611880824ac935286293a5030c72280da32238d8d4a25c80824ac9e1a4d4a18a0b8939e4d092ea0709ab102cc7226928b5202c92164af8a464ac8d96020846102cc97202092b24af402f1c8837201d84623028c12398a60e92b8b2d009c722004888680a8b769c3888220587222d4a4c68c880260dd957a58f9dc60cb89f64ac911e4bf40271c88b529319a4a8c88e36009838200b80b2030939a47d83fe4c140c35af81062e6856d02ce32238d911e7a386fa199974500bd52238d911e7a386fa1999581009c7220dc802654c8f12092958219a91d5009c10e24fa4f22d7401300b8716040888e0eca32200980121a680c28d09fe21dba0ae91c8bf213684fa13f8126339821e02c851261583c66679a4608d820902ccce604984de15d8c2e49440271a584f61db401306b8102223a32205983b200b871602ca3b68f6848291d8012009820214498564eb819a3688505080c4de8c8848618ea3da8ed9856080a49e4948c1e3ab9dad080c482004a322121863a302a3b636888fa2368cc226b40b306b8102223a32205983b200b871621a820213180b2144d39a0fe93b102cc506368a0ae02ca2e261584fa4eb4507339a22e33a83fe08244c713184df4e685064ec44c78c886621cb8c1e15d8c1602c9d7261587ae41a900a1378d3649484fe144a49e38ba54a3da89ae13191b267b44df8c88d4a52e84dd02ce3228258ce6352a0ae2d382168b88bf613e894602c45773688bbe3398bf229d8d9e137ccc246e420306b810222383b200b8716198872e21a8ee23a4a4728448f1e5208bbe7f8a2e22c48e567ad84fa84f8bf63949e063908ce6137865608090ca15d87b241c90763cf4203339a646080465733992be4328c1e15dcea63aa9bf676984b668c44df49498565d78eae4eb8c1d06bc102223a322059802e1c59b6e3bf8f0a8ea940a3688d4a) (ReplayFast.packedGroup 6 0x223812a1e681068c8815a030a1de4ec415b223a3221e6810618288821c48b523fea02a4e68b7693183fe062412b8c8812a1c4815104ad36e1c88ffa0754103223a322059860a22080127e8815a00c957e38da50e3c7a70e692a2ea7f781021e6812a0ffa6527439c2a6b89cee3a88566189961d04ace367869d0e6b883da06e410360587aa386a18a7439ae20dd957a77183da43292dd023c12a4dc403b0088012040803a023870a1c481de1048712079881e2be41e71c4870a3ca810604a87921049459077d2964d593721e481063ca881e568408f00e808e1c5924104ac412523408f00e810200880121c893a6023a70e80aa3222248b9e05987b662d838e64e8e7a612988264487920b88772058831d023c012008810200e8f2a04198b61e4984900ec102008801200e808e1c28712206812a077879a8aa8105077c81a22487121c28f2a04187aa104944104ad2924db879a0418f2a20792c1023c03a0088102004808e04a81de37e84121c58b3d077c022077879a04a8012040803a023871622181e648885fe72241e71048021077c12a00884120048022040803a0238716522412b0048022040803a023871604a8dfa082412b0048022040803a02387164db879a3ca88864ea812a4b992924d791c247291121fa832a2a691a272284524119bc61258fa904ac7164f1408f2ed812a023879a0418f2a8c88dfa05981de0ff9652590a6528a89fca0b88aee40d41df0ff96a1023c08e37e81d70ff966904ad36e1e681063caa3220598e36786935e4d48626862812a73b403b0088102004803a1c28712075879a0418f2a207820a104879a0418f2a8c88201075c08e8c881530309815023cf2a04187aa605403b0408022004803a1c5808e05481d21e6889221985e614e9c06104846651b41d31049489054c08e00e87164db879a22488668c8853a05992920b5935e1199c066c486aa8d09b8e12ba026676408f00e8716221808e1e681520748e02722841218b9475074c41246b9c8a18b944e50f41531e681d2054932e1fc9365074dc8a17a933d054c7ea1f89345023c8864db808e1049461023d36e104942e52491ae1ff808d00ec7222d4803a80aa3222248b760598e36219a4c6074879a39b81521799c06728846689341530e3935e1d08151074d85e119936e1799c1e7068ea6701403b3ca88860418b1e1e687aa60689225de95ee17f8039040cf4a55f8d2204080221c593d906ed2da1f892d1040dfa2008810206cd2ba4e941031c88b523d2a02a2dda4c68c88e360599a4a7e88102008415338d934a4ca9e1a52541031c8974600bc7aa38681ae70a9ca2339895e1289a0d008c0120088882223860a00b80b656795e2579956a1fc8d767449d7e1e58d9e5608d4a1c58efe46f9a1d00bdfa256792be57894fe10193d61c58712560a2ea886958d008c02200b80b75788f2e579402f0088f2a348802d00cd4fa1c8402f7e88022004802e1c58c6900bcf2a53e87222d4a02a2dda4c600c959e560958e55a95e21e5a07d008c1521c5802e0088dfa31a402300b81521c2801200c80b622488660089c1e119958d02dc1521c59fa231a402f05480122218f4a00b959e57995e21c2871656391f247a92be4f587ea7c28e4a0ca80d617f91a246999f610190464578efe53f86d28218826572845234d8a6a6ea8df100bcf4a221870a00c810202d802e06c956e423803906cc70a1c5958e55a904e4f5402f00b87f255340b756580b655c415300481528c8816638d9582578959e1e58c85054d5e20048f4a054871222181b25678e6e56091f247a92be4f5879603583ae72299f20598dfe1fd41535788012567815206cc5fe4af41533d288860549c8a57987ea56341531e59581040d55256180b700b808f119803b70291268eda3b27159cb61589ac9008d1268eda3b20089c5900bc02e1f887fe569402f55487ea55c402373785626b340130048022185802e202802500dde8e34e402f0ec803a00d8e12004802218582223a1a4563a7872e21a87221988e261ac869e1ab816619e802e9ab86de2f09e12892a3fe2249f9e2fc8ce634b8d3e2c28b322928152145828a41787b241b90723f8907602389760f08aca43c90fe40f90d202d8f3e34583fa50d946e87fa00502de22e6c384b26ca408f108958e57295e6392832500ee41a004403700480362219f7500dc0120088616009cf4e22440230048e86008870a00d888222394829ab80267ad8e221db8d5a3bd4037008870a1c580122f08f4e49ea6ae7dc86b21a786ae19e9f9e2fca0ae2558efe3c8a5fa41784828ec8b1a4ac92be0f183c23ee9a5212e9989008c012008880a00d888e0098bc27c7a3fe35184fe38e864a1db4037008880a00b889100cc5ea17f92a900bcf4e00440277dca4b23b340230da8013004880e134876e1828b26110802202c9616009863e1a591fa0778516146a5de05f8d0632d81e63644027004860a02c880e13496161db8442009956619186da171803a))) (q (q (ReplayFast.packedGroup 6 0x5db81ef7e8960d079c2d61e68e6e0e38b362a78bb62f59f0a26e87ea46786327f19dfe7c893ee1d39ece3af8cf604e8e1613a9321077c7363eda3622a341d302f973e10481d1075c1d658380be5cf83fa07441d702f973e907941e10484e64c741bb54f80be5cf81ba074c71650741bb02f81ba5cf41bf54f80be1c2973d06ec35a817416705980be54e4167059973d06cc0be47a41af62280be567418b48e8d72489415b1ba86e21db41530318f6d050c77a1b588a504ad5f602f94e1048d6ae02f9509040cbca0d1a3a5035ce1a56040c32f1a6c902dc5ea435408f3338ae64c6403307c971500bc38a96c40278758cdd008cb6613c401f1ff8d7606f40130ec80220d6816600b801e00c81022ce82d60e3870a2a786160238bc23d3802657c87020049e128928a4a0fe80b6030986e7d49879030c32a4a9968263f98ea1758e7a39296aa50940b761c991663799060ca8e4a33390b5023c1022ce82d60e3870a1c5861602380c202d812222483fa04a8142620993a39280d5050c2d60e38baa2a78e6e05092a61d6a1e60ca90f24778bd261e414363f94b261b412b6449872645968a3cb8705048c2d61c286163ca8886048812a63e80e2190412b0b583fa04a91de87992a65a040b70b59fa20fe96825a28cea921408f0b5838e1c2835a185a232784a0863ca88863d28b7a02d812204a988264e808e648412b0e38a9e39b879a2679312649412364498726458e6e1e687ea2a886aa6ce41031c581025358bc23d395f20049e1289294b653694ae5308e7a35c83b5040c7161c2946e0d686161e6810233994ae0308cce52d8d3622b9d429529d19040e2328218f4a52d94b253640d72a7832a03592a6640968639e91de17598ee9c296aa41040d7638968e03891de0d9990a7ee8fb1030ca92063829e0a980a63f281221148c1a99b866902dca9680c94ce85c408f39e8a0100cc01e1c2871600b80220d6816618593d6563832a00c8bc23d395f20049e1289295ca57995ba5748e4a2c140334f5958e5788e6e0d681662ce8a9e00c80b6579932241388e255a808e33995ba3338a125748a86782a202572a0e693a408f0d68166784a0862de8b82572a0328d995d228894fd00cc35a0598f4a88ca22a2248ce656e95ca20a8cce22b956a00c85ea2339cbd004df9e1c089562c28f4e2f0870a18580129188e7e3b49fd692e86ae197911e0a28515007c02e008835a05986160078722466808e0308bc23d395f21c09e12892881e29280d60fe8cea5a09f1a5a240d751594b652b94c21e482e254a8aad030c102030984a6138f2e03540c31e480c204183fa3ca881e5a741034ec94d6035c79a041408f1c8919a4f595820d681660b6808e2f08f4e57c9e12892929d023d5e639e80b657887960eb401f00b80220d68166185801e906a3623398e36023838e035810261298fa64487923338a624f38a8674b410338d8ce61e681064f493962cd9d4a72893f296484b20b89039035c35a9068e36339a3622d487127e88f4a98588921ed882a03582e206b98fa644992233390f5035d642603982e60e949a5e1408f339958257895ba38687963339d4900bc0220d68166004802e1c5870a567948a61782d60ca808e62d8bc257c9e1262792a6626408f00486165288ae262e832a0b58baa2a78f2e41397b2023989a4a98a1262798a62a4818e922408f784a0862de8b82627a0328d998a657e899500bc0220d681661858012023802e1c883120358bc23d395f27e78702784881e66f895604a81028d18ce904ad63257a41036d8947e0fe8d11035c35a05498b500bc616004801e906802e62d8ae262e98166268f2e865402f0d6a41a38d8b521c48f4a3e09a4a2248b7620aa4c662d802e605408f004959d00ec64e13b403355a95ba1198cce14c40230ec808e008803200e80d61048f4e2f0870a1c58012522946e17f87ea7e7870282b89563bf94ae46f8101035c03a00880320238f4e2f0870a1c580124a4936e4d787ea0fe92e67e7870282b89563bf91be9919a1a22085d617a99f900ec02200c808e0358412008803200e871653640d700e93a9023c0223d38bc200c870a1c5801202392be4f580d6567958e1fa85fe7e7870282b89563bf95ba040ccce686888267e408f0088032579803b3d38bc21c287167f9a4627f58ed2220a0ae1aba5f900cc032008801200e8882223860a9068bc27e787027c7a0ae25581660c4812646f808e04096221e482e266b4103605989a0b8938d023d56a579959e56e87f23339a1900ec02200e8f4e906872220781423d3a41a1c8881e082403b008803a1c88f4e2078c6900ee41a00840330088f468168031008c012008803a220888e182810204a87161c292567e8840202393a610494de51c943a4ec862e98f412b04a871208494d504ac7223fe81b1040c02200e888e182888200481021c5870a1d29fa204a815a104879a4ec9222744415b4ea935e4cf8f2e8c4412b074936d040c02200e81020048882) (ReplayFast.packedGroup 6 0x9d9a0a06e80b209b8e5216c9246289894e3249d427419c2612e886e027853e11c426f021827e68282766a3804603a845a7268222754877631c9062709881a128809e15188c102cc08603a827606e9c9a75680b23709d5102cdd5a16c8dda750408703a9c9a09c8d621d9820a116808609b80b28218b4e95188de3028c6e85a877102ccd621d9845a19389de27280b109cdd32747801209c80be0a0a08614889a62949a8e09b9335148c0be11dc012632428374c9d1e004828218c427303a827274c9c9a3719d5211d9d1e0a095b911dc01203a9c9a7848bc23d480123c39d0621b95ad0a0c912148427374c9c9a3789d5903ac28274c80ea756a2323398dd675040eb2049bce0a09d3209e9a0a08880ea75084b61ec809e709924e37340eb2049bce03a827a68282726a3804608892fa709849a33989064198f723dd900e3fa844677286622fe84761af871d204c48e03ac28274c827a68280ea241891e148cce675040eb09c9a8e7198132059827a68280460a09d3208885222049d1e25b89a64188c72709881a02780ea3dd88173e28171204c27205982822058811206c3629379b45205c28209ca086148c1662059d1e1489e35205da8e74c88aa26989ee56d80be00498bd204cd62024480f98e9d3222a89a62039056643480f58286aa3099d55202c90624688d6747480712884ba70992fa75047ff02f9109185ccea1ff86164df47ff02f840e08792a11fdc7f211892011fcc462004937e59d8012185430b0cba409030c30a0308319010c06e04f80411fbc0ae5b147e32588f6d152c54a0f6886e589457701685751f4db7e6e08da66dd47b301391a91ebc46214c47a72a58a9223547971b4937d1dfcd1e78f477772687737508dba754476b02ea4d11d9c0928219e311d2d5ba7ee95d11a2ceca1a7a2f11a1c6861a29bcd1d0cf0642247372af93a11c8d5da02f98d11c7c88e1c646a718c8cce1a996d91c5c9924bd471328c98d51c2e562527470763280be572470317881051bed7c262287f26364457052813e115467b4018fa28e645ef88a8af5178c6fa17886ea02f98da19e86fa17886ea02f85ee63391de0ae45ef3caa22a27f86fa17886ea02f8f2a4ee8bc22dc8af617b467b10486791bec6ea02fa6e24ee46eb56b8f3657946e3368a08229d916285546df17e85fe4df469b10d843e082463b18e86991b5c21e54846d32978a6e63042d37788f1a34182d118dcf4291f46278f08115038c63618992924ad80be0388e8d1b3cc664dd92891aed1864a846a702f95210f9c33e0f9859282d463b18e9c2e1269a1918ec4b618e469b6f79b9212a99c51a4cd1e3418209010c0a601046832eb8ac119ec0123cd937d163c58e187406722580661e9a6ce425466b1619ee9199ca7690c8d6224a41df00481dd197ce4a24041433a1814100fca5600f460f1c4860d195c54232845cb01aa58910ec43a172465329590cd0dac4da0da464f95280928578459190c7da3be463f2df978118ec49e6774637088862602f93c918cd8c602f95b918bc6621a946271fb8d29185c3fe56b460f1c39821182ddea3c4887d179c0be4af45d71ca86361c945d32688c31172c13e02e8041171c09e7bb97a90c8c3221df45778839dc915bc6da44b453b17486e61734533004812114acc5233e4527229877a20da359148e59e78c451f212837102cc71e02c451b26f80b1145e27a02c41bf06f80b1005c01602c451345b80b10dac36a02c450f3ad80b1142c9f202c435b0d680b1141cc8202c43530d480b1140d4d202c44ff44f80b113ec50e02c44f79ab80b113bdb3202c44eb98180b1139e2de02c44e396880b1137e58e02c44db96180b1135e1c602c417f05f80b1134ddf602c42a70a980b1131c50202c44b314280b1064c19202c448f13d80b1120c4fa02c446713580b1060c18202c446318380b1116c52a02c445714780b1114c51602c444313480b1061c18602c44234b280b1101cd4e02c44032b480b1063c18e02c43b701b807e68283626d143af1f486cd002d00e00241bf06f94a9032c1be032437306f8a990dac1be22742f706f82f50d9c1be342435b06f8d410d4c1be3c5434706f8651076c1be076432f06fa0d50cac1be213432706fa50905fc1be05f432306f9e650c7c1be25e40ff06f80fd0b4c1be7ed42a706f9dd50a7c1be310404306f80410a3d422563424b0a19259087ccce56e421350480b1083c01206cc1b248b420b14680b1080d35a02c41f7302a30107bcb7e8af41e706f843e87641df55280be5df41d702f9581074d58e5679f0a57941bf00491f202f9235004c01202c41bb14880b1067c3da0fb416714980b354f8fb605997a25da819e5e881ba059953e02f973e98980be5cf8f4a5da8fb638d97a675883fe0fe83c61ea879a4c294166aa970202c828e69241bb059953e02f973e5e881ee5da8fb6067c6a65c3416706f953e5c781ba059819e0759732074931e1cd8e6e48180be5cf8fb6077941e07983fa)) (q (ReplayFast.packedGroup 6 0x709848612280c63db8b4e33941570559a0a03d806631180b26a380366f3849a05e8fea8da417b0219ada02c9a8e00d9bce01680f60198c4631b9d1e0559a0a126817a74c8ffe8e29d522a181f505ec91626988b698a4157055817a75441570219ada01480f61fb9c26028829274c806631b9d1e02c9a8e00d9bce016816608881f605589fe07785667419dfa33941df269812e07388163e6417b03d806631b9d1e02c9a8e014829274c89a61fb9c2609280866b68d6615a8a065f4a50633941130219ada02c8036059805215e9c26028857e7418586754852e6f39a8e04b8222024c49a19ea395019c0866b680527929c2602880b26a3812e0888066682829274c8f627548c9e15a8a060738dbe3e79d5a343888e339847a04497dd019c0866b680527929c2602880366f380b26a3812e088849a3d89d5215aa38a4018f7e3e895fe07183da1029d0622096ad00dc0f600d906201940370249b46750a4de03d826e07780866b6817a682803602c9a8e3229d1e246a62a3dd909a9af8a8674c426f0199d5200d80520219ada11790627199d421588dca756888e04841df0249b4603d81f6937417b014846205e8065067c0a215a978d05ec0520a4906203a41030a480eb4988dcd024c052024845e719803603d80b26a380866b683be03a9509019c066709409370980521188067004803601480866b6812212388f500dc0866b680b26a3812e014822200d9a0a0a49d320199c6600484620249b4601583be05a8f864028f967b69d524989c2602885523a581ce07184c274189fe0f58a521cb88623c3a22a3ae4093004803644a9a09019c48e014403701480361239c6500dc0667508c7202c9a8e01180866b6809a04b82224189c26154a4de6d181022ae80367558abe747900202486962669ce60aa842e06740371ab8035040c0667508c724189c269379b46004817a98d81de1ca9e8e1c6a46a0408e39077d0627098c729379b4605e9002747805211880866b6855207780b26a38046026812e0889d56316826e0b2816a3b78f8e74c909e255913622e8ade430426f225842e0219ada02c9a8e04b8f563d9909640588ba7b689064379d5105ec05211880120219ada15480b26a38046198869673982aa05e8c02484912202f82ee404417b0aa842e011809a04b8f563e183be39c406702c9a8e01180866b6812e01484aa709845e71980ea1188152739806640081de7478896312891a05e88ba425900a9b3862a130417b4009d1e225805211880866b6845e71980ea07780126569e820549ce610b80b26a38046026812e0888aba05e9b460de8316937417b0aa82e2186406701480866b6845e71984620549ce603a842e02c9a8e011809a04b82221aa86ae6d19d560aa8066747817a2ae8092266819f05c8f8e3e1800e40297cd05edce66d182aa01484620219ada71980ea10b80b26a38046026812e0ef836247882e9019cabe01941531a5856d02cc05212c80b203dc46201440b36f38012014828668280866b6848271980ea02c812103ac562154855a7549c265ca9d0502cd95a12684b67099d425b18ce68f68b4e054406b3719d31014c0521dd80ea709806a6829c9a0149d523719d320a2845a02c81b901ac0866b6806a7268052754854e128853103ac06a0219ada7268052754854e32ba3ae4189a0a6f384ae14c406b0149d52726869a0219ada01a9bce082845a371877674c828a0049a0a12b80ea709859e741886e0f695f6975a1b60c740eb01a9bce11680527549c9a3719d320a29a0a01384ae1dd82225f685c501ac086014806a17380b372680527548dc61dd9d32131a4d6021829501ac0524188775014c06a70980b24189d4202c806a7099c9a03a81ba09c80b201a9c2603a81ba02080866b69c9a1a69a0a12e805216e9d060c7886e0f6801257d405372680b201a9c2603a9c6668280860a880f606e808207d80521e99d1d014dc9a02c806a70980ea7199a0a02182a203d8cb63668cee12e9ada026813614d8222014891a03b8f7240284c903dc4ba0219ada026813614d822227f8a8229e81ce78d8f9e7478f7a014817903accb6169894e420a3ae93f40b301a9c2632d9c9a1a680866b6820a1168692169814645d818613c80120c280b2152849220e9d0502cc06a709820a25380862a182a101adc9a0219ada02c80ea6f3820a116818e03d913a013806a68299d674740f721e886e7569d0616b877d03ad08602cc0866b69c9a15080a275097ba4018fa208880b2719813607389fe1298c9a0fb81ba082808240390263df8ffe27e819e74180ea0a29a0a3769d5a3c3818e18184ca1028cee03d8d92302880903ac26e72640b37269d4202c9a0a03a82730a2826f3779d3103adc9a0219ada5ee90063e8854202882226a3812e19581c627f83da74185ae3678f0e3769d5902cc0ce72680866b697ba3ff8fea0a580b221b9d0616b90821d89bcd02cc0866b697ba403902612985420888605021c22203a9c9a021827e) (ReplayFast.packedGroup 6 0x8804e682805201a85be0089a0a7b59c26027805a6a38c22006852e16085927199d0633f81321329012343847a1af86c273986968aca635006c0226829ed6709809e6a380461239c6633f8132155801a00d9e9d006cc2231ca4de6d19ed6709842a00d807e1a5a636004801a71d865a7bd85d501fdc66739876e1cc82aa133920e6bf406b0139a0a00880526a3804600d9d4212a9c26162845e37d85b60549c663029d06739876e1cc842e33f8132937855e4cc84ce4839b46034806324d9011014c05212c9c99014c08204f803665684ba1289d427098c7262380ba8f1843a32ba4de1bc86ee0d38ce224e89322798199013c02210d80360298076047804e04f804212c9c9a0189d42257802201384b2726813e10d80420189d421318051018c03601da4960ce80a60478b5665684a670985b693da2ae3db88ee8dc4053008803601da49610d80420ce80a60478b56359995a31c988e250895232a82f22cb9cf227981ee0b0898e381829d013c02200d995a01380620149a8e008804e018848e719813274c9c2620890163e4a3d26d18056096a39d018da8e00d807692580a60478b566569c9a06e81e60ce806270984a6750895274789ee2034063168950d013da8e00d802201da496029811e2d5995a257893e750804e72681ba1299c263dba66d013c02200d995a1239c6604c804e014c58a37d88f28ec404f00880361239c660298076047894a74789067098822582a3d24049d5641f9b45008dbce014804e008806268280a601a845a021816501ad95a3c09d4212780c5018c4b612b849a01a4023018845a0829c9a1a6804e014803665680ea0399c261da8022010843a682807e0ed826228a9291008c8d2286876a8ab81a6008a01a275a705039c0ea018845a01480ee68280e65c840ef018845a726804e6f397aa7ab80a1039c06203a80521a69c9a11680e67418456082804e00d995a0978a1a00889d68a140e71ed886e0399a0a010a2ae5c840eb018845a0829c9a1a6804e0149bce359852e16885aa1109c26741886e0399a0a010a2ae03a8ffe3fa844a74786c61dd40eb00d9c9a21b80ea004846e57d83fe50140eb00486064b8936a40b87e6343846d039c2625f2405b3278c96016402305283e21d7802102cc5e64df40630188012019c03618740636f3852e0189a0a014858a709a3963ff8fea01385820288165018c01201380526f380368f49b46018861e16285827099c66002a4d63f9a0ba750404f0148d660139a0a7e68dce6f3a3d26d1806200d995a0199d1e3188086059806e1bd91662419e6e755868686c9719021c01200d8582187406b726805b7509ed6709404f36b806a7269d320149bce7b59c26126804e0219c65013c49a004804e002805a3f9835e11186621ca40870049d3200d84826a382521ae405b155a3964018f7e02780f229b80e5014c05a726806a6b6805a0219a0a6f380520829c9a08e84ae026854e35980a23f98fea403902a41486067098776726886e40c9d05028c7621129d421b19d1d021c05a726806a014805a08281467269ada6f380360219c2602884964148ffe3fa844a2329d1d021c0520168d663f08775016c0526b69bce656805a68284827199eda4048d0e0219d3202c80c73cc9c2502ce38a024c49e9359d41021c05a68280521208db6750801201b8036656861e021a3be91b89421f84087359803665685da3c99ed23398ca6456405b0149ada6f3848271981361589eda40490163fb8fa21d89d42016844a74786c674c8a06407405b1209c667b690123fb87627508012013849a7098cae016844e3179e6e755405b1269c2632b879e719995a198871a1bc86e61b6873208f940e74c40536b69bce6a3845a05980520169a0a0048036187809a089812e14b857e15e9d060249c25016e4d6059845a6f38036750805a1278086709405b059845a00d805a021c57a01cc012187405b6f39d426a3805a709a38a3ff8fea82e40533598dce0149a0a00d9ada6a39d3208c91c6281843e016812e1098d663f79c26028856a0738f9e3e6909e0038f8a0199d1e27b89a64e488be05b860a0b380726d140672548ce5014dada74c8a066a3823204b8d6636d9d420149ada6a39d3208c803674789ee4e189a677a9391014dd3231b80661268051019dada06780537929c2500dc05268281120219ada02680c60199d4202c9a8e00d9bce016812e088829a29280121d88fa63f98ff20f28f963e48f7e05c80ee57f8122243891a0fe81ca35e9141014c0520a49d32031806675080b200d81660219ada6a3812e08880ea709819e75480f6040866903dc05202c803605982220219ada6a3812e031829274c80ea709819e75485860199d423269bce03d8d9e040c1023759d59040c05203180866b68f0e74185661eb40f732c8c4e016812e0888a3a262801282e85763fd80be44696d62988cd103ac0520a4806603a40c70199d4200d9bce01484b61279a0a0409c25019d95a03d80663028156)))) (q (q (q (ReplayFast.packedGroup 6 0x30a80be780818a013804100ecbce80a40276d79be271e9d120149d79002cbce00ea02a101803a14481663b386e2368804a657a156004818e26685e208280460048e9e010804e018800a017800231591464029eda7a69ae5002ce9e6df87d231580264519b16002849a7ec40630048e9e6f99bfa14a91464029eda7a69ab9017c01219f805276485ca3f9900a7b69e9a6bd404f7579bfe76e80526e0404371c804272140471658d9d010dba26c69c7e72090923148cf21d1403b3d0804e0108f2a00a804a1018166063820a0048046821803a017884a187405f004879697487b61c98a2a033805d013c04200a8406059818e00485d2008870e217404300a84060828042101801200887f621840430048406059820a063804a3d0804601380420048729010c20e28a80421c6a07a7a5402b00a82021a788a60e88e2613d8f2a1018166064820a821a152279805b29284060088046063801200e8059014d14a424402b3a184060598192083805200a83221918065014c2021018166063801201485d2101816608381be01280662d481420d08b8a0e0815a02a40533a183a2149404b0128062101816608280520649ea60c6820e004818e019836618740670048719018c04a01484060598192082801200886b2080a06a018830e41589d235840631c3a0b60f98859017c5e218c81ae1c896da63398da2cd808d016c05a82180121018022177818e00e86164df967637ba3820ff915238395a9016d37e59d83fe382404b01284f63ca80121018022059818e082861e00e87f1012c05210181660648bce01689d2017804a901830d017c3762f3a02a1018166014805a27181820ad819201786b23b1964a0c6405f10181660148bce0168b520db89d20088012082a086339804606480c2108870e2e18e822178e5e3ac863a0ec405b358a56296d4057101816606380720824053101820a00880461018166082818e004861e06387f6013c02a0d2a2c60d285928ab404b551830d011e08629d898a90ca12e199859a938403b064818e3a780be8218012177899a18c81b24af8a4247b95e648091e629b8b5284b8cd657488e600e956a1f68aa6190888a3318cca357403b00485de9ac851e5488dea087896500dc75a1c840232f08635000c036004800202c40070048f51000c006726804600e80067268002754804a2898021012c04a01b803a001869a0009d5200d804e6b680a6010a31a097a37a0e68a8a170a0b6046404f0018242726404b00e800672680027549a8e06e822e2d19ad9011c262682403b001826a72640230909ad9001c012001401b166a681001c0060069a09001c0060939a8d006c01a6b68002754882e0019a8e0969d31006c00608a9a8d001c0067098002754801a682802274c82466b6859a019402312c9bce0009d524069c6600d80226b6803a19b88ca74780922ff403b257894a7508eee7474023029859a289a2c5006c4b26f3800670980027548036126826608d9d326b680a21668a263fc90a25c990ea747899a4c9a44e241a30675040070009d5200d801216340030009d320069a8e0968005006c00274c802212c9f95000c002682801a7268262001c01200e40030048002029801a00181ba3598f021dd4003006800606e995a0319ada7198cfe0008c9e4e240070069c9a00080221319a8e0119c26327804a6b6a61a08b812e3ff8f8a001404b01da61e75580363b6a496256894a0dd9d1e6d18ade0958735011c0220068d6600d91721dd403b00080361ae401b008848e0069c65001c00200880364bd80be001401b0069a0a0048002008803612c9a8e09386b9006c002008843600d807600484b26a3803a6b6822a461801900eceda00e80be821871500ed5124a8840e04a861e1648371006c1320089eda08a90163e4800705a8006017899a4299d1d000c03600e80120069ada008848e7199eda4058f9212c9a8e04b822a011800205a80be4df404700e801200d801a6b6802212c9a8e08a848e71985627b690163e8812e07183d6480937d00ec01a6b6802200d9c9a00e8046682809a08e84ba4719d42131850231ca4de71986966d1842e04d9eda739804a0184047008803a0209c9a0069ada10d8d6600d804605d812670984a675084c6257862674c860a19c4047008803a00d81960df8036008803a020a6c6726801a359995a719804675084a670980ae543853a93d40470dd9b460df8036008803a020a6c69879d560069ada6568c724599eda19da4ee4049d1e241907d00ec02200e9a0a01d801a6b69c9a6a38036011919293786621a59b4673983be0aa8432015822e471812e79e8f8e3eb800e0b980960d78115011c0223598c721dd403b0069ada7269a8e08b81ba153802202684ba12880467509c2631c8cae40ca4de6d1801a6b69a8e04b802210d8d6600d801245a8442119829e01386961b68039013dd0600d91c673984320aa8f5a3e681c60f586ce3a29f65006c0220139a0a014801a726880606e401b) (ReplayFast.packedGroup 6 0x3418d9231f8c7a07c9bb67309ace1729eba87b400b004805a02f800a8d8a09e442402760884da619400b004800a005844201680be4df8026018c4ee482402700485e23d48da20138a6e734802642183de0ec400b0048d6600585e2110805a02f98da1658462145937e0ec80621369866392800a4ed8f526938da2469804e4578a6e435400b00286a20804063004844202f98221c087aa63584d213e8009010cd8a210a54e14340170048e9221084428b8805a02f850659d804a00581b200a93b601098ca28c83fe4df8b226338a520f69e1201386a63a690ae37c4043004805a02f8e92141967606c875200ec02a3a48842110877a2e4a2e21458d8a118818e2a484ea11489ea0d6873a9059001005c0122108e9201680be06c8506110801659d877a8b883a60ff83fa1c2a5ce4df949e2a58a9211880fe0138ce60108039012c842110a2e23ca8049016c01206c95ae019806e53f8442016958e1f3807a579884200aa2e200495e253f95ae480840a784a43611893d672ea362018407b00495ae01b94fe016958e1f38442019840a4f5920201e8bc218f95e218892c5016c01256b806e480801256b84da075883201b94fe01981b2118807e5798e9200aa54e955805a5788d6657495ca34d8bae1e88a5230183da722407f004846220c95ae01b94fe01981b23b887de72e8f5213f836a57281aa07c95d23358a520539fae2c0407b8d895ca2d49e122fa804e2a19b8a574407717e83b101be09e9ac8a41019c01202f91ea3ce85e200a95e1016c0be01686628d893d688aa59e3d095da0c48e3657882da0359b4d016c0be1e8805a578406300480be01594fe5748f2a5728d3601881ae0e4878e4c4800292886a6654406302f95ca2eb8d3657489820138a5601594fe01895da2a78b3622b8d7e26a8d6635e90c6953956a563a4aa0cc8e461d2406302f95ca01388e62d08bba0188e3e96f905633688aa1a2914e1378d7a55a40632ee8b4202f95ca2eb8d36260804e29588e601594fe00087a207586b641588aa45389aa35e90c655a90da1398a661794057004805e56b8012019805e635807601580121c9405700480562da8076017804e018806e52782d61e68bb639b838e0d5885201e918e8898ebe6328d2e1b2807e22a86fe4418fd20f4815e445a13101fc012013851a82089ee279937e1b481920fd80da0469a0101ec0120b58fce80b83d21d686fe05798ca22aa13282686ca086406f00480562da805e01d949e3ca806d01dc0120158b6a018879a2ed8e6e0e3805e019804e2d480763caa71280a88ea2ef88fe11d88ae01c8a326338002289a4a27488db27464077004804e0158b6a2cd80622d48a9e1e68e6e01781b20ec8ce633399562b198ca8d88bbe84b937e63380de17f803e2a99a0642c90aa5f08d2e3ba969a25f819201e405700480621e6805e019804e2d08bba015833e80aa3a63ca80764df807e84b98ce06c88e65a697c22268cce0ec407f004879a83082c60fa98c901dc0122ee833e8e9a362830830238f8a320004057004805e1e0801201d805e63291de01da3223ca8bba2d080621e6805e0198d360008e3e96f8d5230d805600498ce2e597c101dc012017a59e1e0407329389822a78b3622b8bd21a040578c88bba2d08066215805611882f501bc4124df91de17b40670048f42812a0921c9406301880128039f121c9406300481ad017c01201780be018806e574807201981ad01ccf3a02f8d3255a87be2908b5284b8052572406f00480be01892be017804e01981ae1e386023ce806e55a87be99591d101bc012017806201981ae02f878e01b885601c86ca56387ba33986d6740407301780be4af878e0138a5a0ec8ce60879d2d01bc0be4af86020138a5a57286d649d40678038a41018c01201780be47795d201881ae211a09e8ae8d6e55a81aa10695c9018c04e02f91de57488e6017806656380628d88e76572956a29589823498d7a3468a09019c05e1e380be47795d20138356975885284c9bba846956a0fc8b8a29587be1d08be201a406302f93d6017878e47795d201387ba0188f2a295806a2f78a922f895ca3498052019918e55a95da42e88563b987ae0bd406b73f88563c3956a35e9d35019cba629588ae2608d2634d925d018c04e47795d288a8e1e8c895ca55a9266576405f02f804e5788f42008a04a34b93d610792be88a91de1e2a32257295d23598ba2576405b3d08511015c0122d08d623d48d320c1969900ac8423d080223b48c7600a40531e38d2617c9ff9013c01218c404b8428ec1011c5f2867404319384d678d8b42061840100edcb267d891a72a402b3a482d1009c4522768209002c012101820a059818e0158192002820e0dc80263ca8bce174805a9584027004851217884063b381661b88e9e2668406012800a0098bce3b58b863b38212144802a0598192060818e08280126578da285581ee00e8b5a01183f6046801a01080e266d9a366848052674404700483560cb8dea)) (q (ReplayFast.packedGroup 6 0x6960501be3620058f2a01ba61600a4077004802656b800e00f82b901cced20088f4231d834501bc01200995ae2ed800a06b8e6e0e38f2a01c80678c88721018c012358872200380264ed800a56b944a016804e06b8e6e00f8ac6005a3621ff405b004800a06b802656b838e0038b4e2a5a56e959a0869c4802a1c880162a7931100fc05621581ea2a5a43d009c00e02f802600f805a53f8b82215a259009c026290405b02f800e00f94fe784805d00fc0be1f08027003802600a8d8e492800e34c9201009c0be00380263cea05a5784027004800e00281ae06c80260cf805e2159cf65a6a08682d93b646d80160e1878e0bf93122a78721009c0be53f9202004800a06b83922d4800e8d880167e38a524ed8e6e1e3805a2eb8d363499312000917a2a7994e92796061c88a962f784620e7801b64f8dba654400f00480262f085e2003801a02f95e600f93d62d4a3627848bea005804e2a1802a0ec86a617e80f900fc01200281ae00680be5798e7a00385e20098bc2018802a10294fe9759e1200f958d018c01a02f800e012d1de4e0401b004800e17880262f0800a06b95ae636838e0108e7a006949e012802a4778031012c01239e83fa59da5d6784986600fca12013401b0048bc28d88ada005897695887222a18a9e2658029003c01200680be4df90fa004800a06b85e200680be636804a6199f0a4689046819919e77f9fc63f1804239e8bd64df838e0098bc29588ada1c883b22a78baa0ab910e003803e00596aa00a868e511804d00fe08629d804e00a8b3600f400f004897e1c88baa00281ae1fa80be48a92320e3852e1d384be04e8d02132901200383d205781620058406142400f0b7800e0cd846a3ea404b004801a02f937e00281ae010870e43e404300480be0be8701006c0120098bc200281ae56b95e64af86021f180420128a429588062212a07a1c382061e18cd6722801a742406300483b256b800a06b95e61f18e7a178802656381d2392839646791a2469878681990464578ada1c880621a3a08600a80160af96aa2bf873e0eb406300495ae180804e08780de2cd8dee24b8d6633588ae90c8015012ca6a2978a6e005802a29c804d010c0122f6402b00495d202f98cd009c0123d48012178801200a801600980424ed95ae00281ae512997200481060e398da4c494b26339866477870e1e0402b004804256ba57e88a8781009c012002804256b944a4ed96761788f5200a80160099d3e2a4875100ac01265c800a06b95ae0e393120ff83fa00a98cd010c0124ed80be5d4800601294fe02f840e4af8042016c01200281ae0e4878e65c80be4c4840a574a6164f5404b00480be4ed800a06b878e57987c65d49d1221281d2004919e7c880be4ed800a06b878e01292be5d4a226107801695f93d5012c01202f95e64ed91de5748f52105804388a80170048705002c00a004804a178400b004800a01d95ae005804259d83fa0ff8032527937e2f0a6162c88f51010c012002a09e1b783b100ecbbe00cc01259d95ae0fe83fe1c28a864df402b527a6164df4017004800a01d801661995ae633802a4dfa09e59d803221098da0fe949e8d898ca01b91fe2f0a5a60134033004800a01d8032636802a4df81b200e8012002807600c98da177804235984428b88012002807663398ca2608a5200a937e9739e121c4804e1a9a44500cc012002807600a937e8279676005986656b83fa527a362632806e110a2e100ad4860024017004800a01d8016521937d005c0120028076136982256b81b200a87021ea98d60da84fe00581f26328a5263340170048832002807656b84da00a8516191864a1c098da06c84d20da84fe0ea81f2078803200598ca633817e43191522ec898235c84ea1388d2e0a9934e02289b6379847e0ec83ce12984ba66a402b004800a01d84da608883256b81b23a4802a4ed87aa145803a1928a320ca800231e8c7631fa40613898d2068a189005c01206a81f298b98cd002c01201680be002937e0ff806259d400b004805a02f800a01998c9002c01201680be00598da0028d726338a8601f400b004846201680be8278016178808200298da06c9cde7338f522f7807a01b9865020ca4a01fc012002805a02f801663680620198d6259d98ca634838a0ff83fa4df949e1c29a4a2de8bc23ca82b24ed862e6338e6a60896aa1c3919e7f09865019c0122ef805a02f806259d83fe0fe937e2a48709018c01202f883e7bda09e1e040270048a4a2ef80be3688be60138b0e29b8a564df9e0a633400b0048d6601680be00598da178800a63280664df80624ed96e245491567cc9f228418c3a39287aa009406300480be0184067004805a02f800a6328016178844235998da1cb81b201984ee01e98662f0806d01ec01220c836a14581aa07c81e219198ce05f814e29484ea4368d2e4f9406f00480be59d88020fe9e121c2804e2a18ae9019c01211880be63285e214b93b63d48d367299c5a73687aa927a356) (ReplayFast.packedGroup 6 0x32f804d003c00200280be55a800607083d627f800e330920210293d600ba3622948015003c00e00280be001840a69293d5003c012003800200280be55a800607083d63d08f0e4ed85f210680162ef801a2ef800200280be55a80061f581c20f589fe6ba9cae085827a8d89a167848021003c012000800a02f956a00181c20f589fe35e800e3d093b610680160079aee49b8215007c00a00080be55a8006070841a0058bbe0f5801b2978a564af804e8d8923d003c00a00080be55a8d7a0038a5e2948a564af80160138bbe2dc400f74d88767684007000800a02f956a35e800a02f94fe00380062948a560074007004801a002800202f956a17c89fe00d81aa90f803a1ba8d9e76880062f09e12958804e4f586520ec403b00487b600280be01588462d3a23206b9f8e01a878e4ed4037004801a000800a02f956a00b80562d3a0867e3801600cc41a4ed402f004800a00080be55a85f227f86ea3679da27339aee001827a2f09a22784a562008d1b20ec401b00280be4af8a5e008801a2efa562290402300280be4af8a5e000956a06d8a168a0801f013a086005400f00280be000956a292801e00392be06d8a168a0804e2a28015007c01243991a6292800a02f94fe000956a003801a2a2805e1ba95e686e865e0a3401b000800a02f956a4af81b6005841a5788bc20068f2a80a8a41006c01200280be000956a06d841a57890e646990da45490ee408804634b802257987da86e865e07f857206b958e39984be0e888361de400f004800a02f94fe000956a2a58a92013805e00586ea5798c3e28b828d002c01200095ae5f0800a4df801a00a801e00b96762a58a92013805600598da47385e28538af243981ae4699f12003402f004801e292801a00a800a4df80025f08a962a4804e00588e632f8d7a43890da81991520ec80b63338f2a2db8065007c012000801a00b91ce007802a002937e56b8bc27848d629588d9e01387225278a562bd9d360f1818e6a7402f303801f00b801e3ca9a49007c012007802e4ed95ae00c862e1834033004802e00793b6004801a00a800a4df80025f0a3622e3801628c83b259d85ea070954100bc012007800a4df95ae527802e00182ba8269e12015402f0048032007949e4ed800a4df95ae45887220fe967688a8bf200b801500cc012007949e3ca85e200495ae6ee82b900bc012006802a00097c256b9f1282681ae62498da1be838e283401f004872600498664ed801a00a800a4df95ae00081b2358a3621c88016007802e59d80ca6088a52010402f004801a00a80025f095ae0e283321fea10d007c012006802a00097c2499804d006c012002937e00097c256b81b20079676006803a2a1803600c803e527a362005a5622f093b6010982218398661fe805a06a802e3f58fda7c8915e1c4941a06ba4020ec81da17a80261a98df1016c0122a1a5622f08b7a8d88aba2a78a3e83b8a3a01388e22cd88ae86198da3c38712759a54a75a40432ae86621ea8e1a38d9d3900cc012002937e2a195ae007803259d4037004800a4df8a8600d403b0048722002a5224df401b007801a00e8015006c01a298804d00fc012007921d00dc01e59d95ae3ca80336929379006c01a0048a4a007800a4df8032009cb4e23b810a25a88c682a8b7a3d8a171006c012006800a4df801e59d95ae0098bbe1849379009c01e00c401b006801f004800a477937d006cbba00c400f4609865002c01256b83fe10496765278b520028f2a2fba3222fda04a2e78bbe1c88a4a4ed80162a781621788a32803805606b8a7e0e38e6e1d58029002c01256b83fe59d8412527800a0038012803a05a512400f004800e00a801a00595ae00283c2104949e00097c2636801e06b944a86e80421a3919e2b6804e77f8035007c01200097c256b83fe59d8412527833e7c4a40a61981aa00783b1003c012006801656b841252783fe59d80025f0953606d967263590e681691a600398d9006c01256b84125278b520ff967600097c2821a12e013805600a98da36090e6469800f86e91822b381ad002c01256b84125278b5208880025f0800a635a05a63688a235d800e84b8d9e1879c9d003c01208880022d488a22f08bea8168016058861e7279a72367a6821a3953228d400b00495ae0ff9676104949e3a7800a004a57e8218055002c01200097c217d95ae0ff9676104949e0cf822200581620fa95360b1802a28a81fa8a1861e69c400300481b2003802656b800a000937e00693b600f8f2a016967601584125a6a086527810e005928228a405b004802656b800a000875100fc012009800a000937e56b920a374800d006c012009800a000937e56b800e06c80722159209002c01200995ae003800a06b81b251287923b480223d083520c99821000c012009800e00f967656b80026358bc23d0a02a4de4003004800a06b802656b838e3a78e6e2ed8076527a3620058a320168002013a49e7d88a62118806e018941a2a1917a00a8bd2))) (q (q (ReplayFast.packedGroup 3 0x9588722007804e29888ae0048ce61a99d86766401f9488a862d480260ee401b001802a00280be4f5804a290400f00485e200280be579800600a800255a800e2f0a5622a192be103801a86e91820a3401b004800600a800e2f0a562292868e013800200280be55a95e635d85e2469915e02d83b1003c012001802a2d4a12e005800200280be55a95e635d85e217c93b63d48d5634d8d4a98591a635aa2fd001c012006800e000800a02f956a00181c20f592021028a924f580168168031006c00e292800200280be55a80061f581c20f589fe33095e63cd8b0248091a62a590e6) (ReplayFast.packedGroup 1 0x280be55a801a2d4800e84b9f8e00593b63ce801e480887280387ca01481ad007c012001802a0068b5284b80160039f8e4ed8d362a1a522)) (ReplayFast.packedGroup 0 0x4800600a8002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z686:=zu 13 0 [15,5,45] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  intro h16 h22 h56 h60 h78 h84 h92 h94 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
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
  have good : Claims4 f s27397 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u16 Z780 16),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1591,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1591,Z1591⟩,⟨bk49.1.1.2.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z176,(zb 41 4 (by decide)),Z176,Z176⟩,⟨Z1127,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1833,(zp true [35,61,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.2.2.1,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z344,(R (R (R (zp true [19,59] [32] 0 1 (by decide)) u60 60) u84 84) u124 124),Z344,Z344⟩,⟨(R u56 Z1221 56),(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2000,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2000,Z2000⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z501,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),Z501,Z501⟩,⟨Z1404,(R (zp true [21,25,28] [] 0 0 (by decide)) u22 22),Z1404,Z1404⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 26 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,25,28] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1613,(zp true [25,38,62] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u113 Z2521 113),(zp false [18,51,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 51 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1154,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),Z1154,Z1154⟩,⟨Z1873,(R (zp false [24,29] [40] 0 0 (by decide)) u94 94),Z1873,Z1873⟩,⟨Z2770,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1287,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1287,Z1287⟩,⟨(R Z2047 u111 111),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,22,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1477,(R (R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1477,Z1477⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 31 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z983 u84 84),(zp true [11,28,37] [] 0 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u92 Z1656 92),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.2.1.1.1.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z283,(m.conC 7 (by decide)),Z283,Z283⟩,⟨Z1177,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1177,Z1177⟩,⟨bk45.1.1.2.2.1,(zp false [57,63] [40] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2807,(zp false [30,57,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z389,(zp true [7,11,25] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1325,(R (R (zp true [14,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1325,Z1325⟩,⟨Z2082,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z613 u80 80),(zp true [7,31,62] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1518,(zp true [22,25,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.2.1.2,(zp false [9,54,63] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 36 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1063 u22 22),(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1771,(zp true [31,35,38] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2628,(zp false [23,33,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z320,(R (R (zp true [7,59] [16] 1 0 (by decide)) u60 60) u124 124),Z320,Z320⟩,⟨Z1194,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z1972,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1972,Z1972⟩,⟨(R u56 Z2849 56),(zp false [54,57,63] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z455,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1371,(R (R (R (zp true [19,26,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1371,Z1371⟩,⟨Z2176,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u16 Z683 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1575,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1575,Z1575⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [17,24,63] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,(zb 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u16 Z788 16),(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1601,(zp true [25,26,61] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z185,(zb 42 2 (by decide)),Z185,Z185⟩,⟨Z1137,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),Z1137,Z1137⟩,⟨Z1849,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1849,Z1849⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z349,(zp true [22,31] [32] 0 0 (by decide)),Z349,Z349⟩,⟨Z1235,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1235,Z1235⟩,⟨Z2020,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2020,Z2020⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,21,28] [] 0 0 (by decide)) u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1445 92),(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 28 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z926,(zp true [11,25,41] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1617,(zp true [25,61,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 55 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1160,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1879,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨(R Z2781 u120 120),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z366,(R (R (zp true [41,59] [32] 0 1 (by decide)) u60 60) u124 124),Z366,Z366⟩,⟨Z1302,(R (R (zp true [14,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1302,Z1302⟩,⟨(R u56 Z2052 56),(zp false [5,9,23] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1491,(R (zp true [21,37,62] [] 0 0 (by decide)) u22 22),Z1491,Z1491⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 11 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z988,(zp true [11,28,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [28,31,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2575,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z292,(zb 61 5 (by decide)),Z292,Z292⟩,⟨Z1182,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1182,Z1182⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2834 u120 120),(zp false [33,53,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z398,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u60 60) u124 124),Z398,Z398⟩,⟨(R Z1333 u28 28),(R (R (zp true [14,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u112 Z2090 112),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,37,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1525,(zp true [22,26,31] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk109.1.2.1.1.2,(zp false [17,18,30] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 37 3 (by decide)),Z147,Z147⟩,⟨Z1070,(zp true [11,41,62] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1779,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1779,Z1779⟩,⟨(R Z2652 u60 60),(zp false [23,39,63] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z328,(zp true [11,25] [16] 1 0 (by decide)),Z328,Z328⟩,⟨Z1198,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1198,Z1198⟩,⟨Z1982,(zp false [3,17,63] [] 0 0 (by decide)),Z1982,Z1982⟩,(R u56 (zu 55 0 [53,63,23] (by decide)) 56)⟩,⟨⟨Z471,(zp true [7,14,22] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R Z1385 u28 28),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2202,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨Z696,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1579,(zp true [22,37,38] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 22 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R u16 Z801 16) u48 48),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R (R u16 Z801 16) u48 48),(R (R u16 Z801 16) u48 48)⟩,⟨Z1605,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1605,Z1605⟩,⟨bk113.1.1.2.2.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 44 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1145 u94 94),(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78) u84 84) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1858,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1858,Z1858⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z353,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),Z353,Z353⟩,⟨Z1254,(zp true [14,22,28] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2029,(zp false [3,39,54] [] 0 0 (by decide)),Z2029,Z2029⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z512,(R (zp true [7,21,61] [] 0 0 (by decide)) u22 22),Z512,Z512⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,23,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 28 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z933 u84 84),(zp true [11,26,28] [] 0 0 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1622,(zp true [26,28,62] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z262,(m.conC 9 (by decide)),Z262,Z262⟩,⟨Z1164,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z1883,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1883,Z1883⟩,⟨(R Z2786 u120 120),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [59,61] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1307,(zp true [14,28,37] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u56 Z2061 56),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R u16 Z576 16),(zp true [7,26,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R (R (R (zp true [21,41,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1507,Z1507⟩,⟨bk45.1.2.2.1.1,(zp false [9,33,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z995,(zp true [11,31,61] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 62 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1186,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z1953,(zp false [3,6,23] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R Z2838 u120 120),(zp false [39,54,63] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1342,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1342,Z1342⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,51,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1532,(zp true [22,28,35] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk45.2.1.2.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 38 2 (by decide)),Z161,Z161⟩,⟨Z1083,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1083,Z1083⟩,⟨Z1784,(zp true [35,37,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R (R Z2678 u84 84) u124 124),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z332,(R (zp true [13,22] [32] 0 0 (by decide)) u78 78),Z332,Z332⟩,⟨Z1206,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1206,Z1206⟩,⟨Z1988,(zp false [3,18,51] [] 0 0 (by decide)),Z1988,Z1988⟩,(R u56 (zu 55 0 [63,39,23] (by decide)) 56)⟩,⟨⟨Z478,(zp true [7,14,31] [] 0 0 (by decide)),Z478,Z478⟩,⟨(R u92 Z1390 92),(R (R (R (zp true [19,35,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2206,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z764,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z764,Z764⟩,⟨Z1583,(zp true [22,38,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u112 Z2478 112),(zp false [17,30,63] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 25 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,22,41] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1609,(zp true [25,37,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,30,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 10 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1150,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1150,Z1150⟩,⟨Z1866,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1866,Z1866⟩,⟨(R u56 Z2746 56),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z357,(R (R (zp true [31,59] [32] 0 0 (by decide)) u60 60) u124 124),Z357,Z357⟩,⟨Z1267,(zp true [14,25,28] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2041,(zp false [3,53,57] [] 0 0 (by decide)),Z2041,Z2041⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,22,28] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1467,(R (R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1467,Z1467⟩,⟨Z2242,(zp false [9,24,57] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 29 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z959,(zp true [11,26,61] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u16 Z1635 16),(R (R (zp true [26,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z270 u22 22),(m.conC 0 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1172,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z1887,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨(R u56 Z2795 56),(zp false [30,51,63] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z382,(zp true [7,11,14] [] 0 0 (by decide)),Z382,Z382⟩,⟨Z1315,(zp true [14,28,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2076,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R u92 Z599 92),(zp true [7,28,61] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1514 u94 94),(R (zp true [21,61,62] [] 0 0 (by decide)) u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),(zp false [9,51,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1002,(zp true [11,35,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1743,(zp true [28,41,62] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk113.2.1.1.2.1,(zp false [23,30,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z309,(zb 63 5 (by decide)),Z309,Z309⟩,⟨Z1190,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1966,(zp false [3,9,51] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u56 Z2845 56),(zp false [51,57,63] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u92 Z1349 92),(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,9,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z673 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1541 u22 22),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨bk45.2.1.2.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 41 0 (by decide)),Z165,Z165⟩,⟨Z1094,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [35,41,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z336,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78) u124 124),Z336,Z336⟩,⟨(R u56 Z1210 56),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1993,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1993,Z1993⟩,(R u56 (zl 55 0 [53,51,63,39,23] (by decide)) 56)⟩,⟨⟨Z488,(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),Z488,Z488⟩,⟨(R u92 Z1395 92),(R (R (R (zp true [19,41,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,51,63] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1587,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1587,Z1587⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [17,51,54] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,(zb 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u16 Z782 16),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1592,(zp true [22,61,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u49 Z2505 49),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,(zb 41 5 (by decide)),Z178,Z178⟩,⟨Z1128,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1837,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1837,Z1837⟩,⟨bk113.2.2.1.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z346,(R (R (R (zp true [21,59] [16] 0 0 (by decide)) u22 22) u60 60) u124 124),Z346,Z346⟩,⟨(R Z1222 u22 22),(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2006,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2006,Z2006⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z505,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z505,Z505⟩,⟨Z1412,(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(zp false [9,17,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 26 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z904 u22 22),(zp true [11,25,31] [] 0 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1614,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1614,Z1614⟩,⟨Z2522,(zp false [18,51,63] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1155,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),Z1155,Z1155⟩,⟨Z1875,(R (zp false [24,29] [46] 0 0 (by decide)) u94 94),Z1875,Z1875⟩,⟨Z2778,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [37,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1292,(zp true [14,25,61] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R Z2048 u111 111),(zp false [5,6,63] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,22,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1484,(R (zp true [21,37,38] [] 0 0 (by decide)) u22 22),Z1484,Z1484⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 31 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z984 u84 84),(zp true [11,28,41] [] 0 0 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u92 Z1658 92),(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,54,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z285,(zb 61 2 (by decide)),Z285,Z285⟩,⟨Z1178,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1178,Z1178⟩,⟨Z1913,(zp false [3,5,6] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨Z2828,(zp false [33,39,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z391,(zp true [7,11,26] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1326,(zp true [14,35,61] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u112 Z2084 112),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨Z618,(zp true [7,35,37] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1520,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1520,Z1520⟩,⟨bk109.1.2.2.1.1,(zp false [9,57,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1064 u22 22),(zp true [11,38,61] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1773,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1773,Z1773⟩,⟨(R u56 Z2634 56),(zp false [23,39,51] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z321,(R (R (zp true [7,59] [32] 0 0 (by decide)) u60 60) u124 124),Z321,Z321⟩,⟨Z1195,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨Z1973,(zp false [3,17,30] [] 0 0 (by decide)),Z1973,Z1973⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨Z459,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R Z1381 u28 28),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2177,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u16 Z685 16),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1576,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1576,Z1576⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u16 Z789 16),(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1602,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1602,Z1602⟩,⟨bk113.1.1.1.1.2.2,(zp false [18,23,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 42 3 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1142 u94 94),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1850,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1850,Z1850⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z350,(R (R (zp true [25,59] [32] 0 1 (by decide)) u60 60) u124 124),Z350,Z350⟩,⟨Z1241,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1241,Z1241⟩,⟨Z2021,(zp false [3,30,39] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨Z509,(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),Z509,Z509⟩,⟨(R u92 Z1451 92),(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,18,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 28 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z927,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z927,Z927⟩,⟨Z1618,(zp true [26,28,31] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 55 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1161,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1880,(R (zp false [29,51] [46] 0 0 (by decide)) u94 94),Z1880,Z1880⟩,⟨(R Z2782 u120 120),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [41,62] [16] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1304,(zp true [14,26,62] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u56 Z2055 56),(zp false [5,9,51] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,25,61] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1492,(R (R (R (zp true [21,38,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1492,Z1492⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,30,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 33 0 (by decide)),Z88,Z88⟩,⟨Z990,(zp true [11,31,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,35,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 62 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1183,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1183,Z1183⟩,⟨Z1939,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1939,Z1939⟩,⟨(R Z2835 u120 120),(zp false [33,54,63] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [7,11,61] [] 0 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1335 92),(R (R (zp true [14,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u112 Z2093 112),(zp false [5,33,63] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,bk109.2.2.1.2.1⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u60 60) u124 124),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1526,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1526,Z1526⟩,⟨bk109.2.1.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 37 4 (by decide)),Z158,Z158⟩,⟨Z1072,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1072,Z1072⟩,⟨Z1780,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1780,Z1780⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [23,51,63] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z329,(zp true [11,41] [16] 1 0 (by decide)),Z329,Z329⟩,⟨Z1199,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1199,Z1199⟩,⟨Z1984,(zp false [3,18,23] [] 0 0 (by decide)),Z1984,Z1984⟩,(R u56 (zu 55 0 [51,63,39] (by decide)) 56)⟩,⟨⟨Z472,(zp true [7,14,25] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R u92 Z1387 92),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2203,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z724,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z724,Z724⟩,⟨Z1580,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,22,25] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1606,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1606,Z1606⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 44 3 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1146 u94 94),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1859,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1859,Z1859⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z354,(zp true [31,38] [16] 1 0 (by decide)),Z354,Z354⟩,⟨Z1255,(zp true [14,22,31] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2032,(zp false [3,39,57] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 28 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z941,(zp true [11,26,31] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1624,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1624,Z1624⟩,⟨bk113.1.2.2.1.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z265,(zb 55 4 (by decide)),Z265,Z265⟩,⟨Z1165,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z1884,(R (zp false [29,57] [40] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,⟨Z2787,(zp false [30,33,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [59,62] [16] 1 0 (by decide)) u60 60) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1312,(zp true [14,28,41] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2062,(zp false [5,18,23] [] 0 0 (by decide)),Z2062,Z2062⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z589 u28 28),(zp true [7,26,62] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1509,(R (zp true [21,41,61] [] 0 0 (by decide)) u22 22),Z1509,Z1509⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,33,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z996,(zp true [11,31,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.2.1,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 62 3 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1187,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1956,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1956,Z1956⟩,⟨(R u56 Z2841 56),(zp false [51,53,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,(R (R (R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u60 60) u84 84) u124 124),Z1343,Z1343⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,53,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1535,(zp true [22,28,37] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 8 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 38 3 (by decide)),Z162,Z162⟩,⟨Z1089,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z1089,Z1089⟩,⟨bk43.1.1.2.1.2.2,(zp true [35,38,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z333,(R (R (R (zp true [13,59] [16] 0 0 (by decide)) u60 60) u78 78) u124 124),Z333,Z333⟩,⟨Z1207,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1207,Z1207⟩,⟨Z1990,(zp false [3,18,54] [] 0 0 (by decide)),Z1990,Z1990⟩,(R u56 (zl 55 0 [54,53,51,63,39] (by decide)) 56)⟩,⟨⟨Z480,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u60 60) u124 124),Z480,Z480⟩,⟨(R u92 Z1391 92),(R (R (R (zp true [19,37,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1584,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1584,Z1584⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [17,33,63] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 25 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1610,(zp true [25,37,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,30,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 48 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1151,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z1151,Z1151⟩,⟨Z1867,(zp true [41,61,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u56 Z2748 56),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [31,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1281,(zp true [14,25,31] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R Z2043 u111 111),(zp false [3,53,63] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,22,31] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1468,(R (zp true [21,28,61] [] 0 0 (by decide)) u22 22),Z1468,Z1468⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z960,(zp true [11,26,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u16 Z1641 16),(zp true [26,38,41] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z271 u22 22),(m.conC 1 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1173,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z1888,(zp false [51,57] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2796 56),(zp false [30,53,54] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z383,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z383,Z383⟩,⟨Z1316,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1316,Z1316⟩,⟨(R u112 Z2077 112),(zp false [5,23,39] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R u92 Z605 92),(zp true [7,28,62] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1515 u94 94),(zp true [22,25,26] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1005,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1005,Z1005⟩,⟨Z1754,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,30,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z310,(zp true [7,11] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1191,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z1967,(zp false [3,9,63] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 Z2846 56),(zp false [53,54,57] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1353,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨Z676,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z676,Z676⟩,⟨Z1572,(zp true [22,28,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 41 1 (by decide)),Z166,Z166⟩,⟨Z1122,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨bk107.1.1.2.2.1.1,(zp true [35,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z340,(zp true [14,25] [16] 1 0 (by decide)),Z340,Z340⟩,⟨(R u56 Z1211 56),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1994,(zp false [3,23,30] [] 0 0 (by decide)),Z1994,Z1994⟩,bk49.2.2.2.1.1⟩,⟨⟨Z489,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z489,Z489⟩,⟨Z1397,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1397,Z1397⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,53,63] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [11,14,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1588,(zp true [22,41,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [17,53,57] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u16 Z783 16),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1599,(zp true [25,26,28] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.1.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z180,(zb 42 0 (by decide)),Z180,Z180⟩,⟨Z1133,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),Z1133,Z1133⟩,⟨Z1841,(zp true [37,38,61] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z347,(R (R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u60 60) u124 124),Z347,Z347⟩,⟨Z1229,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1229,Z1229⟩,⟨Z2017,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1440 92),(R (zp true [21,25,38] [] 0 0 (by decide)) u22 22),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z906 u22 22),(zp true [11,25,37] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1615,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1615,Z1615⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,54,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1156,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1876,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z1876,Z1876⟩,⟨Z2779,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z363,(R (R (zp true [38,59] [16] 1 0 (by decide)) u60 60) u124 124),Z363,Z363⟩,⟨Z1293,(zp true [14,26,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2049,(zp false [5,9,17] [] 0 0 (by decide)),Z2049,Z2049⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,25,26] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1489,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1489,Z1489⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 31 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z985 u84 84),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1660,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1660,Z1660⟩,⟨bk113.1.2.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z286,(zb 61 3 (by decide)),Z286,Z286⟩,⟨Z1180,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨bk109.1.1.2.1.1,(zp false [3,5,9] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2831,(zp false [33,51,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z392,(zp true [7,11,31] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1327,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1327,Z1327⟩,⟨(R u112 Z2086 112),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,35,41] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1522,(zp true [22,25,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 37 1 (by decide)),Z139,Z139⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1775,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1775,Z1775⟩,⟨(R u56 Z2640 56),(zp false [23,39,53] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z322,(R (R (zp true [7,59] [32] 0 1 (by decide)) u60 60) u124 124),Z322,Z322⟩,⟨Z1196,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1196,Z1196⟩,⟨Z1976,(zp false [3,17,51] [] 0 0 (by decide)),Z1976,Z1976⟩,(R u56 (zu 55 0 [53,51,63] (by decide)) 56)⟩,⟨⟨Z465,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z465,Z465⟩,⟨(R Z1382 u28 28),(R (R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2178,(zp false [6,23,30] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z686 16),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1577,(zp true [22,35,61] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 22 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u16 Z791 16),(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1603,(zp true [25,28,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.1.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z189,(zb 42 4 (by decide)),Z189,Z189⟩,⟨(R Z1143 u94 94),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1853,(R (R (zp true [38,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1853,Z1853⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z351,(zp true [26,41] [16] 1 0 (by decide)),Z351,Z351⟩,⟨(R (R Z1249 u84 84) u120 120),(zp true [14,22,25] [] 0 0 (by decide)),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2026,(zp false [3,30,51] [] 0 0 (by decide)),Z2026,Z2026⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 28 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z928,(zp true [11,25,61] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1620,(zp true [26,28,41] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,23,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z244,(zb 55 2 (by decide)),Z244,Z244⟩,⟨Z1162,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z1881,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1881,Z1881⟩,⟨(R Z2783 u120 120),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [41,62] [32] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1305,(zp true [14,28,31] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2056,(zp false [5,9,57] [] 0 0 (by decide)),Z2056,Z2056⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z559,(zp true [7,26,31] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1503,(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),Z1503,Z1503⟩,⟨bk45.1.2.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z992,(zp true [11,31,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 6 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1184,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨Z1943,(zp false [3,5,51] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2836 u120 120),(zp false [39,51,53] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(zp true [7,11,62] [] 0 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1336 92),(zp true [14,41,62] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2098 u120 120),(zp false [5,39,53] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1529,(zp true [22,26,61] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [17,18,51] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 38 0 (by decide)),Z159,Z159⟩,⟨Z1076,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1076,Z1076⟩,⟨Z1781,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1781,Z1781⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(zp false [23,53,63] [] 0 0 (by decide)),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z330,(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124),Z330,Z330⟩,⟨Z1200,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1200,Z1200⟩,⟨Z1985,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1985,Z1985⟩,(R u56 (zu 55 0 [51,63,23] (by decide)) 56)⟩,⟨⟨Z475,(zp true [7,14,26] [] 0 0 (by decide)),Z475,Z475⟩,⟨(R u92 Z1388 92),(R (R (R (zp true [19,31,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2204,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1581,(zp true [22,37,61] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 23 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,22,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1607,(zp true [25,35,61] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.1.2.1.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 44 4 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1147 u94 94),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1862,(zp true [38,61,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2731,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [31,59] [16] 0 0 (by decide)) u60 60) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1260,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z1260,Z1260⟩,⟨Z2035,(zp false [3,51,54] [] 0 0 (by decide)),Z2035,Z2035⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,22,25] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (zp true [21,28,37] [] 0 0 (by decide)) u22 22),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,23,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 29 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z944,(zp true [11,26,41] [] 0 0 (by decide)),Z944,Z944⟩,⟨Z1625,(zp true [26,31,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z268 u22 22),(m.conC 2 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1167,Z1167⟩,⟨Z1885,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1885,Z1885⟩,⟨(R u56 Z2790 56),(zp false [30,39,53] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1313,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1313,Z1313⟩,⟨(R u56 Z2065 56),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z593,(zp true [7,28,31] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1510,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1510,Z1510⟩,⟨bk45.1.2.1.2.1,(zp false [9,39,54] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 35 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z999,(zp true [11,35,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1731,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1731,Z1731⟩,⟨bk113.2.1.2.1.2.1,(zp false [23,30,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 62 4 (by decide)),Z300,Z300⟩,⟨Z1188,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1964,(zp false [3,9,18] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2842 56),(zp false [51,53,63] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u92 Z1347 92),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,57,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1538,(zp true [22,28,38] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 38 4 (by decide)),Z163,Z163⟩,⟨Z1091,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [35,38,59] [] 0 0 (by decide)) u60 60) u124 124),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z334,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u60 60) u78 78) u124 124),Z334,Z334⟩,⟨(R u56 Z1208 56),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1991,(zp false [3,18,57] [] 0 0 (by decide)),Z1991,Z1991⟩,(R u56 (zl 55 0 [54,53,63,39,23] (by decide)) 56)⟩,⟨⟨Z481,(zp true [7,14,61] [] 0 0 (by decide)),Z481,Z481⟩,⟨(R u92 Z1393 92),(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.2.1.1.1.1,(zp false [6,30,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1585,(zp true [22,38,61] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp false [17,39,51] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 25 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,22,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1611,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1611,Z1611⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,30,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 48 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1152,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1152,Z1152⟩,⟨Z1869,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u60 60) u124 124),Z1869,Z1869⟩,⟨(R Z2759 u22 22),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z359,(zp true [31,62] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1283,(zp true [14,25,37] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R Z2044 u111 111),(zp false [3,57,63] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,22,38] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1471,(R (zp true [21,28,62] [] 0 0 (by decide)) u22 22),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u56 (zu 63 0 [61,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z962,(zp true [11,28,31] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u16 Z1645 16),(R (R (zp true [26,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.2.2.1,(zp false [20,30,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z273 u22 22),(zb 61 0 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1175,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1175,Z1175⟩,⟨Z1889,(zp false [53,63] [40] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2797 56),(zp false [30,53,63] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z385,(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),Z385,Z385⟩,⟨Z1317,(zp true [14,31,61] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2079,(zp false [5,23,51] [] 0 0 (by decide)),Z2079,Z2079⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u92 Z607 92),(zp true [7,31,35] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1516 u94 94),(zp true [22,25,28] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.2.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1008,(zp true [11,37,61] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1755,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1755,Z1755⟩,⟨bk113.2.1.1.2.2.2,(zp false [23,30,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z315,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z315,Z315⟩,⟨Z1192,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1192,Z1192⟩,⟨Z1968,(zp false [3,17,18] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨(R u56 Z2847 56),(zp false [53,54,63] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1358 u94 94),(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2155,(zp false [6,17,63] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z679,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z679,Z679⟩,⟨Z1573,(zp true [22,28,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 41 2 (by decide)),Z167,Z167⟩,⟨Z1124,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),Z341,Z341⟩,⟨(R u56 Z1219 56),(R (R (R (zp true [14,19,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1995,(zp false [3,23,51] [] 0 0 (by decide)),Z1995,Z1995⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z499,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z499,Z499⟩,⟨Z1398,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1398,Z1398⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,57,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R u16 Z778 16),(zp true [11,14,61] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1589,(zp true [22,41,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 20 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z785 16),(R (R (R (zp true [11,19,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1600,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1600,Z1600⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z182,(zb 42 1 (by decide)),Z182,Z182⟩,⟨Z1134,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1134,Z1134⟩,⟨Z1847,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1847,Z1847⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z348,(zp true [22,28] [32] 0 0 (by decide)),Z348,Z348⟩,⟨Z1230,(R (R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1230,Z1230⟩,⟨Z2018,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1442 92),(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z908 u22 22),(zp true [11,25,38] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1616,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1616,Z1616⟩,⟨bk49.1.2.1.2.1,(zp false [18,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 53 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1158,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1877,(R (zp false [29,39] [40] 0 0 (by decide)) u94 94),Z1877,Z1877⟩,⟨Z2780,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1301,(zp true [14,26,31] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2050,(zp false [5,9,18] [] 0 0 (by decide)),Z2050,Z2050⟩,bk107.2.2.2.1.1⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,25,28] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1490,(R (zp true [21,37,61] [] 0 0 (by decide)) u22 22),Z1490,Z1490⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z986 u84 84),(zp true [11,28,61] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u92 Z1669 92),(zp true [28,31,61] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨Z2574,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z289,(zb 61 4 (by decide)),Z289,Z289⟩,⟨Z1181,(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1181,Z1181⟩,⟨bk109.1.1.2.2.1,(zp false [3,5,18] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2833,(zp false [33,53,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z395,(zp true [7,11,41] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R Z1330 u28 28),(zp true [14,37,61] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2088,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2088,Z2088⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u60 60) u124 124),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1523,(zp true [22,26,28] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 37 2 (by decide)),Z141,Z141⟩,⟨Z1068,(zp true [11,41,61] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1778,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1778,Z1778⟩,⟨(R u56 Z2647 56),(zp false [23,39,54] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z323,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z323,Z323⟩,⟨Z1197,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z1981,(zp false [3,17,54] [] 0 0 (by decide)),Z1981,Z1981⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨Z466,(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),Z466,Z466⟩,⟨(R Z1383 u28 28),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2180,(zp false [6,23,63] [] 0 0 (by decide)),Z2180,Z2180⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨Z688,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1578,(zp true [22,35,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.2.1.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 22 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u16 Z794 16),(R (R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1604,(zp true [25,31,37] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,23,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z190 u84 84),(zb 44 0 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1144,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1144,Z1144⟩,⟨Z1856,(zp true [38,41,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z352,(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u124 124),Z352,Z352⟩,⟨(R (R Z1252 u84 84) u120 120),(zp true [14,22,26] [] 0 0 (by decide)),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2028,(zp false [3,30,63] [] 0 0 (by decide)),Z2028,Z2028⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 28 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z932 u84 84),(zp true [11,25,62] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1621,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1621,Z1621⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z247,(zb 55 3 (by decide)),Z247,Z247⟩,⟨Z1163,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z1882,(R (zp false [29,54] [40] 0 0 (by decide)) u94 94),Z1882,Z1882⟩,⟨(R Z2784 u120 120),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z369,(R (R (zp true [59,61] [16] 1 0 (by decide)) u60 60) u124 124),Z369,Z369⟩,⟨Z1306,(zp true [14,28,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u56 Z2059 56),(zp false [5,9,63] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z565,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z565,Z565⟩,⟨Z1506,(R (zp true [21,38,62] [] 0 0 (by decide)) u22 22),Z1506,Z1506⟩,⟨bk45.2.1.1.1.1,(zp false [9,30,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z993,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 62 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1185,(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1185,Z1185⟩,⟨Z1950,(zp false [3,5,63] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R Z2837 u120 120),(zp false [39,53,54] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u92 Z1337 92),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,39,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(m.sepC 61 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,38,61] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1531,(zp true [22,28,31] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨Z2329,(zp false [17,18,54] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 38 1 (by decide)),Z160,Z160⟩,⟨Z1077,(zp true [11,61,62] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1782,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1782,Z1782⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [23,54,63] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z331,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),Z331,Z331⟩,⟨Z1201,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z1987,(zp false [3,18,30] [] 0 0 (by decide)),Z1987,Z1987⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨Z477,(zp true [7,14,28] [] 0 0 (by decide)),Z477,Z477⟩,⟨(R u92 Z1389 92),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2205,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2205,Z2205⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z750,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1582,(zp true [22,37,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u112 Z2475 112),(zp false [17,30,51] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,22,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1608,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1608,Z1608⟩,⟨bk113.1.2.1.1.1,(zp false [18,30,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1148,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u22 22) u78 78),Z1148,Z1148⟩,⟨Z1863,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1863,Z1863⟩,⟨Z2734,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z356,(R (R (zp true [31,59] [16] 1 0 (by decide)) u60 60) u124 124),Z356,Z356⟩,⟨Z1266,(zp true [14,25,26] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2038,(zp false [3,51,63] [] 0 0 (by decide)),Z2038,Z2038⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,22,26] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1466,(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 29 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z958,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z958,Z958⟩,⟨(R u16 Z1633 16),(R (R (zp true [26,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z269,(m.conC 8 (by decide)),Z269,Z269⟩,⟨Z1170,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1170,Z1170⟩,⟨Z1886,(R (zp false [29,57] [46] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R u56 Z2793 56),(zp false [30,39,54] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z380,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z380,Z380⟩,⟨Z1314,(zp true [14,28,61] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u56 Z2068 56),(zp false [5,18,51] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1513 u94 94),(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,51,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1001,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1001,Z1001⟩,⟨Z1742,(zp true [28,41,61] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.2.1.1,(zp false [23,30,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z308,(zb 62 5 (by decide)),Z308,Z308⟩,⟨Z1189,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1189,Z1189⟩,⟨Z1965,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1965,Z1965⟩,⟨(R u56 Z2843 56),(zp false [51,54,57] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z429,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z429,Z429⟩,⟨(R u92 Z1348 92),(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R Z665 u78 78),(zp true [7,61,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1540 u22 22),(zp true [22,28,41] [] 0 0 (by decide)),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 38 5 (by decide)),Z164,Z164⟩,⟨Z1093,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨bk107.1.1.2.1.2.2,(zp true [35,38,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2681,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z335,(R (R (R (zp true [13,59] [32] 0 0 (by decide)) u60 60) u78 78) u124 124),Z335,Z335⟩,⟨Z1209,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1209,Z1209⟩,⟨Z1992,(zp false [3,20,63] [] 0 0 (by decide)),Z1992,Z1992⟩,(R u56 (zl 55 0 [54,51,63,39,23] (by decide)) 56)⟩,⟨⟨Z484,(zp true [7,14,62] [] 0 0 (by decide)),Z484,Z484⟩,⟨(R u92 Z1394 92),(R (R (R (zp true [19,38,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,39,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [11,14,31] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1586,(zp true [22,38,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(zp false [17,51,53] [] 0 0 (by decide)),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 26 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,22,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1612,(zp true [25,38,61] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 48 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1153,(R (R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u60 60) u78 78) u124 124),Z1153,Z1153⟩,⟨Z1870,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),Z1870,Z1870⟩,⟨Z2769,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z360,(R (R (zp true [35,59] [16] 1 0 (by decide)) u60 60) u124 124),Z360,Z360⟩,⟨Z1286,(zp true [14,25,38] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R Z2046 u111 111),(zp false [5,6,23] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1472,(R (R (R (zp true [21,31,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1472,Z1472⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (R (zl 63 0 [62,61,59,47,31] (by decide)) u48 48) u60 60)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 31 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z980,(zp true [11,28,35] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R Z1647 u28 28),(R (R (zp true [26,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,33,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z276,(zb 61 1 (by decide)),Z276,Z276⟩,⟨Z1176,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨Z1890,(zp false [54,63] [40] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2804,(zp false [30,54,63] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z386,(zp true [7,11,22] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1324,(zp true [14,31,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u112 Z2080 112),(zp false [5,23,54] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1517 u94 94),(zp true [22,25,31] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.1.1,(zp false [9,53,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 36 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1042,(zp true [11,38,41] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1756,(zp true [31,35,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z318,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),Z318,Z318⟩,⟨Z1193,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z1969,(zp false [3,17,23] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u56 Z2848 56),(zp false [53,57,63] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1360,(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1360,Z1360⟩,⟨Z2175,(zp false [6,18,63] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1574,(zp true [22,31,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(zp false [17,24,57] [] 0 0 (by decide)),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 41 3 (by decide)),Z172,Z172⟩,⟨Z1125,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1125,Z1125⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z343,(R (R (R (zp true [19,59] [16] 1 0 (by decide)) u60 60) u84 84) u124 124),Z343,Z343⟩,⟨(R u56 Z1220 56),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1996,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z500,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z500,Z500⟩,⟨Z1403,(R (R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u60 60) u124 124),Z1403,Z1403⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u16 Z779 16),(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1590,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1590,Z1590⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,54,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
