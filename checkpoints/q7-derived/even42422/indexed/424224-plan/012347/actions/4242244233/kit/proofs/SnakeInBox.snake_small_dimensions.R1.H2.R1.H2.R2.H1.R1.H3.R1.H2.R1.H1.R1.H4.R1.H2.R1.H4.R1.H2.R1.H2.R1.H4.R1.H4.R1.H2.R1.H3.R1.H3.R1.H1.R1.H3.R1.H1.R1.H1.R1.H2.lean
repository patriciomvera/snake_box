import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26126 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202101) (lf 3589) (lf 3589)) (node (lf 5299825683971458054) (lf 47737896) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 6020685853485730830) (lf 16797532743742) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64874163) (lf 9023992073611324) (lf 64874163) (lf 64874163))) (node (node (lf 20573393543) (lf 83514) (lf 20573393543) (lf 20573393543)) (node (lf 16654319568018) (lf 27669328942) (lf 16654319568018) (lf 16654319568018)) (node (lf 126615) (lf 6626912825795596) (lf 126615) (lf 126615)) (lf 34559355625)) (node (node (lf 4464137) (lf 34129116176) (lf 4464137) (lf 4464137)) (node (lf 16255314473) (lf 33876932686) (lf 16255314473) (lf 16255314473)) (node (lf 118435) (lf 6626091413294116) (lf 118435) (lf 118435)) (lf 197891)) (node (node (lf 14955029) (lf 52465692) (lf 14955029) (lf 14955029)) (node (lf 8036632260609156) (lf 14525085546532) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28087851) (lf 8597928898754602) (lf 28087851) (lf 28087851)) (lf 207161))) (node (node (node (lf 99979) (lf 219517) (lf 99979) (lf 99979)) (node (lf 10421728490834952) (lf 65073192) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 15187876369) (lf 6624438387743752) (lf 15187876369) (lf 15187876369)) (lf 33484564181)) (node (node (lf 53287563) (lf 66160252) (lf 53287563) (lf 53287563)) (node (lf 7664323093) (lf 33855430702) (lf 7664323093) (lf 7664323093)) (node (lf 42571) (lf 6274244736994318) (lf 42571) (lf 42571)) (lf 66975467)) (node (node (lf 54862473) (lf 12392631134232) (lf 54862473) (lf 54862473)) (node (lf 16793237021) (lf 15347295998984) (lf 16793237021) (lf 16793237021)) (node (lf 30722597) (lf 7331290688813092) (lf 30722597) (lf 30722597)) (lf 203021)) (node (node (lf 41760395) (lf 21221625886) (lf 41760395) (lf 41760395)) (node (lf 31327621831) (lf 17622160179238) (lf 31327621831) (lf 31327621831)) (node (lf 12814822679300172) (lf 7331430006815794) (lf 12814822679300172) (lf 12814822679300172)) (lf 204101))) (node (node (node (lf 39129733) (lf 42753052) (lf 39129733) (lf 39129733)) (node (lf 49633933) (lf 34136456238) (lf 49633933) (lf 49633933)) (node (lf 124627) (lf 14311925772296) (lf 124627) (lf 124627)) (lf 8883330578753716)) (node (node (lf 27552717451) (lf 8736601314180112) (lf 27552717451) (lf 27552717451)) (node (lf 32932981413) (lf 47739958) (lf 32932981413) (lf 32932981413)) (node (lf 128667) (lf 9020137608869902) (lf 128667) (lf 128667)) (lf 9024618900871356)) (node (node (lf 4973805503337735172) (lf 39875608) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 17062196783) (lf 15347297047564) (lf 17062196783) (lf 17062196783)) (node (lf 31247911) (lf 6697285060158502) (lf 31247911) (lf 31247911)) (lf 217375)) (node (node (lf 8141337) (lf 24200636446) (lf 8141337) (lf 8141337)) (node (lf 20748875) (lf 16795916888106) (lf 20748875) (lf 20748875)) (node (lf 17075330663) (lf 15968447265848) (lf 17075330663) (lf 17075330663)) (lf 212309))) (node (node (node (lf 52236935) (lf 33874049064) (lf 52236935) (lf 52236935)) (node (lf 10629947297647630) (lf 54089806) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 60999) (lf 8599298724896776) (lf 60999) (lf 60999)) (lf 127609)) (node (node (lf 21378702987) (lf 17474107497488) (lf 21378702987) (lf 21378702987)) (node (lf 5588619561848556566) (lf 65073210) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 114335) (lf 8597238751192084) (lf 114335) (lf 114335)) (lf 34290392767)) (node (node (lf 77335) (lf 33855393820) (lf 77335) (lf 77335)) (node (lf 35395) (lf 15347297571854) (lf 35395) (lf 35395)) (node (lf 16267907625) (lf 7331428396203046) (lf 16267907625) (lf 16267907625)) (lf 203051)) (node (node (lf 5263726380768838660) (lf 33331146792) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 31864494795) (lf 14526165583932) (lf 31864494795) (lf 31864494795)) (node (lf 15195757137) (lf 9020281221839932) (lf 15195757137) (lf 15195757137)) (lf 202089)))) (node (node (node (node (lf 4650039322884967428) (lf 211321) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30913938566) (lf 34124362792) (lf 30913938566) (lf 30913938566)) (node (lf 8389164252632206) (lf 15972903735376) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16271074901) (lf 9023992342046782) (lf 16271074901) (lf 16271074901))) (node (node (lf 27017945737) (lf 52528712) (lf 27017945737) (lf 27017945737)) (node (lf 7664330277) (lf 53516334) (lf 7664330277) (lf 7664330277)) (node (lf 31765077) (lf 6909074999375884) (lf 31765077) (lf 31765077)) (lf 17625670871256)) (node (node (lf 10876099081) (lf 12389920552984) (lf 10876099081) (lf 10876099081)) (node (lf 10985778093516840) (lf 33878505556) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 124611) (lf 9018903611069476) (lf 124611) (lf 124611)) (lf 201987)) (node (node (lf 29165431433) (lf 54041628) (lf 29165431433) (lf 29165431433)) (node (lf 27038279) (lf 15352403632164) (lf 27038279) (lf 27038279)) (node (lf 62248619) (lf 13080607617074) (lf 62248619) (lf 62248619)) (lf 219451))) (node (node (node (lf 68101) (lf 213375) (lf 68101) (lf 68101)) (node (lf 31452124834) (lf 33855430696) (lf 31452124834) (lf 31452124834)) (node (lf 11829656494837776) (lf 6695219449309192) (lf 11829656494837776) (lf 11829656494837776)) (lf 34022484709)) (node (node (lf 44906123) (lf 6343651677450256) (lf 44906123) (lf 44906123)) (node (lf 15719492133) (lf 8738255413472308) (lf 15719492133) (lf 15719492133)) (node (lf 113363) (lf 9018625780370446) (lf 113363) (lf 113363)) (lf 17346910781)) (node (node (lf 13383187) (lf 17065555587096) (lf 13383187) (lf 13383187)) (node (lf 11126790997698588) (lf 15349980363784) (lf 11126790997698588) (lf 11126790997698588)) (node (lf 61196997) (lf 8597928093448228) (lf 61196997) (lf 61196997)) (lf 206095)) (node (node (lf 16005645) (lf 23126891550) (lf 16005645) (lf 16005645)) (node (lf 31325522569) (lf 14525087119402) (lf 31325522569) (lf 31325522569)) (node (lf 34019333805) (lf 8319478650687538) (lf 34019333805) (lf 34019333805)) (lf 214345))) (node (node (node (lf 43326085) (lf 83484) (lf 43326085) (lf 43326085)) (node (lf 31859235469) (lf 24204337204) (lf 31859235469) (lf 31859235469)) (node (lf 15725791765) (lf 6909074462504968) (lf 15725791765) (lf 15725791765)) (lf 31780407)) (node (node (lf 27560057477) (lf 13763241594896) (lf 27560057477) (lf 27560057477)) (node (lf 16792832795812) (lf 8880504999811126) (lf 16792832795812) (lf 16792832795812)) (node (lf 24422941) (lf 6274108103346196) (lf 24422941) (lf 24422941)) (lf 9024618093459644)) (node (node (lf 24333593235) (lf 28494047256) (lf 24333593235) (lf 24333593235)) (node (lf 17062194719) (lf 15349712975884) (lf 17062194719) (lf 17062194719)) (node (lf 64869095) (lf 13078997004326) (lf 64869095) (lf 64869095)) (lf 202021)) (node (node (lf 18979) (lf 21235790878) (lf 18979) (lf 18979)) (node (lf 54367883) (lf 15972895871026) (lf 54367883) (lf 54367883)) (node (lf 17074789935) (lf 17617720998968) (lf 17074789935) (lf 17074789935)) (lf 218455))) (node (node (node (lf 52252295) (lf 100012) (lf 52252295) (lf 52252295)) (node (lf 88208) (lf 88176) (lf 88208) (lf 88208)) (node (lf 114393) (lf 6624851241478156) (lf 114393) (lf 114393)) (lf 16271069753)) (node (node (lf 27824824975) (lf 7191375148781584) (lf 27824824975) (lf 27824824975)) (node (lf 13081309170838) (lf 14045646198856) (lf 13081309170838) (lf 13081309170838)) (node (lf 54887) (lf 14313536385044) (lf 54887) (lf 54887)) (lf 9024755801373886)) (node (node (lf 41759383) (lf 24441805852) (lf 41759383) (lf 41759383)) (node (lf 104131) (lf 15349981936654) (lf 104131) (lf 104131)) (node (lf 33481412297) (lf 9020278269049894) (lf 33481412297) (lf 33481412297)) (lf 216367)) (node (node (lf 30783392389) (lf 27669322792) (lf 30783392389) (lf 30783392389)) (node (lf 29717011085) (lf 16246165788732) (lf 29717011085) (lf 29717011085)) (node (lf 17343765097) (lf 9020693538703420) (lf 17343765097) (lf 17343765097)) (lf 200045)))) (node (node (node (node (lf 83589) (lf 217465) (lf 83589) (lf 83589)) (node (lf 14103629349) (lf 17344184225832) (lf 14103629349) (lf 14103629349)) (node (lf 10892384841) (lf 16386432490600) (lf 10892384841) (lf 10892384841)) (node (lf 16271059509) (lf 9023582441102416) (lf 16271059509) (lf 16271059509))) (node (node (lf 13764334260868) (lf 55658068) (lf 13764334260868) (lf 13764334260868)) (node (lf 8201201173) (lf 27678252078) (lf 8201201173) (lf 8201201173)) (node (lf 31765017) (lf 8386818638116876) (lf 31765017) (lf 31765017)) (lf 128635)) (node (node (lf 38084237) (lf 21246262296) (lf 38084237) (lf 38084237)) (node (lf 8471737899) (lf 66649200) (lf 8471737899) (lf 8471737899)) (node (lf 28627557) (lf 8386134664569892) (lf 28627557) (lf 28627557)) (lf 209815)) (node (node (lf 14863981684872) (lf 57372) (lf 14863981684872) (lf 14863981684872)) (node (lf 60661447) (lf 17622159654948) (lf 60661447) (lf 60661447)) (node (lf 65918635) (lf 16379155083314) (lf 65918635) (lf 65918635)) (lf 203069))) (node (node (node (lf 18092549) (lf 221567) (lf 18092549) (lf 18092549)) (node (lf 45438629) (lf 17488603052072) (lf 45438629) (lf 45438629)) (node (lf 28105347729) (lf 6626087655197704) (lf 28105347729) (lf 28105347729)) (lf 33484556981)) (node (node (lf 10342375949) (lf 19337852944) (lf 10342375949) (lf 10342375949)) (node (lf 5552520258378024980) (lf 27427641396) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 114379) (lf 12938336301070) (lf 114379) (lf 114379)) (lf 6849983639570135100)) (node (node (lf 47001235) (lf 14588952206360) (lf 47001235) (lf 47001235)) (node (lf 66419373) (lf 16247762769928) (lf 66419373) (lf 66419373)) (node (lf 62245541) (lf 8386959298296868) (lf 62245541) (lf 62245541)) (lf 206101)) (node (node (lf 16530959) (lf 17340435068958) (lf 16530959) (lf 16530959)) (node (lf 31329718921) (lf 14526160865322) (lf 31329718921) (lf 31329718921)) (node (lf 31869737645) (lf 13494268229688) (lf 31869737645) (lf 31869737645)) (lf 215373))) (node (node (node (lf 51726981) (lf 42753064) (lf 51726981) (lf 51726981)) (node (lf 14910510631) (lf 88122) (lf 14910510631) (lf 14910510631)) (node (lf 8600134121530564) (lf 8386818101245960) (lf 8600134121530564) (lf 8600134121530564)) (lf 65400551)) (node (node (lf 14041895736452) (lf 17336668016656) (lf 14041895736452) (lf 14041895736452)) (node (lf 8470687283) (lf 33333768246) (lf 8470687283) (lf 8470687283)) (node (lf 58043085) (lf 8596276678510612) (lf 58043085) (lf 58043085)) (lf 6886012574026480702)) (node (node (lf 28628560517) (lf 34131213336) (lf 28628560517) (lf 28628560517)) (node (lf 66944671) (lf 15972885909516) (lf 66944671) (lf 66944671)) (node (lf 62770855) (lf 6697972254930982) (lf 62770855) (lf 62770855)) (lf 197927)) (node (node (lf 84643) (lf 27690310686) (lf 84643) (lf 84643)) (node (lf 14651005509) (lf 29979867192) (lf 14651005509) (lf 14651005509)) (node (lf 17486886587598) (lf 17620136927288) (lf 17486886587598) (lf 17486886587598)) (lf 218459))) (node (node (node (lf 9808650761) (lf 33865660462) (lf 9808650761) (lf 9808650761)) (node (lf 5514450355327091730) (lf 33331146864) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 108231) (lf 11426238319628) (lf 108231) (lf 108231)) (lf 6777925770117435448)) (node (node (lf 14175577117830) (lf 7262018771392528) (lf 14175577117830) (lf 14175577117830)) (node (lf 16930540702870) (lf 33875359816) (lf 16930540702870) (lf 16930540702870)) (node (lf 118501) (lf 6909076073117716) (lf 118501) (lf 118501)) (lf 17347443313)) (node (node (lf 48049811) (lf 29383708) (lf 48049811) (lf 48049811)) (node (lf 5840189336398889988) (lf 16797520160782) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31333140680) (lf 6626916852327466) (lf 31333140680) (lf 31333140680)) (lf 219445)) (node (node (lf 15692243223684) (lf 24174422056) (lf 15692243223684) (lf 15692243223684)) (node (lf 7754883078391948) (lf 16797532219452) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 6633810031209926736) (lf 9021518172430396) (lf 6633810031209926736) (lf 6633810031209926736)) (lf 209261)))) (node (node (node (node (lf 83591) (lf 212349) (lf 83591) (lf 83591)) (node (lf 7661177353) (lf 17482429013032) (lf 7661177353) (lf 7661177353)) (node (lf 10892382737) (lf 17624188387438) (lf 10892382737) (lf 10892382737)) (lf 6705586425683814452)) (node (node (lf 11279883) (lf 99952) (lf 11279883) (lf 11279883)) (node (lf 15717393941) (lf 57390) (lf 15717393941) (lf 15717393941)) (node (lf 65385161) (lf 9023573314296844) (lf 65385161) (lf 65385161)) (lf 66976507)) (node (node (lf 54862479) (lf 14176633770008) (lf 54862479) (lf 54862479)) (node (lf 5660817894048289818) (lf 28364553770) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 30726757) (lf 14315683868708) (lf 30726757) (lf 30726757)) (lf 206089)) (node (node (lf 8141339) (lf 33855430684) (lf 8141339) (lf 8141339)) (node (lf 14112033289) (lf 15349719791654) (lf 14112033289) (lf 14112033289)) (node (lf 16806894187) (lf 8175717504284722) (lf 16806894187) (lf 16806894187)) (lf 222127))) (node (node (node (lf 9710085) (lf 51191824) (lf 9710085) (lf 9710085)) (node (lf 31855040165) (lf 27693980718) (lf 31855040165) (lf 31855040165)) (node (lf 108115) (lf 7330049980126216) (lf 108115) (lf 108115)) (lf 34021419701)) (node (node (lf 9434638162336266) (lf 10877015178256) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 24340417173) (lf 33333243956) (lf 24340417173) (lf 24340417173)) (node (lf 128723) (lf 7331287736023054) (lf 128723) (lf 128723)) (lf 34023004861)) (node (node (lf 7121154581) (lf 12389936293912) (lf 7121154581) (lf 7121154581)) (node (lf 8471211567) (lf 15344344246284) (lf 8471211567) (lf 8471211567)) (node (lf 118375) (lf 6696735304340518) (lf 118375) (lf 118375)) (lf 220445)) (node (node (lf 15277104901262) (lf 41442334) (lf 15277104901262) (lf 15277104901262)) (node (lf 8177644761352328) (lf 16246161070122) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16317982808236) (lf 16380497262648) (lf 16317982808236) (lf 16317982808236)) (lf 216399))) (node (node (node (lf 10228231) (lf 26220194856) (lf 10228231) (lf 10228231)) (node (lf 8468057615) (lf 52516936) (lf 8468057615) (lf 8468057615)) (node (lf 8600133718083732) (lf 7331836686534664) (lf 8600133718083732) (lf 8600133718083732)) (lf 66973415)) (node (node (lf 10611335695) (lf 12526286298128) (lf 10611335695) (lf 10611335695)) (node (lf 5586648824694721558) (lf 52465722) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 65119) (lf 6626364143719444) (lf 65119) (lf 65119)) (lf 34560931567)) (node (node (lf 14588969297028) (lf 24441802780) (lf 14588969297028) (lf 14588969297028)) (node (lf 67468989) (lf 17622153363468) (lf 67468989) (lf 67468989)) (node (lf 15194181161) (lf 8316453383075878) (lf 15194181161) (lf 15194181161)) (lf 208167)) (node (node (lf 84517) (lf 33864349726) (lf 84517) (lf 84517)) (node (lf 14649952781) (lf 32002333752) (lf 14649952781) (lf 14649952781)) (node (lf 34154073294) (lf 17624968783928) (lf 34154073294) (lf 34154073294)) (lf 202083))) (node (node (node (lf 4758337232222555140) (lf 47793718) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32662973107) (lf 47212590) (lf 32662973107) (lf 32662973107)) (node (lf 126687) (lf 9018625511934988) (lf 126687) (lf 126687)) (lf 6777925769845846072)) (node (node (lf 74257) (lf 28491950096) (lf 74257) (lf 74257)) (node (lf 7664849433) (lf 53534796) (lf 7664849433) (lf 7664849433)) (node (lf 117411) (lf 9020138414176276) (lf 117411) (lf 117411)) (lf 67501821)) (node (node (lf 6414433838244998) (lf 47737884) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 28641168005) (lf 15346766466084) (lf 28641168005) (lf 28641168005)) (node (lf 29153899) (lf 7331291494119466) (lf 29153899) (lf 29153899)) (lf 220471)) (node (node (lf 13838864935) (lf 17341499861032) (lf 13838864935) (lf 13838864935)) (node (lf 8318658068973708) (lf 15971288404030) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 12956660217204816) (lf 9023167439884348) (lf 12956660217204816) (lf 12956660217204816)) (lf 216433))))) (node (node (node (node (node (lf 5637) (lf 205173) (lf 5637) (lf 5637)) (node (lf 31052353159) (lf 17066889341992) (lf 31052353159) (lf 31052353159)) (node (lf 32132931215) (lf 17620555857982) (lf 32132931215) (lf 32132931215)) (node (lf 65922739) (lf 8177093504442430) (lf 65922739) (lf 65922739))) (node (node (lf 27017941639) (lf 99898) (lf 27017941639) (lf 27017941639)) (node (lf 16654588003474) (lf 29742) (lf 16654588003474) (lf 16654588003474)) (node (lf 8670640303869078) (lf 6697281570497548) (lf 8670640303869078) (lf 8670640303869078)) (lf 33484559065)) (node (node (lf 10876100105) (lf 17474107531280) (lf 10876100105) (lf 10876100105)) (node (lf 16255314457) (lf 34145369166) (lf 16255314457) (lf 16255314457)) (node (lf 124651) (lf 6696460157996068) (lf 124651) (lf 124651)) (lf 199555)) (node (node (lf 7656974857) (lf 26872942620) (lf 7656974857) (lf 7656974857)) (node (lf 8036632797480068) (lf 15349719267364) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62773995) (lf 9020141366966314) (lf 62773995) (lf 62773995)) (lf 210235))) (node (node (node (lf 83603) (lf 221565) (lf 83603) (lf 83603)) (node (lf 10492233332311050) (lf 66123816) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 15187874321) (lf 7328125834763272) (lf 15187874321) (lf 15187874321)) (lf 33484564149)) (node (node (lf 40705675) (lf 66668158) (lf 40705675) (lf 40705675)) (node (lf 15718443557) (lf 34124390446) (lf 15718443557) (lf 15718443557)) (node (lf 63051) (lf 6626088460504078) (lf 63051) (lf 63051)) (lf 129661)) (node (node (lf 14313150027912) (lf 23125324824) (lf 14313150027912) (lf 14313150027912)) (node (lf 16793233949) (lf 15348369744904) (lf 16793233949) (lf 16793233949)) (node (lf 26511909) (lf 8175715625236516) (lf 26511909) (lf 26511909)) (lf 204045)) (node (node (lf 21247108234) (lf 14177439076382) (lf 21247108234) (lf 21247108234)) (node (lf 31325523593) (lf 14523744937002) (lf 31325523593) (lf 31325523593)) (node (lf 12815647716463692) (lf 8316592432643122) (lf 12815647716463692) (lf 12815647716463692)) (lf 206149))) (node (node (node (lf 43324037) (lf 24470383644) (lf 43324037) (lf 43324037)) (node (lf 62225069) (lf 13768099663924) (lf 62225069) (lf 62225069)) (node (lf 108179) (lf 16785836371976) (lf 108179) (lf 108179)) (lf 8883537139837108)) (node (node (lf 27560057483) (lf 19339431952) (lf 27560057483) (lf 27560057483)) (node (lf 32932981397) (lf 17066889344054) (lf 32932981397) (lf 32932981397)) (node (lf 8811378329097370) (lf 9021511998414862) (lf 8811378329097370) (lf 8811378329097370)) (lf 9024618900863164)) (node (node (lf 4974933052512019460) (lf 26883428376) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 17062196767) (lf 15348370793484) (lf 17062196767) (lf 17062196767)) (node (lf 27037223) (lf 8315766188303398) (lf 27037223) (lf 27037223)) (lf 218399)) (node (node (lf 8141329) (lf 24469072926) (lf 8141329) (lf 8141329)) (node (lf 5948486421909898250) (lf 17620550615082) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 17075330639) (lf 16243326221368) (lf 17075330639) (lf 17075330639)) (lf 214357))) (node (node (node (lf 39657095) (lf 27425588812) (lf 39657095) (lf 39657095)) (node (lf 10633247847109670) (lf 17070124232782) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 60951) (lf 9021511193108488) (lf 60951) (lf 60951)) (lf 16271600185)) (node (node (lf 27821153931) (lf 24196966416) (lf 27821153931) (lf 27821153931)) (node (lf 25683650215) (lf 66123834) (lf 25683650215) (lf 25683650215)) (node (lf 52837) (lf 9019451219403796) (lf 52837) (lf 52837)) (lf 9024756340350174)) (node (node (lf 14430743) (lf 45112348) (lf 14430743) (lf 14430743)) (node (lf 38467) (lf 29967806478) (lf 38467) (lf 38467)) (node (lf 6489413298765219880) (lf 8175853332626470) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 204075)) (node (node (lf 10280715586651140) (lf 24172846120) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 29717011141) (lf 14527776202812) (lf 29717011141) (lf 29717011141)) (node (lf 17343766121) (lf 7331843665856572) (lf 17343766121) (lf 17343766121)) (lf 207209)))) (node (node (node (node (lf 69253) (lf 213369) (lf 69253) (lf 69253)) (node (lf 15829951136902) (lf 14045636759592) (lf 15829951136902) (lf 15829951136902)) (node (lf 8389164252630158) (lf 17620560576592) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16807945813) (lf 8389851421921360) (lf 16807945813) (lf 16807945813))) (node (node (lf 10464723799172) (lf 53577292) (lf 10464723799172) (lf 10464723799172)) (node (lf 7664330261) (lf 17069842143278) (lf 7664330261) (lf 7664330261)) (node (lf 23374361) (lf 7331287467587596) (lf 23374361) (lf 23374361)) (lf 17144231350488)) (node (node (lf 21242381) (lf 39860248) (lf 21242381) (lf 21242381)) (node (lf 10985778093516824) (lf 34146942036) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 100003) (lf 12254093272100) (lf 100003) (lf 100003)) (lf 203659)) (node (node (lf 20574709896) (lf 27678252060) (lf 20574709896) (lf 20574709896)) (node (lf 27041351) (lf 15972892200996) (lf 27041351) (lf 27041351)) (node (lf 65920747) (lf 13492926050354) (lf 65920747) (lf 65920747)) (lf 220475))) (node (node (node (lf 3412485) (lf 215423) (lf 3412485) (lf 3412485)) (node (lf 16103487915146) (lf 34124390440) (lf 16103487915146) (lf 16103487915146)) (node (lf 28105874121) (lf 7328538151626760) (lf 28105874121) (lf 28105874121)) (lf 34022484693)) (node (node (lf 53302923) (lf 20438855696) (lf 53302923) (lf 53302923)) (node (lf 15719492117) (lf 8878992902876212) (lf 15719492117) (lf 15719492117)) (node (lf 113355) (lf 6626363338413070) (lf 113355) (lf 113355)) (lf 17346902589)) (node (node (lf 39660179) (lf 17477872450584) (lf 39660179) (lf 39660179)) (node (lf 21732013664284) (lf 14527762571272) (lf 21732013664284) (lf 21732013664284)) (node (lf 61196965) (lf 9020140561659940) (lf 61196965) (lf 61196965)) (lf 208143)) (node (node (lf 8194894349) (lf 23126897694) (lf 8194894349) (lf 8194894349)) (node (lf 31329723081) (lf 15349720840234) (lf 31329723081) (lf 31329723081)) (node (lf 31871310509) (lf 9023166097707058) (lf 31871310509) (lf 31871310509)) (lf 218441))) (node (node (node (lf 51714693) (lf 99868) (lf 51714693) (lf 51714693)) (node (lf 8316454338906252) (lf 17066634571828) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 6128138514200037396) (lf 7331286930716680) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33353271)) (node (node (lf 11839114384516) (lf 14175560028176) (lf 11839114384516) (lf 11839114384516)) (node (lf 16792832795796) (lf 27696602166) (lf 16792832795796) (lf 16792832795796)) (node (lf 32815693) (lf 11289873106964) (lf 32815693) (lf 32815693)) (lf 130687)) (node (node (lf 28628560531) (lf 39903256) (lf 28628560531) (lf 28628560531)) (node (lf 17062190623) (lf 14525347691532) (lf 17062190623) (lf 17062190623)) (node (lf 61198023) (lf 15965226037286) (lf 61198023) (lf 61198023)) (lf 204069)) (node (node (lf 20003) (lf 17475986551838) (lf 20003) (lf 20003)) (node (lf 105037) (lf 16247773780018) (lf 105037) (lf 105037)) (node (lf 6597218146260130862) (lf 17618526308408) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 210267))) (node (node (node (lf 70153) (lf 83502) (lf 70153) (lf 70153)) (node (lf 91699) (lf 65099896) (lf 91699) (lf 91699)) (node (lf 111303) (lf 9017388561344524) (lf 111303) (lf 111303)) (lf 16271061561)) (node (node (lf 27824823947) (lf 7261743893483536) (lf 27824823947) (lf 27824823947)) (node (lf 16930540709030) (lf 14183085153352) (lf 16930540709030) (lf 16930540709030)) (node (lf 58983) (lf 16787446984724) (lf 58983) (lf 58983)) (lf 8989227831901374)) (node (node (lf 40185479) (lf 15227932) (lf 40185479) (lf 40185479)) (node (lf 100933) (lf 15972886433806) (lf 100933) (lf 100933)) (node (lf 33481411273) (lf 9023164487094310) (lf 33481411273) (lf 33481411273)) (lf 197939)) (node (node (lf 12392634598532) (lf 23592) (lf 12392634598532) (lf 12392634598532)) (node (lf 31864494733) (lf 16247776401468) (lf 31864494733) (lf 31864494733)) (node (lf 15195230801) (lf 8177093236006972) (lf 15195230801) (lf 15195230801)) (lf 203117)))) (node (node (node (node (lf 99973) (lf 199555) (lf 99973) (lf 99973)) (node (lf 7661178377) (lf 53516328) (lf 7661178377) (lf 7661178377)) (node (lf 15187877453) (lf 16386969361516) (lf 15187877453) (lf 15187877453)) (node (lf 16807938645) (lf 9023448223373416) (lf 16807938645) (lf 16807938645))) (node (node (lf 71179) (lf 55617603) (lf 71179) (lf 71179)) (node (lf 15719492147) (lf 17482429013038) (lf 15719492147) (lf 15719492147)) (node (lf 56994505) (lf 9020137340434444) (lf 56994505) (lf 56994505)) (lf 33356411)) (node (node (lf 28089589389) (lf 20413173784) (lf 28089589389) (lf 28089589389)) (node (lf 8202774059) (lf 33887942776) (lf 8202774059) (lf 8202774059)) (node (lf 30724709) (lf 8597240898675748) (lf 30724709) (lf 30724709)) (lf 198921)) (node (node (lf 29031214216) (lf 65073180) (lf 29031214216) (lf 29031214216)) (node (lf 54365831) (lf 14522670142502) (lf 54365831) (lf 54365831)) (node (lf 61707947) (lf 16791473516594) (lf 61707947) (lf 61707947)) (lf 205117))) (node (node (node (lf 5511685) (lf 37766672) (lf 5511685) (lf 5511685)) (node (lf 49633963) (lf 24472742958) (lf 49633963) (lf 49633963)) (node (lf 28105611408) (lf 6696456399899656) (lf 28105611408) (lf 28105611408)) (lf 33484548789)) (node (node (lf 9431338016052228) (lf 19339425808) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 25414690469) (lf 8880504731375668) (lf 25414690469) (lf 25414690469)) (node (lf 128735) (lf 16374323245070) (lf 128735) (lf 128735)) (lf 6849983639568037948)) (node (node (lf 47003283) (lf 39869464) (lf 47003283) (lf 47003283)) (node (lf 34006723245) (lf 16385201724424) (lf 34006723245) (lf 34006723245)) (node (lf 64342725) (lf 9020278000614436) (lf 64342725) (lf 64342725)) (lf 212253)) (node (node (lf 5155429569463331854) (lf 17477874023454) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8177645701663940) (lf 14527771484202) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34019318445) (lf 14318905096248) (lf 34019318445) (lf 34019318445)) (lf 216397))) (node (node (node (lf 6907426824589445) (lf 24201947176) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8468059663) (lf 45146170) (lf 8468059663) (lf 8468059663)) (node (lf 7755433910044820) (lf 9020136803563528) (lf 7755433910044820) (lf 7755433910044820)) (lf 65400503)) (node (node (lf 14041896524420) (lf 17474107494416) (lf 14041896524420) (lf 14041896524420)) (node (lf 7664854567) (lf 33870641206) (lf 7664854567) (lf 7664854567)) (node (lf 66435797) (lf 6626089265810452) (lf 66435797) (lf 66435797)) (lf 6886012573489609790)) (node (node (lf 28635902613) (lf 41434140) (lf 28635902613) (lf 28635902613)) (node (lf 34275683999) (lf 16247763818508) (lf 34275683999) (lf 34275683999)) (node (lf 64868007) (lf 6909078489036838) (lf 64868007) (lf 64868007)) (lf 200999)) (node (node (lf 85667) (lf 28495620126) (lf 85667) (lf 85667)) (node (lf 10891856397) (lf 29980392504) (lf 10891856397) (lf 10891856397)) (node (lf 34154075366) (lf 17623358165048) (lf 34154075366) (lf 34154075366)) (lf 207763))) (node (node (node (lf 9808654857) (lf 33874049070) (lf 9808654857) (lf 9808654857)) (node (lf 5516420955310679586) (lf 17488078240888) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 126675) (lf 6626088192068620) (lf 126675) (lf 126675)) (lf 6777925770117427256)) (node (node (lf 14177456430730) (lf 27418204176) (lf 14177456430730) (lf 14177456430730)) (node (lf 7664855593) (lf 34143796296) (lf 7664855593) (lf 7664855593)) (node (lf 120549) (lf 8175713477752852) (lf 120549) (lf 120549)) (lf 17347441265)) (node (node (lf 41758343) (lf 34124356636) (lf 41758343) (lf 41758343)) (node (lf 5840189336935760900) (lf 17622153887758) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 33347194056) (lf 12942094397482) (lf 33347194056) (lf 33347194056)) (lf 213303)) (node (node (lf 8034429470852228) (lf 47212584) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8317833031813260) (lf 17617452574268) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 12956660217206888) (lf 8319479992864828) (lf 12956660217206888) (lf 12956660217206888)) (lf 205711)))) (node (node (node (node (lf 99975) (lf 213919) (lf 99975) (lf 99975)) (node (lf 14107824677) (lf 55617576) (lf 14107824677) (lf 14107824677)) (node (lf 15187877393) (lf 17624993693812) (lf 15187877393) (lf 15187877393)) (lf 6705727163172169780)) (node (node (lf 19682827) (lf 65095288) (lf 19682827) (lf 19682827)) (node (lf 8202250789) (lf 65073198) (lf 8202250789) (lf 8202250789)) (node (lf 56988313) (lf 6625951021549582) (lf 56988313) (lf 56988313)) (lf 66451187)) (node (node (lf 38083209) (lf 14588952203288) (lf 38083209) (lf 38083209)) (node (lf 96829) (lf 15343269451784) (lf 96829) (lf 96829)) (node (lf 28625477) (lf 16377276035108) (lf 28625477) (lf 28625477)) (lf 208137)) (node (node (lf 15481371) (lf 17350626701340) (lf 15481371) (lf 15481371)) (node (lf 14114132489) (lf 15349988228134) (lf 14114132489) (lf 14114132489)) (node (lf 16806894181) (lf 8386823738390578) (lf 16806894181) (lf 16806894181)) (lf 198981))) (node (node (node (lf 18098693) (lf 26217623576) (lf 18098693) (lf 18098693)) (node (lf 49633957) (lf 88110) (lf 49633957) (lf 49633957)) (node (lf 43603) (lf 12250335175688) (lf 43603) (lf 43603)) (lf 8883537143515348)) (node (node (lf 9434638161548292) (lf 10877016751120) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 32930883237) (lf 33870116916) (lf 32930883237) (lf 32930883237)) (node (lf 108187) (lf 8175712672446478) (lf 108187) (lf 108187)) (lf 34560404205)) (node (node (lf 11416121877) (lf 8738114216421400) (lf 11416121877) (lf 11416121877)) (node (lf 8471211551) (lf 15346491738124) (lf 8471211551) (lf 8471211551)) (node (lf 29151847) (lf 9018903879504934) (lf 29151847) (lf 29151847)) (lf 210207)) (node (node (lf 15281266963606) (lf 21235784734) (lf 15281266963606) (lf 15281266963606)) (node (lf 8177645701663880) (lf 16247771682858) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17349179185324) (lf 16792815695928) (lf 17349179185324) (lf 17349179185324)) (lf 203089))) (node (node (node (lf 10231303) (lf 83496) (lf 10231303) (lf 10231303)) (node (lf 14914706983) (lf 26888691784) (lf 14914706983) (lf 14914706983)) (node (lf 61017) (lf 8177086256685064) (lf 61017) (lf 61017)) (lf 66973367)) (node (node (lf 10615529999) (lf 19342580752) (lf 10615529999) (lf 10615529999)) (node (lf 5588619561984091174) (lf 53516346) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 48671) (lf 12251945788436) (lf 48671) (lf 48671)) (lf 34560931519)) (node (node (lf 14592728181394) (lf 26862440476) (lf 14592728181394) (lf 14592728181394)) (node (lf 131775) (lf 15346492262414) (lf 131775) (lf 131775)) (node (lf 16270021193) (lf 8386822127777830) (lf 16270021193) (lf 16270021193)) (lf 216361)) (node (node (lf 10277415441155076) (lf 34132786206) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 5984586550283113484) (lf 34415116344) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17486886587598) (lf 7331431348993084) (lf 17486886587598) (lf 17486886587598)) (lf 216423))) (node (node (node (lf 4758337233296296964) (lf 51211318) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 12531150963858) (lf 24442858542) (lf 12531150963858) (lf 12531150963858)) (node (lf 114327) (lf 6626363069977612) (lf 114327) (lf 114327)) (lf 34559356661)) (node (node (lf 2285640201) (lf 37806096) (lf 2285640201) (lf 2285640201)) (node (lf 16255315497) (lf 33339535436) (lf 16255315497) (lf 16255315497)) (node (lf 120551) (lf 8386957150813204) (lf 120551) (lf 120551)) (lf 67501817)) (node (node (lf 78361) (lf 17479207775260) (lf 78361) (lf 78361)) (node (lf 28642216581) (lf 14522669618212) (lf 28642216581) (lf 28642216581)) (node (lf 28628555) (lf 8175716430542890) (lf 28628555) (lf 28628555)) (lf 201017)) (node (node (lf 5298136284355380230) (lf 17478939338792) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 14919441935) (lf 15972899016766) (lf 14919441935) (lf 14919441935)) (node (lf 12956660216680528) (lf 8390123615475772) (lf 12956660216680528) (lf 12956660216680528)) (lf 218023))))) (node (node (node (node (node (lf 5639) (lf 207221) (lf 5639) (lf 5639)) (node (lf 24471487622) (lf 17479207775272) (lf 24471487622) (lf 24471487622)) (node (lf 8389164252632262) (lf 17622166470718) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8813030826419378) (lf 8389849006002238) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 20573393541) (lf 33865660474) (lf 20573393541) (lf 20573393541)) (node (lf 92725) (lf 33317483566) (lf 92725) (lf 92725)) (node (lf 111193) (lf 12938067865612) (lf 111193) (lf 111193)) (lf 9024343486091480)) (node (node (lf 21242383) (lf 20411594776) (lf 21242383) (lf 21242383)) (node (lf 16255308313) (lf 55631956) (lf 16255308313) (lf 16255308313)) (node (lf 120515) (lf 9018628733160484) (lf 120515) (lf 120515)) (lf 199939)) (node (node (lf 14955017) (lf 53516316) (lf 14955017) (lf 14955017)) (node (lf 101959) (lf 15349987703844) (lf 101959) (lf 101959)) (node (lf 65919723) (lf 9023165023965226) (lf 65919723) (lf 65919723)) (lf 212283))) (node (node (node (lf 99987) (lf 210303) (lf 99987) (lf 99987)) (node (lf 10492234942923786) (lf 66649128) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 11829656495364112) (lf 10188750858248) (lf 11829656495364112) (lf 11829656495364112)) (lf 34021435093)) (node (node (lf 44899979) (lf 66684542) (lf 44899979) (lf 44899979)) (node (lf 15718443541) (lf 12531119189044) (lf 15718443541) (lf 15718443541)) (node (lf 6237280849675981850) (lf 6696457205206030) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17346914925)) (node (node (lf 13380115) (lf 45166616) (lf 13380115) (lf 13380115)) (node (lf 21723557160988) (lf 14525078206472) (lf 21723557160988) (lf 21723557160988)) (node (lf 62247653) (lf 8316453114640420) (lf 62247653) (lf 62247653)) (lf 206093)) (node (node (lf 7612941) (lf 41439262) (lf 7612941) (lf 7612941)) (node (lf 31327621829) (lf 28364533802) (lf 31327621829) (lf 31327621829)) (node (lf 12815647313021004) (lf 8386961177345074) (lf 12815647313021004) (lf 12815647313021004)) (lf 209221))) (node (node (node (lf 51712645) (lf 24445217820) (lf 51712645) (lf 51712645)) (node (lf 62216845) (lf 14042977572916) (lf 62216845) (lf 62216845)) (node (lf 109141) (lf 17610473238536) (lf 109141) (lf 109141)) (lf 126583)) (node (node (lf 27552717445) (lf 12388846817296) (lf 27552717445) (lf 27552717445)) (node (lf 32930876053) (lf 26891292726) (lf 32930876053) (lf 32930876053)) (node (lf 24422989) (lf 9023161265868814) (lf 24422989) (lf 24422989)) (lf 9024618898766012)) (node (node (lf 4974933053048890372) (lf 27420301336) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8470158879) (lf 29967282188) (lf 8470158879) (lf 8470158879)) (node (lf 6453313995429153830) (lf 9019453635322918) (lf 6453313995429153830) (lf 6453313995429153830)) (lf 198949)) (node (node (lf 8139281) (lf 8949358694788126) (lf 8139281) (lf 8139281)) (node (lf 54368971) (lf 17622161227818) (lf 54368971) (lf 54368971)) (node (lf 17075330607) (lf 16380765699128) (lf 17075330607) (lf 17075330607)) (lf 218453))) (node (node (node (lf 43851399) (lf 88099) (lf 43851399) (lf 43851399)) (node (lf 10633247847107598) (lf 17345002141774) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 6165082517612825622) (lf 8389841758244872) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17345866345)) (node (node (lf 21378702983) (lf 24465402896) (lf 21378702983) (lf 21378702983)) (node (lf 25683650199) (lf 66649146) (lf 25683650199) (lf 25683650199)) (node (lf 54885) (lf 12939141607444) (lf 54885) (lf 54885)) (lf 9024756340341950)) (node (node (lf 14433815) (lf 27425544220) (lf 14433815) (lf 14433815)) (node (lf 101059) (lf 14525079779342) (lf 101059) (lf 101059)) (node (lf 6489131342348980264) (lf 8316590822030374) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 207147)) (node (node (lf 24338844293) (lf 24441805864) (lf 24338844293) (lf 24338844293)) (node (lf 31864494789) (lf 15352409923644) (lf 31864494789) (lf 31864494789)) (node (lf 15195755089) (lf 8176268602279996) (lf 15195755089) (lf 15195755089)) (lf 209257)))) (node (node (node (node (lf 71301) (lf 214393) (lf 71301) (lf 71301)) (node (lf 7661178405) (lf 52465704) (lf 7661178405) (lf 7661178405)) (node (lf 8389164117101710) (lf 16248993536104) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16808995413) (lf 9023170124238928) (lf 16808995413) (lf 16808995413))) (node (node (lf 13763258682500) (lf 54101582) (lf 13763258682500) (lf 13763258682500)) (node (lf 15718443571) (lf 17482160576558) (lf 15718443571) (lf 15718443571)) (node (lf 31765065) (lf 8175712404011020) (lf 31765065) (lf 31765065)) (lf 17625670865112)) (node (node (lf 21242377) (lf 10878088920088) (lf 21242377) (lf 21242377)) (node (lf 10985778092986392) (lf 65073264) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 8530729332999330) (lf 6626916047021092) (lf 8530729332999330) (lf 8530729332999330)) (lf 205711)) (node (node (lf 14863981684872) (lf 55617564) (lf 14863981684872) (lf 14863981684872)) (node (lf 54366919) (lf 16247770109988) (lf 54366919) (lf 54366919)) (node (lf 62772939) (lf 14317562916914) (lf 62772939) (lf 62772939)) (lf 198973))) (node (node (node (lf 5509637) (lf 217471) (lf 5509637) (lf 5509637)) (node (lf 16103487915146) (lf 17350626701352) (lf 16103487915146) (lf 16103487915146)) (node (lf 28105874065) (lf 6625950216243208) (lf 28105874065) (lf 28105874065)) (lf 34022484661)) (node (node (lf 7118946179815563) (lf 8736188997316624) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 15717386773) (lf 47215668) (lf 15717386773) (lf 15717386773)) (node (lf 128733) (lf 12251140482062) (lf 128733) (lf 128733)) (lf 16807942717)) (node (node (lf 40708755) (lf 12389920562200) (lf 40708755) (lf 40708755)) (node (lf 49638061) (lf 15352396292104) (lf 49638061) (lf 49638061)) (node (lf 64346853) (lf 8175853064191012) (lf 64346853) (lf 64346853)) (lf 198933)) (node (node (lf 5119330265992800268) (lf 45169694) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 29180138121) (lf 14525355555882) (lf 29180138121) (lf 29180138121)) (node (lf 34019330765) (lf 9023990731434034) (lf 34019330765) (lf 34019330765)) (lf 197963))) (node (node (node (lf 43330181) (lf 42810398) (lf 43330181) (lf 43330181)) (node (lf 8468059687) (lf 47798326) (lf 8468059687) (lf 8468059687)) (node (lf 6128983214411523092) (lf 8175711867140104) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65400563)) (node (node (lf 14038137640068) (lf 37769232) (lf 14038137640068) (lf 14038137640068)) (node (lf 16792832788628) (lf 28501911606) (lf 16792832788628) (lf 16792832788628)) (node (lf 24418845) (lf 6625951826855956) (lf 24418845) (lf 24418845)) (lf 6886012574028586078)) (node (node (lf 28635900563) (lf 33325903896) (lf 28635900563) (lf 28635900563)) (node (lf 50163359) (lf 15349981412364) (lf 50163359) (lf 50163359)) (node (lf 61197991) (lf 16789862903846) (lf 61197991) (lf 61197991)) (lf 207141)) (node (node (lf 22051) (lf 26885001246) (lf 22051) (lf 22051)) (node (lf 14651005515) (lf 17622163324978) (lf 14651005515) (lf 14651005515)) (node (lf 34288293583) (lf 15970863194168) (lf 34288293583) (lf 34288293583)) (lf 212315))) (node (node (node (lf 5509489161) (lf 99886) (lf 5509489161) (lf 5509489161)) (node (lf 7933291059) (lf 66148476) (lf 7933291059) (lf 7933291059)) (node (lf 126681) (lf 6625950753114124) (lf 126681) (lf 126681)) (lf 17345860153)) (node (node (lf 27824823943) (lf 26881331216) (lf 27824823943) (lf 27824823943)) (node (lf 16930540709014) (lf 28506630216) (lf 16930540709014) (lf 16930540709014)) (node (lf 58987) (lf 17612083851284) (lf 58987) (lf 58987)) (lf 131713)) (node (node (lf 48050839) (lf 27400363036) (lf 48050839) (lf 48050839)) (node (lf 11428729413) (lf 16247764342798) (lf 11428729413) (lf 11428729413)) (node (lf 17073763371208) (lf 9023576803957798) (lf 17073763371208) (lf 17073763371208)) (lf 202035)) (node (node (lf 15692245060258) (lf 34124356648) (lf 15692245060258) (lf 15692245060258)) (node (lf 31863442061) (lf 16383604743228) (lf 31863442061) (lf 31863442061)) (node (lf 17343765073) (lf 8317830725410876) (lf 17343765073) (lf 17343765073)) (lf 204141)))) (node (node (node (node (lf 71303) (lf 201607) (lf 71303) (lf 71303)) (node (lf 14107824679) (lf 27409815592) (lf 14107824679) (lf 14107824679)) (node (lf 10892384785) (lf 16799286225004) (lf 10892384785) (lf 10892384785)) (node (lf 16807930421) (lf 9023585662327912) (lf 16807930421) (lf 16807930421))) (node (node (lf 3938827) (lf 55674452) (lf 3938827) (lf 3938827)) (node (lf 7126927893) (lf 55617582) (lf 7126927893) (lf 7126927893)) (node (lf 65385173) (lf 8388193027661836) (lf 65385173) (lf 65385173)) (lf 32831035)) (node (node (lf 38084233) (lf 12389920559128) (lf 38084233) (lf 38084233)) (node (lf 8471209515) (lf 34156379256) (lf 8471209515) (lf 8471209515)) (node (lf 27576901) (lf 9019453366887460) (lf 27576901) (lf 27576901)) (lf 200969)) (node (node (lf 29031213192) (lf 66123804) (lf 29031213192) (lf 29031213192)) (node (lf 102985) (lf 15347303863334) (lf 102985) (lf 102985)) (node (lf 8812479994762410) (lf 17616110383154) (lf 8812479994762410) (lf 8812479994762410)) (lf 207165))) (node (node (node (lf 9705989) (lf 42803216) (lf 9705989) (lf 9705989)) (node (lf 45438605) (lf 45118510) (lf 45438605) (lf 45438605)) (node (lf 28105609360) (lf 7329775102217224) (lf 28105609360) (lf 28105609360)) (lf 34021427925)) (node (node (lf 4830534739116168196) (lf 37763088) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 25414690453) (lf 28501387316) (lf 25414690453) (lf 25414690453)) (node (lf 114331) (lf 17611278544910) (lf 114331) (lf 114331)) (lf 6849877879488034876)) (node (node (lf 7400970914441363) (lf 6415945641256984) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33872505004) (lf 17622152314888) (lf 33872505004) (lf 33872505004)) (node (lf 64342693) (lf 9023988852385828) (lf 64342693) (lf 64342693)) (lf 217373)) (node (node (lf 25677346447) (lf 21221628958) (lf 25677346447) (lf 25677346447)) (node (lf 7614145052117128) (lf 15971283161130) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17349179197644) (lf 15968178829368) (lf 17349179197644) (lf 17349179197644)) (lf 218445))) (node (node (node (lf 69127) (lf 26219669544) (lf 69127) (lf 69127)) (node (lf 14914706987) (lf 33331146810) (lf 14914706987) (lf 14914706987)) (node (lf 8600134121530516) (lf 7331424369671176) (lf 8600134121530516) (lf 8600134121530516)) (lf 66973427)) (node (node (lf 73231) (lf 45162512) (lf 73231) (lf 73231)) (node (lf 8470687271) (lf 34139077686) (lf 8470687271) (lf 8470687271)) (node (lf 66435789) (lf 6696458010512404) (lf 66435789) (lf 66435789)) (lf 6885977045520137278)) (node (node (lf 28635900549) (lf 12079132) (lf 28635900549) (lf 28635900549)) (node (lf 34141465758) (lf 16385202773004) (lf 34141465758) (lf 34141465758)) (node (lf 60657319) (lf 7331290957248550) (lf 60657319) (lf 60657319)) (lf 202023)) (node (node (lf 87715) (lf 41476126) (lf 87715) (lf 87715)) (node (lf 14651005453) (lf 29985120312) (lf 14651005453) (lf 14651005453)) (node (lf 32139496654) (lf 16799258171448) (lf 32139496654) (lf 32139496654)) (lf 220075))) (node (node (node (lf 4757210232804084740) (lf 47269428) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5516420680164066322) (lf 12531118139438) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 108183) (lf 6696456936770572) (lf 108183) (lf 108183)) (lf 6777679273082794040)) (node (node (lf 14177456430726) (lf 14038130006032) (lf 14177456430726) (lf 14177456430726)) (node (lf 7664855577) (lf 14183622024268) (lf 7664855577) (lf 7664855577)) (node (lf 124645) (lf 8316450967156756) (lf 124645) (lf 124645)) (lf 17346916977)) (node (node (lf 48053911) (lf 47212572) (lf 48053911) (lf 48053911)) (node (lf 28642218693) (lf 14522665423892) (lf 28642218693) (lf 28642218693)) (node (lf 33347193032) (lf 17615036641322) (lf 33347193032) (lf 33347193032)) (lf 214327)) (node (node (lf 85543) (lf 24188577832) (lf 85543) (lf 85543)) (node (lf 8318658068976780) (lf 17620555333692) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 12955629021876304) (lf 8389848737566780) (lf 12955629021876304) (lf 12955629021876304)) (lf 209263)))) (node (node (node (node (lf 75403) (lf 215421) (lf 75403) (lf 75403)) (node (lf 14103628297) (lf 17070915889192) (lf 14103628297) (lf 14103628297)) (node (lf 15187876425) (lf 6624300948789256) (lf 15187876425) (lf 15187876425)) (lf 6705727369733253172)) (node (node (lf 37558923) (lf 65111672) (lf 37558923) (lf 37558923)) (node (lf 8202250773) (lf 66123822) (lf 8202250773) (lf 8202250773)) (node (lf 65385113) (lf 9018488341415950) (lf 65385113) (lf 65385113)) (lf 66451179)) (node (node (lf 28089588361) (lf 39866392) (lf 28089588361) (lf 28089588361)) (node (lf 8202775069) (lf 15343537888264) (lf 8202775069) (lf 8202775069)) (node (lf 28625445) (lf 16789594468388) (lf 28625445) (lf 28625445)) (lf 198925)) (node (node (lf 15482395) (lf 21218480158) (lf 15482395) (lf 15482395)) (node (lf 5912387943877872648) (lf 16247770634278) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16806894157) (lf 8597929972496434) (lf 16806894157) (lf 16806894157)) (lf 200005))) (node (node (node (lf 18106885) (lf 42807320) (lf 18106885) (lf 18106885)) (node (lf 45435533) (lf 45146158) (lf 45435533) (lf 45435533)) (node (lf 109267) (lf 7330599735944200) (lf 109267) (lf 109267)) (lf 8883537143515316)) (node (node (lf 9434638162336260) (lf 6414432739015696) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 32930883221) (lf 34138553396) (lf 32930883221) (lf 32930883221)) (node (lf 128715) (lf 8316450161850382) (lf 128715) (lf 128715)) (lf 34560404157)) (node (node (lf 11422413333) (lf 7471614250740760) (lf 11422413333) (lf 11422413333)) (node (lf 17062196791) (lf 15346760174604) (lf 17062196791) (lf 17062196791)) (node (lf 27577895) (lf 12254361707558) (lf 27577895) (lf 27577895)) (lf 213279)) (node (node (lf 15281266963598) (lf 17063668112414) (lf 15281266963598) (lf 15281266963598)) (node (lf 8177645701662856) (lf 16383600024618) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17349177612460) (lf 17617452562488) (lf 17349177612460) (lf 17349177612460)) (lf 209233))) (node (node (node (lf 37556871) (lf 99880) (lf 37556871) (lf 37556871)) (node (lf 14910508559) (lf 17069318926408) (lf 14910508559) (lf 14910508559)) (node (lf 45591) (lf 8317823746088968) (lf 45591) (lf 45591)) (lf 64868023)) (node (node (lf 10615537167) (lf 37772304) (lf 10615537167) (lf 10615537167)) (node (lf 5588619561984091158) (lf 55617594) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114383) (lf 6626913899537428) (lf 114383) (lf 114383)) (lf 34560925375)) (node (node (lf 14592727393412) (lf 20508) (lf 14592727393412) (lf 14592727393412)) (node (lf 131773) (lf 15346760698894) (lf 131773) (lf 131773)) (node (lf 16270021161) (lf 8597928361883686) (lf 16270021161) (lf 16270021161)) (lf 197931)) (node (node (lf 10280715587439138) (lf 27425544232) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 5984586550283110412) (lf 34418262072) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 15195757161) (lf 8386962519522364) (lf 15195757161) (lf 15195757161)) (lf 199017))) (node (node (node (lf 4758337233298133510) (lf 17341778556982) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 16654588274338) (lf 47737902) (lf 16654588274338) (lf 16654588274338)) (node (lf 126663) (lf 9018900389843980) (lf 126663) (lf 126663)) (lf 33485089513)) (node (node (lf 4464141) (lf 33323806736) (lf 4464141) (lf 4464141)) (node (lf 16255315481) (lf 34144844876) (lf 16255315481) (lf 16255315481)) (node (lf 124647) (lf 9020275853130772) (lf 124647) (lf 124647)) (lf 67500793)) (node (node (lf 7656975881) (lf 29724) (lf 7656975881) (lf 7656975881)) (node (lf 7473132551373956) (lf 15347303339044) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28628523) (lf 8316453919946794) (lf 28628523) (lf 28628523)) (lf 202041)) (node (node (lf 5299825684777029154) (lf 24442858536) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 6020685853485732934) (lf 16247776925758) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 30729779) (lf 9023442317793340) (lf 30729779) (lf 30729779)) (lf 199029))))) (node (node (node (node (node (lf 9735) (lf 203659) (lf 9735) (lf 9735)) (node (lf 30917873314) (lf 29736) (lf 30917873314) (lf 30917873314)) (node (lf 7825252091006094) (lf 16247778498628) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 125557) (lf 8600955240108094) (lf 125557) (lf 125557))) (node (node (lf 27017941637) (lf 33874049082) (lf 27017941637) (lf 27017941637)) (node (lf 8202250803) (lf 52465710) (lf 8202250803) (lf 8202250803)) (node (lf 23374409) (lf 17611010109452) (lf 23374409) (lf 23374409)) (lf 17625670871272)) (node (node (lf 4463113) (lf 23125309464) (lf 4463113) (lf 4463113)) (node (lf 10981448363298840) (lf 33341632596) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 120483) (lf 6626366291203108) (lf 120483) (lf 120483)) (lf 201607)) (node (node (lf 20574972553) (lf 17069842143260) (lf 20574972553) (lf 20574972553)) (node (lf 20746823) (lf 15350793013284) (lf 20746823) (lf 20746823)) (node (lf 62248651) (lf 12943168139314) (lf 62248651) (lf 62248651)) (lf 215355))) (node (node (node (lf 6836920372497540) (lf 211867) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23130358922) (lf 33317511208) (lf 23130358922) (lf 23130358922)) (node (lf 11829656495362064) (lf 6624850704607240) (lf 11829656495362064) (lf 11829656495362064)) (lf 34021435061)) (node (node (lf 53288587) (lf 10464695169040) (lf 53288587) (lf 53288587)) (node (lf 8201194005) (lf 24474840116) (lf 8201194005) (lf 8201194005)) (node (lf 114397) (lf 8385307078052878) (lf 114397) (lf 114397)) (lf 17346914877)) (node (node (lf 13381139) (lf 23125352472) (lf 13381139) (lf 13381139)) (node (lf 21732013667380) (lf 15349711927304) (lf 21732013667380) (lf 21732013667380)) (node (lf 64344805) (lf 8386821859342372) (lf 64344805) (lf 64344805)) (lf 208141)) (node (node (lf 16005653) (lf 17475986542622) (lf 16005653) (lf 16005653)) (node (lf 28104297097) (lf 29975146538) (lf 28104297097) (lf 28104297097)) (node (lf 34019333837) (lf 9020279879662642) (lf 34019333837) (lf 34019333837)) (lf 213321))) (node (node (node (lf 39131781) (lf 26220194844) (lf 39131781) (lf 39131781)) (node (lf 31855037069) (lf 47274036) (lf 31855037069) (lf 31855037069)) (node (lf 15726848581) (lf 6697968228399112) (lf 15726848581) (lf 15726848581)) (lf 33354359)) (node (node (lf 27560059533) (lf 12526286295056) (lf 27560059533) (lf 27560059533)) (node (lf 12943601780884) (lf 27428165686) (lf 12943601780884) (lf 12943601780884)) (node (lf 32815701) (lf 9023573582732302) (lf 32815701) (lf 32815701)) (lf 8918858818762940)) (node (node (lf 4974933053049678340) (lf 27688737816) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 17062194735) (lf 14525079255052) (lf 17062194735) (lf 17062194735)) (node (lf 62771943) (lf 12941557526566) (lf 62771943) (lf 62771943)) (lf 199973)) (node (node (lf 7614993) (lf 41448478) (lf 7614993) (lf 7614993)) (node (lf 61710027) (lf 29977243698) (lf 61710027) (lf 61710027)) (node (lf 15195741743) (lf 16793084132408) (lf 15195741743) (lf 15195741743)) (lf 214359))) (node (node (node (lf 43855495) (lf 88227) (lf 43855495) (lf 43855495)) (node (lf 88721) (lf 55662676) (lf 88721) (lf 88721)) (node (lf 111315) (lf 6624438924614668) (lf 111315) (lf 111315)) (lf 17345866297)) (node (node (lf 27821153927) (lf 37778448) (lf 27821153927) (lf 27821153927)) (node (lf 33199842983) (lf 7262026287585352) (lf 33199842983) (lf 33199842983)) (node (lf 51779) (lf 13076581085204) (lf 51779) (lf 51779)) (lf 9024756338244798)) (node (node (lf 40185491) (lf 88092) (lf 40185491) (lf 40185491)) (node (lf 102083) (lf 15349713500174) (lf 102083) (lf 102083)) (node (lf 6489412817325690920) (lf 8598065800838182) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 208171)) (node (node (lf 30783396517) (lf 15227944) (lf 30783396517) (lf 30783396517)) (node (lf 28105345677) (lf 15971287879740) (lf 28105345677) (lf 28105345677)) (node (lf 17343766097) (lf 8317006091683900) (lf 17343766097) (lf 17343766097)) (lf 199021)))) (node (node (node (node (lf 75397) (lf 215971) (lf 75397) (lf 75397)) (node (lf 5513169417) (lf 17069305270312) (lf 5513169417) (lf 5513169417)) (node (lf 107089) (lf 16386402865235) (lf 107089) (lf 107089)) (node (lf 16808995381) (lf 9023445002147920) (lf 16808995381) (lf 16808995381))) (node (node (lf 13764334260870) (lf 55617571) (lf 13764334260870) (lf 13764334260870)) (node (lf 8201201189) (lf 54041646) (lf 8201201189) (lf 8201201189)) (node (lf 23368217) (lf 8316449893414924) (lf 23368217) (lf 23368217)) (lf 17625670340824)) (node (node (lf 19499129481) (lf 6414433812757528) (lf 19499129481) (lf 19499129481)) (node (lf 8471737907) (lf 66123888) (lf 8471737907) (lf 8471737907)) (node (lf 117349) (lf 7330603494040612) (lf 117349) (lf 117349)) (lf 207763)) (node (node (lf 29031214228) (lf 17345794844700) (lf 29031214228) (lf 29031214228)) (node (lf 60658375) (lf 16385209064484) (lf 60658375) (lf 60658375)) (node (lf 62772907) (lf 16241715605554) (lf 62772907) (lf 62772907)) (lf 199997))) (node (node (node (lf 9703941) (lf 219519) (lf 9703941) (lf 9703941)) (node (lf 31451858058) (lf 17488066179112) (lf 31451858058) (lf 31451858058)) (node (lf 28105872017) (lf 6696318960945160) (lf 28105872017) (lf 28105872017)) (lf 33484557013)) (node (node (lf 72205) (lf 10877012555792) (lf 72205) (lf 72205)) (node (lf 5552520258781471764) (lf 26890768436) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 113307) (lf 8386131711779854) (lf 113307) (lf 113307)) (lf 6849983639570143324)) (node (node (lf 47000211) (lf 12527360039960) (lf 47000211) (lf 47000211)) (node (lf 66419381) (lf 15972884860936) (lf 66419381) (lf 66419381)) (node (lf 62245573) (lf 8316590553594916) (lf 62245573) (lf 62245573)) (lf 205077)) (node (node (lf 81439) (lf 17065557159966) (lf 81439) (lf 81439)) (node (lf 31327621769) (lf 15349989276714) (lf 31327621769) (lf 31327621769)) (node (lf 34019330733) (lf 13081949796408) (lf 34019330733) (lf 34019330733)) (lf 203083))) (node (node (node (lf 51718789) (lf 51199006) (lf 51718789) (lf 51718789)) (node (lf 6319525391) (lf 26888671290) (lf 6319525391) (lf 6319525391)) (node (lf 32939281045) (lf 8316449356544008) (lf 32939281045) (lf 32939281045)) (lf 66974455)) (node (node (lf 14041896524426) (lf 19356733456) (lf 14041896524426) (lf 14041896524426)) (node (lf 93751) (lf 47767606) (lf 93751) (lf 93751)) (node (lf 32815645) (lf 7329639273875476) (lf 32815645) (lf 32815645)) (lf 6886012574028577854)) (node (node (lf 24333593221) (lf 33862776856) (lf 24333593221) (lf 24333593221)) (node (lf 66944695) (lf 15350786721804) (lf 66944695) (lf 66944695)) (node (lf 64872167) (lf 17614499770406) (lf 64872167) (lf 64872167)) (lf 208165)) (node (node (lf 26147) (lf 27421874206) (lf 26147) (lf 26147)) (node (lf 10354461197) (lf 28369254456) (lf 10354461197) (lf 10354461197)) (node (lf 34288291535) (lf 16245742149688) (lf 34288291535) (lf 34288291535)) (lf 215387))) (node (node (node (lf 9804456457) (lf 42786862) (lf 9804456457) (lf 9804456457)) (node (lf 15450533427) (lf 66672766) (lf 15450533427) (lf 15450533427)) (node (lf 111255) (lf 8174063136557068) (lf 111255) (lf 111255)) (lf 6777925770117435480)) (node (node (lf 10877042234502) (lf 13763252097040) (lf 10877042234502) (lf 10877042234502)) (node (lf 16929599868054) (lf 52486216) (lf 16929599868054) (lf 16929599868054)) (node (lf 6381115388755739682) (lf 6697969839011860) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 17347443321)) (node (node (lf 41758355) (lf 23580) (lf 41758355) (lf 41758355)) (node (lf 5840188786643076100) (lf 16385203297294) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 33347194084) (lf 12254898578474) (lf 33347194084) (lf 33347194084)) (lf 214325)) (node (node (lf 15691169481860) (lf 12531118139432) (lf 15691169481860) (lf 15691169481860)) (node (lf 8318658068976836) (lf 16385215355964) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17343763025) (lf 8388199470112828) (lf 17343763025) (lf 17343763025)) (lf 207213)))) (node (node (node (node (lf 75399) (lf 211325) (lf 75399) (lf 75399)) (node (lf 14103629321) (lf 54041640) (lf 14103629321) (lf 14103629321)) (node (lf 15187877449) (lf 17623919951980) (lf 15187877449) (lf 15187877449)) (node (lf 6705727369736931380) (lf 9023997979191400) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 11278859) (lf 83568) (lf 11278859) (lf 11278859)) (node (lf 15717393957) (lf 17070915889198) (lf 15717393957) (lf 15717393957)) (node (lf 56994457) (lf 9021511729979404) (lf 56994457) (lf 56994457)) (lf 33355323)) (node (node (lf 28089589385) (lf 12527360036888) (lf 28089589385) (lf 28089589385)) (node (lf 5660817894048293914) (lf 34157427836) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 27576869) (lf 12941289091108) (lf 27576869) (lf 27576869)) (lf 201993)) (node (node (lf 79387) (lf 66649116) (lf 79387) (lf 79387)) (node (lf 10890807817) (lf 14525086070822) (lf 10890807817) (lf 10890807817)) (node (lf 121453) (lf 6697973865543730) (lf 121453) (lf 121453)) (lf 209815))) (node (node (node (lf 18094597) (lf 37783056) (lf 18094597) (lf 18094597)) (node (lf 62216875) (lf 27425544238) (lf 62216875) (lf 62216875)) (node (lf 28105085072) (lf 6626362533106696) (lf 28105085072) (lf 28105085072)) (lf 34021427893)) (node (node (lf 9434636550935556) (lf 17336668010512) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32932981427) (lf 47243316) (lf 32932981427) (lf 32932981427)) (node (lf 108235) (lf 6697969033705486) (lf 108235) (lf 108235)) (lf 34023009005)) (node (node (lf 76309) (lf 24199063576) (lf 76309) (lf 76309)) (node (lf 97855) (lf 15343538936844) (lf 97855) (lf 97855)) (node (lf 60132005) (lf 6626366559638566) (lf 60132005) (lf 60132005)) (lf 218397)) (node (node (lf 25677344399) (lf 14177439079454) (lf 25677344399) (lf 25677344399)) (node (lf 8177095005538440) (lf 15972893773866) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17349179197612) (lf 16243057784888) (lf 17349179197612) (lf 17349179197612)) (lf 210255))) (node (node (node (lf 3936775) (lf 24470383656) (lf 3936775) (lf 3936775)) (node (lf 14910510607) (lf 34136456250) (lf 14910510607) (lf 14910510607)) (node (lf 8599858840176788) (lf 8175849306094600) (lf 8599858840176788) (lf 8599858840176788)) (lf 64874167)) (node (node (lf 6316368399) (lf 12388846820368) (lf 6316368399) (lf 6316368399)) (node (lf 8470160935) (lf 8953897401511990) (lf 8470160935) (lf 8470160935)) (node (lf 48719) (lf 9018626585676820) (lf 48719) (lf 48719)) (lf 34560931575)) (node (node (lf 12389946041476) (lf 24172843036) (lf 12389946041476) (lf 12389946041476)) (node (lf 97981) (lf 16797519636492) (lf 97981) (lf 97981)) (node (lf 119401) (lf 8175715893671974) (lf 119401) (lf 119401)) (lf 204071)) (node (node (lf 91811) (lf 33327476766) (lf 91811) (lf 91811)) (node (lf 12502469133) (lf 31733897272) (lf 12502469133) (lf 12502469133)) (node (lf 34154075342) (lf 17623895038008) (lf 34154075342) (lf 34154075342)) (lf 197987))) (node (node (node (lf 4758336132710927364) (lf 51210292) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 24609384083) (lf 24174422062) (lf 24609384083) (lf 24609384083)) (node (lf 114375) (lf 8385306809617420) (lf 114375) (lf 114375)) (lf 6777925770114281528)) (node (node (lf 14177456166022) (lf 14175568960528) (lf 14177456166022) (lf 14177456166022)) (node (lf 16255315509) (lf 28507678796) (lf 16255315509) (lf 16255315509)) (node (lf 117443) (lf 8597925945964564) (lf 117443) (lf 117443)) (lf 34560932601)) (node (node (lf 48049799) (lf 17478939338780) (lf 48049799) (lf 48049799)) (node (lf 30791799493) (lf 16247765915668) (lf 30791799493) (lf 30791799493)) (node (lf 120427) (lf 6697972791801898) (lf 120427) (lf 120427)) (lf 219447)) (node (node (lf 7394316839) (lf 17066620905512) (lf 7394316839) (lf 7394316839)) (node (lf 8318657665534092) (lf 17622165946428) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 12956660217206864) (lf 8600954971672636) (lf 12956660217206864) (lf 12956660217206864)) (lf 211313)))) (node (node (node (node (lf 83595) (lf 217469) (lf 83595) (lf 83595)) (node (lf 14107824649) (lf 57384) (lf 14107824649) (lf 14107824649)) (node (lf 10891858449) (lf 7327988395808776) (lf 10891858449) (lf 10891858449)) (lf 34022484723)) (node (node (lf 44898955) (lf 66143868) (lf 44898955) (lf 44898955)) (node (lf 15719494197) (lf 66649134) (lf 15719494197) (lf 15719494197)) (node (lf 63069) (lf 5992769758186510) (lf 63069) (lf 63069)) (lf 66975475)) (node (node (lf 54862477) (lf 17062862802968) (lf 54862477) (lf 54862477)) (node (lf 16793237045) (lf 14522662278152) (lf 16793237045) (lf 16793237045)) (node (lf 30722629) (lf 17614231334948) (lf 30722629) (lf 30722629)) (lf 199949)) (node (node (lf 41760403) (lf 12390725865502) (lf 41760403) (lf 41760403)) (node (lf 5912387943877871624) (lf 16385209588774) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12815647716463716) (lf 9020142440708146) (lf 12815647716463716) (lf 12815647716463716)) (lf 202053))) (node (node (node (lf 37032581) (lf 51195928) (lf 37032581) (lf 37032581)) (node (lf 62216869) (lf 33868019758) (lf 62216869) (lf 62216869)) (node (lf 108227) (lf 12937530994696) (lf 108227) (lf 108227)) (lf 8883537143507124)) (node (node (lf 23257750155) (lf 21244165136) (lf 23257750155) (lf 23257750155)) (node (lf 25414683285) (lf 17066620936244) (lf 25414683285) (lf 25414683285)) (node (lf 104091) (lf 8386818906552334) (lf 104091) (lf 104091)) (lf 34021432029)) (node (node (lf 11422415381) (lf 24467500056) (lf 11422415381) (lf 11422415381)) (node (lf 8471207455) (lf 14522663326732) (lf 8471207455) (lf 8471207455)) (node (lf 29150759) (lf 6626916315456550) (lf 29150759) (lf 29150759)) (lf 215327)) (node (node (lf 15281266961550) (lf 17475986545694) (lf 15281266961550) (lf 15281266961550)) (node (lf 104011) (lf 16385210637354) (lf 104011) (lf 104011)) (node (lf 122479) (lf 14319173532728) (lf 122479) (lf 122479)) (lf 211285))) (node (node (node (lf 43848327) (lf 33865660456) (lf 43848327) (lf 43848327)) (node (lf 14914706959) (lf 53565516) (lf 14914706959) (lf 14914706959)) (node (lf 42567) (lf 8388192490790920) (lf 42567) (lf 42567)) (lf 8953906156129462)) (node (node (lf 4866635141830415366) (lf 19356736528) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5588619561984085014) (lf 57402) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 130783) (lf 7330601346556948) (lf 130783) (lf 130783)) (lf 34291441343)) (node (node (lf 14592728181380) (lf 29380636) (lf 14592728181380) (lf 14592728181380)) (node (lf 67206332) (lf 14522663851022) (lf 67206332) (lf 67206332)) (node (lf 15194165801) (lf 9020140830095398) (lf 15194165801) (lf 15194165801)) (lf 199979)) (node (node (lf 10280713976038404) (lf 88104) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 28105348805) (lf 15349993995324) (lf 28105348805) (lf 28105348805)) (node (lf 17343766125) (lf 8598068753628220) (lf 17343766125) (lf 17343766125)) (lf 201065))) (node (node (node (lf 4758337233298133508) (lf 17343528368182) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8527149196461202) (lf 17066889341998) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 102039) (lf 12250872046604) (lf 102039) (lf 102039)) (lf 34559356649)) (node (node (lf 10876100109) (lf 33860679696) (lf 10876100109) (lf 10876100109)) (node (lf 7664325145) (lf 54059086) (lf 7664325145) (lf 7664325145)) (node (lf 118467) (lf 11429459545124) (lf 118467) (lf 118467)) (lf 34560669944)) (node (node (lf 6564361) (lf 34124362780) (lf 6564361) (lf 6564361)) (node (lf 8036082504795268) (lf 15348377084964) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29152811) (lf 8386822664648746) (lf 29152811) (lf 29152811)) (lf 205113)) (node (node (lf 5299825134215644166) (lf 14592978742312) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 6020685853485732878) (lf 16385215880254) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349875) (lf 9023579756747836) (lf 64349875) (lf 64349875)) (lf 200053))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62e83a20068092028845660f98b21f98b1e1ec90c662f4f3762e8a6a0a283a216083e602480a260f98b21f987b25224e6339886ae6254e630a283a22769872387cb1211449db1de98c2193828a70d8316490857661e8626491477b61a864e615828a62083a2478987a1de859e16a98aa387989627698b62959c860f798b2024889260f83561ad93b9276c28a478987a167988216a98aa38798962768d4e3cd49db0a291e261e859e2768e1f0e8856639d49db6208cd2289864e615842a29e89da2b3872a3c78c3a4028e1e39890063868f422b198963f496564cd98b1595c6ca0288a6e1bf533719398561ca8f1e0a298823348c0e59586d653388b222b89a624a834e4cd4fd319398561e58fd262c86c201d86e53f4d89662085aa62a864e6158fd262e87da60f80660d59c360a34fd32f48f371ad98c53c7c88a22498b23c0c6ca0288a6e1c049db0a298823348a26478987a19398560e88fbe3838f1e3f48ffe30e8c2e222889227698b21b280a229b87060f987961598f022d298b93c0d8961f6983e0d586551ded86a19398560a2988272198b21b08a3e01d889272798b63348a7a10a9ca230e8d461de8ea23818f363ee86e62b187962ce8b7662e477b620842a0e5877a0038f010a1dc360a14f0361598821849c363c082863878e61728c42a3ff8e0e3bd86112ded83e29898b228f828a0e88d467228b7a61c879604b9c95727c64e0a29c8662c8a3e478987a0e88a560f783da0068092159983e62592ca7229c9e61c8d4604b8b7a1e59c954b2d83e61583564b298b1727c28a72198b219398562248a56478987a0e883da15983de024983e625801a28f8396722987204b9c961e58b7227d8aee2c18ade62f8cc21288c3a1118ffa3aed0263ae5c8b2c484594eed89628f98826318d4e3338c3a4008e163c886554b2d8ba1f987b24b251e30e5864e615828a620824a2fe85a613a8ed63818f363fe9c8662c86c228f80762248c321b88cc2334872a2b998b5193c28a0e8809a19398ba29883dd193c09a0a298820e8864e60f9c8a142857e15c858a625987a6308d5a0e78bfa28c83de27889e629598b63348c2e3fe8e063a88ed64ee986a72684e618991e261c5c9b167840d4eec39e10a85a64ee5c8b026828a573c3a20f551e304f8455193c64e61c809a0a29c8647853bb1de800e13a51e30578b2e0a283a262c87e61ec83de0a298820e889e22798a5662d93ba10a986a104802a115464f04b91e2193857e62551e30578b2e026828a62083a20f989ea29b8a6a62c98c21ec87e657394891fcc8de17847e71fc89561f9428b0e8847e11d847a11898ba625983e61c9c8a47898b229b83e247898b229b847e62e8476625847a60f846261c9c8a04b8afa142864e615828a61e85766308a326308d5a61580660d5812e2be96567268b4a05d8fde392cfa63925c9b0d586ca1e586fe1c1892622a89a64ca428b01983561b2812e0e68626092844a3ae8e0638e8e5a05d828a1e5888a1c1464f1428afa0e68572162987a6308626356844a3ae8e063c6864d478c47a60f846261c812e11f98ba2be839a11d989628d87b201b91e2725987a189844a3ae8e0638e8fce05d8b4a0d58d5a615858a6305c9701b86c215c857661598c20d5889205d86e6724ce42723d00e3cf51e311e983e01b847e62e87b228d86c211d98961189872722812e2be839a0e883e227a8a6a6308d5a2d28fce3f58e063858eba3cf844a1b98626224987a4789855722c12e2be839a0e8801e01480a20f2809a62c98561b08a361ec835605d8e3a3908e063858eba3cf844a1b98626224987a71e98c10f4c09a615809260f805200686c20e889e62878a6229a83d262e98c21ec88921b98f3e3858e423f5845661c8afa04b81762d28356351866a6255c870e880a229b83dd720c132611812e60f8222049946f11e809206550c751b90c612884ba61c9846052844d71fcfd62c9d00e3a441572c981561165c7b2ff850157ac516152987a63095d729a8bfe140801e0f955cf146987a478c25e1404fb33858fb227751df61198be0528b1e11551d72d091d33ae90263f34e7713d84fa00789ea0f944931248b772dd89e62de4d7335c84862db483f0e680b612783fd07ad04e39d41e7079802a07a4823475883e474883a20891ed475d1e247491de20991d5478d1e2574882a57551e32108836573483f211883e20c95e9474d1e247a882e47454bb02c8a7a0ff53c34f08abe52e5c7723488ce051814e2614aeb0528b121174ae72ba89e22b95c7304f846a0655c6f2c78ba95a5d6965a6890571ac342013477b29e84011dbc77a235876d719c6ca2278a661c15c632c68b162615c5f24d8325716d0363e05c575678b3a5695c5326e871a1e288562035c4f30185012eccb1e1174baf2ec89f62eb5c4b24e83250cac33618e862d0c5c32a237831529dca762bf8b95711cb4e2d68a19710cb522d78a1970fc4da16e5c3b2f28bc26f95c3761583026205c330e483bd) (ReplayFast.packedGroup 6 0x3b9cee6755d0363c25d533499cc9753dcce4045d4b4168f733fd8f71751cd323725c3f32485ee70f5d43136832922ac2a622a5d3f2468ab633b5ce726c86967395d3b2a68ae1230c8c21ce5d373298d1174cca560f65d2f270869a74b80ba0df5d2f270869a7379c360cf804d74ac9a622a5d270a4804d748c9823614eeb4078ee9747cca23268a19400d00e4005d1b26f86a237289820dd5d173508d3e2865d1321e89a222a5d0f21e88a9742c6ea2285d07216878a1f85d032928b6d73fc77e1fb5cfb21e88a1620c9aa2c19881048c25e13d411f04780160485cf72a38a4a2b85cf33118c622865cef37d86a21af5ceb24e831d739cb8a3685ce317a85b9737c9c21a682ea0dd5cdb24e9c61735c34207083713bccf323bc5cd372b8f81733d04e4125ccb26c8c961a48d9d731c6726d35cc31c6877572fd03640c5cb740e9cb62265cbb136855d3d3c73e3e090363d35cab24e9ca972dd01e3e15cb340c9caf40d905172ac2d20c75ca72a38dc5718c2da0c74c5f21e8c5e7188a19728cc3e3148a193a1cfaa3a14e6740d8e65727c2da32d85d9726cd263585c973279c833199c6724a8d1170dc3420dd43bf01e83bd631c9a21ba88a5630caaa2a9890562fcb1e2e94a2732d8dc9283ca263328ac5140ca06283826614058bb28389f602f841162dca662278c8562cca4a2b758ab2938add620ca4a2dc587b08881954cdc5aa29f93353b6caa22e941a72968d85067c19e00681a53a4ceda3a4587324c890561ac93a0c8585704f844d611c3ae1718a9a103548b0eb948960fca6631e52c73338c2d3afcb061254ea32bf84ae04c8445141c3ae14149d32a68779272c0b6127839227283fe27189d20ee92c64ee49cb0e48ea23a9902640a8e8a3af83ba27293b93c9cfe63c955eb2a38ba5575c38e4ac548b097857a71e53bb04c849e11153370e4841a12d83f94b2c6c21ec86e54b1ceba3a24f473e98f45478c4063a251df0d481652c4c13e2c4845b11a84593ffcbba3ff51d704b8175431c6c222486e1402c25e401c3ae1404fff2bc8b3d3f8ca4e2b84d1f0279c65343cd0e2368d1d3f0d00e3f04fdb2c18b6d38fd02a38f4fd326a8d853d0cec20f4883d3c7c69e2e94f1b2818ba5380ce020044ef70e585a61394e0b38280113b6d00e3c84ed70db81dd3aad00e3f547071b287da1c14e771b08a3e22486e5364d0263b54d83360895a3644e631b28705396c0d22414e2336e8ba5386cfda383ce1a3834e172a38ae1383cf260d48655381ca8e2b74b7b3d089db3f99005193cafa0e6812e1ec864d1dec0ca1044653102840e00a89f6117464f4758445192c3a257545670e88e75112ce223f844074098ea10f5c3a20288a6e0f843d33858ea90a2ca1a0138406286804e32e82ee17842870e8828a620864e615828614295e90a1c64e615828a62083a21de9c8662c83d219285a261c828662a83d60f78016104840a2a6859e17198b661e8a2a092844a189989616098c22248cd22fe8b7a13a444b0a2877a16898720a198aa0e883d60f780161048aa262f8afe10285c661e809260f812e167864a19398563988eda3858ec211242871de864a0f485660a143d7193985629a98c20a2877a7218a561db8f1e62098b63348a1e27885a261c864a0f498b201d86c20e8840e10480aa032984604c86520f598aa171987a0928bfa0048c322768e01194c59e193985629a98c20a2877a7218a561db8f1e62098b63348a1e19283d20a198aa1718e05168c3a2168464b0a283a20e69872168c5a20f789e611445a3005801a10489f611545670f4828a0e883d661c845211389e600683dd0f5c62218a85650f4c28a72198b20e883da0f483d50a1c28a1de83a20a1801a00a83de2788411159d87a15998950a1c64e615828a72198b219298c22248a3e62083a20a180920f78a5629898b662e8cd216886526258566381d87a2fe8e622decc323b589db4098ff9194d8562248a3e6208d5a30e8ffe3838ef670d8615168c9e21de83a27264287193828a1de9c8662083a20a1859e168987a15998964b28a620f78016102428760f864e615828a1de9c8662c864a630889228f98820a1856662592ca0d58a622de86523c88e164008c3a3308cd262d8a9a2b7428761598c2224807661e824a3988ed63818e5a0a1464b19398560a298820e88a6a0f783da0248576160983e61e98960d5824a18785a21388ed63818f1a192477b0a283a21de98c229a89da62585820f64e6309284e1276c28a61a8e62276987219398563f4983e0d583a262a92c612d84b24774fd30a2877a6308a6a3cdc3a202483dd398c77a630986a0e5864e615828a6208e6262e8f366258fd261c900a0148092028983e62c87e60d5812e28d87b25229c9605d987a38e824a16986263818ed6138500b1de98c23988f3662598ba3f498722be8a6a61a839619398560a298820e883e615d987a09285a618984e23b68e163b09c821124fd31de98c23988a6a61a828a0e883de)) (q (ReplayFast.packedGroup 6 0x26c82c63258f5a4178d991fec7fa7528d99796c98e09e8c2a2265e570ba8cb61a985d9794c97a1fb5e4f32d86a63755e3f3239e3d792cf723a05e4777c8985770cc0e7705e432e28da178fcb863665e3b022807e1f95e3732b84f23025e334149cbe4065dff248860677f5e2f00e82ad78ac9fa31d426b0b88269789cb1e1155ddb17e9dd9788c71a2035db377c8d8574bc08a1be48c33068ab62305ce72968b6d615c25a0dc54bb0b7804d4eecc8e4b2cd26367426b13b8269413ca661bf50371e28809321cb8e2004c7f32189ea31f502b34b8d9d409ccb6372501f29486fd406c99e34a8642358473f2ad873d403c0a229b83e53ffcd323714ff71e087f93fbcb8a1a38da53facd267394fe73298d15030c0ba030880d3f2c08202288a5317c0c224147672968a5e34288fa1d94be326b8be1310cc423174fb73798fed3ebc2ea74b4f873259db1357cde635745571558f850efca460ef4e1f0e98e1d194c3aa1944fab2888ffd3e9c46a6154fa30ea8e1d116c3aa1164f9f0e593b93ccca364b24d732c28d7113ac42e52e43f70e583f50e7c39e13a44e70e784e5138c39e13843ff0e583fd0fec3960fe44470e684451b7c6c21b746e31b086e11b9c6c21b943bb0e483b90f1c3920f1489b21d8899367c9b2367436726d8365368c9b23684d9b26c8d9936ac9b236a480326b88011fec9ae1fe47ff26b87fd0f0c3920f043b70e483b53c5cf323c54f933ea8f913d6cfaa3d64e6f3ea8e6d3d5cfaa3d54013403801138bd00e38b4efb4038ef9382d02a3824f3b40a8f393a3d02a3a34a8b3fd8a893d9cff63d94eb73fd8eb5232d01e2324f9b40790193b7d01e3b74f5f40d8f5d3e3d04e3e34f074138f053cbcf2e3fa4f973cb8fc93decf2e3de4f4b3cb8f49394cfa63944e333e98e313bfcfe63bf4e5f3f98e5d277d02627747874098785380d0263804a8b3ed8a89277cfae277494b3e789493e4cfa22524f8f3e589493d7cf9a25248cb3e388c93d6cf9223247873d68785384cf5e1e140133848011787ca7a100c3961005d0b24989a27425e1b0b48375369c9b236946ef26986ed729c9be7295de324e9de170dc9c270d41230eb812139dc07639d4ea30e68ea11dec3a61de4aeb0ea8ae971ec3ae71e464b15d8649713c3ae7134bb30ea8bb10f9c3a20f943e30e883e11c0c6ca1c04c0b2208c0909ac88609a43db0e883d90f7c3a20f744170e98415113c3aa11344130e98411103c3a6103440b0e9840922cc87a22c48a721e88a522bc87a22b46fb1b286f91bfc6ca1bf480f26e880d117c3aa11744530ea8451115c3aa115481326e8811202c9ba202481726e8815206c9ba2064dd726f8dd5371c9be3714dcf26f8dcd13fc3ae13f44f70eb84f513ec3ae13e5c4b0b69c490dfc9c20df437327083710ddc9c20dd4dcb26f8dc9374c9be3745da734c9da5751c69e7514b130ea8b11274c3a627441570ea8155168c4621685e1713c8a191c7c71e2415e131e287e90dec9c20de5e0f7538ce5735c07e0454c6b27e8add1bbc87a31a86ed729ccb27295cb7240831d3e2c9ba1c689053e1c54a1569a2d3dac9c27354f631d189053cfcc2a72d4eab3aa8f3d225c2d271747bb24388762678b3a1b68f6a2258f8a3e18faa40790423d88d660d487b93dac99e0d3834a35987ba4108faa3da5cb721d899e1919cb5782ddba4105e072958ae172dcd6209f9cb575bc3ee6af41cb75b8ce9070c1c2072804d780c5f63248ce577fcc8e3778d26267864630790323585dfb4058cdd77dc2a675f4beb2ab8b2e2fa5d330e89d3177ccd3a34d8a1977bc95e2608d8d3d4d01e3d44e733cc8e71412ccee404904e26c904a3675deb3299de73168d1172bcd2e26c867a3258d9d3c2dcae3c25de33298d19750cd2e19e9d4173fcc5a3434be32f887fa2cb9cfd777c5f6776cc9233b48ab24b88a9289c9c21a98a25062c18a0135dd721d889552dcaba2b094b51cec70e1ce4ed33fd8ed21325d2b24a9d29620d8823605dd30e88591773cd1a2a58905772cdee771cc9e3445dbf1649dbe16548ab31c88a9770c87609b889976fc09a0f75dbb3ea8f893dbd04e3db5db73168d853fbc9b23238fed722c3aa7225db31a39d9d3fbcb8a2fc8da67338fed74ac87a74a5daf22e88b616f5dab21d891209f8c222648899742c87a74258c721e98c53fccff63fc48a3237890234446ef1bb88a1769c9be37b8c9e3725d2b3159d2922ac87a26988a9768c2d227083720c9831e070829275a5d9f0fb85bd766c4ca765d05a764cff63b45d8f21e88a940ccce6175c5d640c5d8b75b8ce5357c98e35745d740d9015174c5d224085d5357cd2632388762448c1a3575d8734a8c1e760c63e35848c32308cdd751ccb67515d7f0b69d7b24b831d751c9be37c9d4575dc876306889975cc8060794f830449c5d357c89a3e08f8a40d8faa40590524108cde3668bba3575d6f716901575ac10a040804d759cc223395d630c9831e0209d2d757c5ba756c62e) (ReplayFast.packedGroup 6 0x5a98d8e356944581ec46211e968181dc8f6234a0760c7568723d88d25a1a0760c7a06b819a06a4ae607715f9692818e0624ae60734d2a06f48e838a4666063818a06681ac38248e60672709349818c3a223d89c223483260a4934a05fc38642e919a05f9d695a1d40e23d88d2189847a5a1857259c968a0c7834e817c30248257975e59f371899f35816caa21de605701a83b5457d7de5aa89c20d881fa0d484ce4575a5b26e89c205280ca07b58af24e8d19617c53a1509a5116dc5b610d843262b53571a086964d545b7696843e61745b316d88c616c605301b86de72481697f3c05e70c5b1b03480ca2035a3328e99d271f8b41687cb062a888062ea59d301a9c31595c74e595452314899b61539a15148c52214799953b9c5ea3b959bf37e9de5366cc8e3798d99172c5ca6749a3214a9b19667c07e0879fcd172c5ca66f854268745cb1448516667426309885ca13f604f2c18b69812c80a206822e21b604724a89a63159cf94eecdde4ee5e4726a9e45342c752294808a1c0425b2928a5a342414709681460135e4334b9e41810c2ea1a6837d33acc922b08ce980fcbfa3bd46ff0228a521d486fd49dcaba2ad941948fd27617985ea48f527749d85f24fb603b0fb868e6a4603718085ee181922d80cd13244e90f642e90da80bcaba17da02b0fb9a95809ca5e2998d814c1d3062ae92b54afd2be2ad92b552dc6720fb9ac54f0d3be52d93c253860232038ba9807c59a806c25e1416017088823e203601344e8ab6444600f29883dd6e7d132444882e4465b9b6e69ba22f49b9d802d19a4ae838e48e60076428cda64960037fd92e90f6ca6a0f65fff7c38add301cdf230186bd7fed2f26badf8249f5a136ba85126845ff70e193817fcd1ce7fbc3864e34c0719894a230186621979d4652684da5234dcf55c95c213695a1301cdf21988d323738c067facb1e1144c07301866276994d5656c03a0ae4c07751865e37c8c061988d323739fea6565e8f46e92de0e39265656db126b7947612684a669e9e8e6565feb52385ee5265fe773e82b9670dfe66709a261529991670c54615099c17f9db2666d855a6855fe30748ba97f7ca620f65fdb02382b97a3caa27a35fd72a48cbd40acc8e40a5fd307681d60135fcf04e81997f2c09a22c5fc702680a22295fc327f8a0a2ea5fbf2798ba97eedcfa7ee9d0d301c4fa3018c023725fbb02782ad631c9266315fb7023809622941c30b781c17ecddf236241c30709c6b0b7837e0de82e671a5faf34a8d617eac13a07841cf1c981ce20342df0cf82de0dd5fa77b186dd7e8d32a377932d7e7c33a18f8d2a7dc5c3f19d82ca70f833a3bb8e860d95f9b0e391f97e5c9aa7e4cb663624ee376a827e18e84da3b85f8f2b280f238c8fc57e2dd423c29cad7e1c80621947ff1e087fd7e0c38e4725f7f4a88de64a55f7b47d8de64805f7709f99ed52ec2e652e47bb20e87b97dcc4da19d9d5a70f5f1f3249f1d7dbc8da2379d197dac6a237241cb24481ca2265f6734a8b3a3595c3f0b29c3d281ca062dc5f077c1836570fc67670f4f933e490413b8cee21575f632c98e417d7cee272e5033307903156bcc1e3069569561d5c637795c9542c09a29a83e54e5d39619e86924da54ff2ad8fb54ded37a56195ae1a094fd4ded39654286764de53971a286721a393957d6d2a24ed838a4805f570278e617c7cde67c75f5337995bd7d3c98a2265f4b1d587422415f472a58a922414f4f20e8f4d7ccd2967cc93a97d0df0e77c5f3f56a8de65675f0f2939f0d7cec4da4724e930ee8e921955f374e392820e291cd7ccc38a47d583755b8de655e506341891f960bd82e35698357cbc6da7755f2b3079e0f3499e0e3675f273238c9256a50634a6838a4eb4ef33bc90613b8ddba3b85cbb18f9cb97c8dd4e72b55575548c1a555503340c9d853b9c2c616ec4da19e8c967508ee616e5f1f7839cad7c6cd261a1901a72c8d9d519c6921a594650afc60667542b70af801e0ad5f173068ce57c4cb8a3694fb32e28bf1384cfb23845f0f2928d817c2caae2fd5f0779288017c0cd2e1a08d9d735c0be7355eff1b489857becc2a7605ef73298df67b7869e3468dca3748c627bcca8e7455eef3728dd27b78d1a3508d3e7baca8e2938a19790c6827905ee737994dd7b8c60a2ae80da1105edf37d9dc5760cd2a7605edb32d8b9e7b45ed71828aba33c5ed31a79d163725ecf37a94d97b2c3c67b1cf4a3a75ec32e78b9a2865ebf29786fd7aec04e7adc34207583717acc27e67c5eaf34a8f8d7aac2ca7548c9623290557a9c9fa31e4f1718b8f164115ea30b58119065c13a06549471c688091edc9461ed5e9f04483157a6ca661c05e97073804d7a4c70229787e97a3c0ca1055e8b2b09ddd7a1de523635e8337b8d3279fcc9e3715e7b09b9e7703583154b2cc964b248c33d48f9a2305e7329b8e6179bc9020c95e6b0b48325799c71a2195e631a983753d3c6da2628f4e7755d8b7628899797c0961bf5d4b))) (q (q (ReplayFast.packedGroup 6 0x5db84ae18891b65fd86261719791594c9ba5d381b312b81b1591c17e26e89be2eb8f261338a9a10480be59184325d384ae18891b65e98626611978d591c4ce59084ae18891b6594862661196453c9cf265ec4b4726e89be2eb84ce118846e11a8b465ec971e3c9c43610c98225a196652d1cec65c696763c98e1a2bc8faa5c58a9a2d18b4a2f08a1e28d97122b8874a5c34f2726e87961ea88665c44ec726e8ec65eb968a2bc8a3a01a83c63a7844a2d287961ea88665ea4ec726e843610c8ec602f84122a696a2606806a2bc8a3a0f18e9e1128b4a1e587aa21998113b1c9ba58d966201a8af228e83c63a7844a2d287961ea88665964e0f5b196b610d84325b5968658e4b3f272817e14289ba26f84ce2eb8b3e383846259796aa5b196d25ae4e0f142817e26e89be2eb8b3e1338d023c996aa5b196c22bf8e0e5ae841a59b847a5ad4e0f04b84463838ec55aac9ba06c4f275b7973e5df965e11e847e5aa98262be8f9e3b18f2681a86552cfcb3e59e96de5cf849e5df567b59e84ba12896c159ed6ba12b97292cfc46211b846a59796e25ae96f25ce967a12f8a3a2bc806a5cd83c61ad8e9e5d0844a2cf56e312e96c65b4c41a5ad565f5cf97b2106971d551c8f223d85e1459c0ca102515f25989be2709e361aa4d034578d4605f89ba26f89c22eb916613381e65b396de34096e635496da11f846e5ad96c212a84a25b496ba5b1843610c979a5974d0335189be1ad8dfe5b496c660396c2118846e5ad96da10d8d5a5b58d025b855235ef9545470c3524b75167133953226e89be2eb89c207996de5bb8b8654f515f26e916645797ba81f97fe13381b347081b2547cb8654741b326e89c246f937606c95215efcde254c57bb459915e5ef97ba05f57fb2bc8b415eecd4626e89be2eb97fe12e84ae5cd975e168846e5c297fa3568d52600980a37f97a634084365fd515f26e89be5ee84be1298bae5df846a45757bb26e89be27084ce18891b64708bae11a86864db93762e1915d188c9ba26f89c213391b64708bae1a1936e4dd8b865f786225df4a771fd8a755a4d65e5cd51970208119459c6b645945c7171965d459d69281f8d4605f97ba465982e60a97065c784ce11b848a5be916659d582f133846e122a07560ac17e1068432133846e122982e5e6c8f223d89c223485c61638592296979a0c9964e5919f36590579b02f8082104982a045519705f91a65c884ce46557235e69721465d19635188f2106843245c85c6163966a02f80821048116278982b27e8a9a62b82a631d566b59a964d5f8c0be10457bb133a06e60a97225f897b981bc46e122a07681b96765be9706459971d81dd7a25ec974e459968981bc4361068432597982f5cf973259e972a459c35207e84ae459582b5e697e2469d1a65e857e310d841a10c965e45c579b5c18d525c6565f103840a2a680be597579702f84095a4c46281f97965f7975612b847a133969207e91b95e5c47e11888f627088d2465857616284ce0c79796354978a7cd97995e5c9c25e5977559ad66235496695a1c0be4d1ca9a104519746597e25fb8d4a5f551a75eb8d525ee519760b8d52353982945cd7325d08d525ce417f196817e26e89c213381e645c919613b96cd465d3465a1517326e89be2eb89c207991a64619172465919e4f481ba5b753d32e28b864f4606b0d497dd819c1f602b80e94d1c9ba27081b606b9345603c4aa12996dd13bc3524ae428b23c88f617684ee13c82895acca422fe8c2d5abc41200d8a194dfc0b24df56a702f969b2a884115a5c9ba270822a079417f196817d5a0c0b2100567326e89c202e81ed11cc0ba078417f11c850a23b88f223d88d25ab96723a28e9e101844a05f846e11a96925a9969628e968259ea06a5aa8af22cf86b65ac568311a89ba26f89ca59b8e922eb96a93a4c0b612e937d272c9ba27084ce079417f142847259c8e8a3ae96ae26e89c205f969a5d7a07e5ff8ea254096d105fc50a11c96723a7844a3a28eba26e89be23d89c223484ce1ad81e65a08bae60c96de5aa977e5f7848a272a066609973e81b8a3a35483a60c9831e0a4817e3a456835a08afe3a896e659b96ce12296da28e8b3d5a0d6825d5978a122977628e8af22cfcbbe3548b3d5bbc9ba54756af26f96ee504980e1a596ad603d6ee27093415bbd6ee1a096ad5bbc9be5bb89c24d356ef1a1867e4f656af26f89c25a7d3ce4f686864ce56730e483be0ed83ba017807228b8a4228ea0765bb848a5a7963659ca0825ab56ef59896ee60a980e820c89e342607f26e89be2eb6077606848a5a8550308881e511cc47281d9501549c30a03a55035be89ba26f89c213381e62eb96b65c784ae5a191854dfca7e0ff51c326e89be270937e54981b247051b726e89c24da950206c91b52d5cb56286607711c846a59d606b26e89be2c78aa22ed60630528bb15a1c9ba270933a06c93d13accf963ac447381a968625988f625388d281d86360c7858a81896825ab8472) (ReplayFast.packedGroup 6 0x1fe498b2629f2d33ac5f633a571f2659f655c6c33a7dc4f4f2438f4d5c5c9227b5476729287655c4c51a80f4fef3258fed5c3c54a617539736593953facde23fa570b2489dd91e1c6c61e156e319796e151cca6651c57072a398b15bfc08657356fb0ba9e615bcc91679643bf0e483bd387c46e3874fa311b8fa13ccc06e3cc4d5f26c8d5d542c58a54246ef24986ed367cc8e36756ef0b483263da9d695b9db6e64287b26d856e337e96df3168d815b6d05272f9c995b5cc9e37d98ad59bc86259b56d31b28a1227b892e2299cfa0a98c795b3c93a7b7430f0c389055b1d9c2675851266856c32af94b55aecba620656b72608d895abe01244c56ab13390d15a8d0960e190715a5c3824275693063968b0e3907159ed07e0e3909558dccb658d566f1b286ce04489361da566b24e9de9599c92a229564324e887e1b38ca658dc2da24155031a79c9d532cc5a24e9dc9116ca1a11690ee54096361ab94c958dd47a44e8dda01286be58e914a3789636450563b1a7850558dc04a3168d0e1419dea551c9322b85503286845a43b94ca1ab8a1a441947a44e8dda0108036436845e43484ce41c90ba5ab95024508de2452869e1a890f642781de0fb81ae651993e1899941540cc5a16494e711f8d81532cdda1af8d7319690d1116ca1a51e913a3768026012850a0f8910640194ca1ab8d72540845a53990f5116c6d21b385d232985da37488de4528d1a2e189d21164d731ab802614283e24368ba67698c9e4508dca256898235c954658d9b466e1851269756371b286d22ce911643484821fb554719f86724279cde43d5503441950243686721a090f64528ca637455036e29a621449b49532c50a012900600983e2532950243d869e4368ba64528b8a531d4c65519a361479b71551c5121439a4d540d106539c4da167803642e841643685e60fb9a79532cdda1af54c76889b2214d9b35520d07e0e0909551fdb721699ab551ec6d21b3804200d8de637a914a4508c061a8909e436948251e947e2e3911a206880a08c81dd520cde64528dea4508c06436803675184161a8909e33086d21b38b7e7f0947e06a81ae20390722178ada80c547f379914a37a914230191061a8909e0ce9d4643d82ca436866e0d98e8276484ca0fb90b951ec6d21b381aa06e845b206911904fc13e116479307187922034b0b8138b6a2c28dc551cc89e1c053672a38b1628653630529e254d7c9227c89dd94d5d35a4ccd24a469c3824b351734d690e70e092491c1c0962978705438c7521f848f337993a9234d17223c817e43888d223dc23613448d354096c623d88d24399639438c17e23d88d246990e259b968a5a590e658d51a723d88d25b397a25a5964e439c3260c29249438c17e0d492cd3c9d53e54d8de654c4e0f43890e628648f3383817e46986b651d81aa26e88f226f88d281f8f2612b967a5d3978a4cc8d1a5db8cda5318b9253953332a6935210493be5be80be10c96413c9d77e127973e4cc93525c78f264ef53532a68a560f7801610453335ec983226e88f227088d26088d1a33694c606e935d469ce0e5d7817e81f91a612b97fd469e07e5ff89ba26f94725208b8651e517305f89be27091724d494821a1946945cc17e26f89c245c93564d9517305f89be1a5867e52b4e0f383817e45c9546113845200a89f61045173383817e45c93be46985c545cc17e45c51a726f89c252694761a2868e4d9517311384520069331383d6661ad9172168817e259894e3628e0e5c893be469843259a98ba1144e0f45c85a2696817e26e89c24ef947e4d894ca06e8e0d59dc14a113517305f9172006844d45cc94e1ad89665998d8a05f93be59d94da4699722106917159dc17e0f789e6114566705f8fa1540c9ba27095013e9c3aa3e956632ca8a1913ac39613a565f08d9cd5596c0be045565327d8455591c092803533327983dd46dca563cd515f2a6840d3eaca563cac0860f74ec73a68e3203a4e1b38c8e99340c9f62dc4b471d78e152cfc75e046464f28d864d272ca9a25ac0be10546232be844505fc65a05f45c75e9970a106843610c96910a2caa210341b32e4953105fcd0205f850a26e89be272828a5b384ce2eb97de17181b25d545c726e89be2eb97de5e8846211b846a5c18ec6106973112fc6560598e4a3ca428b2cf83a62728d0205f850a26e896a25889be1338bae2d185c612f97b25c783ca11e828a056982210f966602f840a104811627f804e09ac29209a44bf2728b3e171850a05f8d022d184ce12f828a5be8e0e12b862246d970a18998465bf428b2a6841200d802a005840e26e89be2eb83a625989620f3847e2b78b2a73c96ae457828912fc9ca2cf85c6142817e3408b46133964611e847e12f96da59b96d63868fa912fc50a05f8d022728b3e1338b46171964611f896625396aa12f84ae81e976e5d797761ad8bba36283524cc564726e96fa06c8e0d171c50a05f8d022d189ba26f8bae13383b23838f26591965210d8432)) (q (ReplayFast.packedGroup 6 0x73cc0d21044f1734a8f16358504f34a84da18f9cf12a4cd863438d122a49df1041c2d60419c5d3f2cfca41361473189f372928d0d3e7c6827cd4a0f2f48a0d3d0cf423e756633278dd12dec87e220896e25c966128fca3e2de50c7294870130ec7a21cb86dd2dec8924318b7a30e61437d28ae571fc2da24d9e610f1dc7e0f1613f00a801a046613b4808dde47f613700a801a04561332f097f971cc23601f9c7184bcbfa0e74e1b0188e1a03c4e5304c8ea206f8e523b2612b28b83c1849c41a0f061231a88c05513cde2513611f02e9fa97a8c31e7a88315846e11a150852a6ca611b6768512671428309282811dbe1121db886d7ced1ce7ce91c5845d8a61cc9bd1844c93221b610b84295a560ad82a62c5f7730a9f75386ce1a0ef610f052845d842cdea56761073778dea58861030518375746c2d237d8c9e74660ff746a0fb236814583dc93a051c3260c780ba020814583cc0864fdca560f853f34fc8c064fd60ef0fb93e583ac88621e82b95d7c6822e29c090a8c92e0a8975d839cbfe13e60e30ce82ca19d8365650c58a65060df02b805607d80f1836ca2229e87362f58ac9763ca2a13a86de3ce8ea5694c92e7635a276949a266ce85366c95a538369a521449b75836c50e1479a3981ec3a281e83e1835c5e60fb84da69e60d382686a9833c69a1af60cb1a78cb637d892a7bb60c70fb84c9830c93a3445667320966631e60bf02183e1665c0660d581655b7d99614c9a392c8cb22114466719996dd82ecc9217d868982dccb637560b332d845e2c88dc582bc2d20df60ab0158a221eca0a71cc86dd828d9ca6758552665609f1348f822b8609b24e82da7129cda329a0977789d3652296861775da3768833e5bb60935f88325823c2da717810e3eb608b0bb85d95cfc2da329973d821cad62b49d1500fc03200f81dd51ec9ee51e4ceb2468ce91d9c9321d9498b2438989423c21e42348c324388c17aac9b27aa5ed332d9ed151ec9fe51e608324a8dfa3159d353b4ced23a0607b0098a1981dcd2635944ff221888213f606f17c8f851c9c78a1c95d1324a9d1181acca61648d0e3448a56237893274e85dd32fc03601086ce077880d2a7ca9e32f473f1b6873d7bfc87e7bf604f1fb87e61e2886980fcb6636360332218882141601f19f867646c60133068cdd251c78a2158945803ccb61a78dd17f1c7222415fb72b0860233b5f737d18add7d9c74a0915f3734b90497cbcaba7775f2b09d889979bc02201182ad1bdc6f622c54730279471743c8da79b504f229904e743504b32390491bcc9360a886f148cd22606e92317c5caba2fc5d9f0b68f811a2c2ca1a29d9d7c1c08e0ac5ea720b870e06e9ea57b5c2ca0d95eaf4158f9a3375cd34ee9cd25745ea719f8b8e7c14c871c38c857a5c0ba0135e932449f157a2c3ee4b75e732469e8960bc05e0f050477a487e13d9c29e0c54793216879139cc78a21687e939ac0ca07746f31bc8fca7ed9fc602947b739a8e723d990461ed55d3263982d50adf9e4bc541750595d22b09429505caba2ad941560fc8a660f9d0d799cb3a4c85e371809e35792de4a56b9575798ccba1c75e5b58588aa55e485f1c6885e5cd5e4b14295ae308961131bcc6e3138a1978dcaba3385bc76f187b26455ddb2ad970938fce3e38a5da77b08dc5762c8be3d74ff73068d611ffc82606e836679287fd3e3c7823db8f8e22f8ff5760c0925eb5d772789ea5153db761539a39759c52268b9b0e14a99c973ccf167605cd727b8a1231e5cb727b89fe2b7582b27898292b6c9ee27f8ad95aec9fe1b38a0a1b496b9709c6aa1af5b4b2449d896d1c13a6965a6356a868a54f5a5f7e79599696c0ba0774caf17885d232b900568dc0a279c494b2328949688dca67ff594302683e164fc75e2b943e702683e5617e01e164582304e81dd5e6c40a10380ce6304a0727a8a054ffcdf25e645fb608860a17e93fd2fdcaba2fd58337539d3d407c74a407582f2449d7560ac9f62da58273569c25608d23617d9279606c8da23785d9604c0ba045580f1a79025600ca6a11e8f355e8c47e2dd4e635e8926e18092390b8c5d217882e24014a67299809639857ff32d8dd15ccc9b65cc57f7244891a57657bb7e7940d0f9ca620f941c70719e955ecc38a46e57af29a83e15ead7aa1a1869654157ab572867e54f57a73239f295e8c60618293e531dca5a31d47271c988195e6cd3236247f323687f15e4c68640a476f1dc9e661db578f01f85e208d978b02f81195dfca6a31e4813204881a1c6886d5ddc60a18193e95dbdcce7c0575f3f283195d5c5d633851932ad8aba46447ff2e387fd24fc01600681dd1edcd6624f87b54c1c6ce21f89054afd3062b092bd5d3c8ce23a831d5d0c8da72d573f0eb83a6177573b239888240185dd5cdc7761da8a52398508f02e807e04650872449d6533cd052755862d03fd08e421804d03ec0fa00080fd338cce222d8cf15ccc33a7ab572b166858e2ff85055c8cc8e34b8b86) (ReplayFast.packedGroup 6 0x2b85c2f6bd9aae12799756eaca4a2da5ba36ff9b061289abd6d2cc226d25b970b3829273a5a9b30886066d2587337e96e23438b2e7c2582f2be8f415efc2da17883260c780be46556371cca051574c9be58d4c5f0b58c5d53dca4260b45af18a849a16b94f5421cc8e4214b232c89fea37150132b88ade3299871353cd4e70e9bd62ee9bd9353dbde6fa8bd66fd4ce724a89a62a445bb074a04113ccc1a4069e0a57440e7541947603994fa1a6937213c95361ada09a35340e713c953603986ae16785ba54e8c5a30f94f213e84da4f585e640445bb5ef926616e953e1ab86b64f585f254c8de23399b79615c38e4b757bf16e953e16786aa13c953603986ae1ad893a0b49cea0c9948a61594f216292de19093d65e597be685db7a695841a6af58571ab863e136a17e6c358270b483265bb822a61557b327d8a9a7399ab1404db0e18e92dd353c4ce5ec9265339c6424b745bb1a88d4e4dc44f34b785ba49984f20398c0e404953e3399531470c38e46e501316e92661a89a99339c92219b8c8e3798ce64049cce3678d2e54145bb13c80e63038d4e4dc869a1a882d254194fa54f92de54c9f1e24288ba244831e16e952a0a994f1353d2de0e191ba133947513cc0e63039a1646e95324f5860218285f62ae94f249994fa1a6869e0b69df64dc953e5418f825fd84f1155c3420dc43e732383e513ccc8e37983e77ab9791039c6ae1ad80e60f98d0e54d9476133847e4f591ba54c8d822ae953a8648dea611982670b43e703983e61ab90d629585564dc869a3539dbe0f784f20078505353c5564dc86a254f91c203986ae1ad847e54c8d82353455747080e61ab86b66e584ce11f91ba54c8556360953654e8de254f96ce0e292656e5c0e629583e61ab90d63ea9dbe15c92de0c5a185470c0e629583e61ab90d647084ce3ea9dbe0f784f215c801e4b783164999a226a6c3824dc5a231a68505470c0e64f586ae0f988d21ad866e43690d646e8cca360953a4b783860e39372499a0fe1a6953e54194fa3499a9a0cd9cae6de97ea41485f6755953618b893a169979a6af4ccb11f84d1039c6ae0f986b6166859209b84f233291c251d84ce4f591ba54c9a226859536039953a4b79a9b1909505685da164f55a233439536685c5f653e869a86251c333286ae1ad91c23439536611d8463368cce6fb58477008cd26fc51c333283e61ab85921ad98464709a566af841a4f551c34709475643c4321099a01621ca8e2c1845961ddaaa1069a41470c3e61ab859213c859a097826e1ad93d6155953254d963a0398f4f54f8d4f3789539332c6ae0f9859a1ad8d4e6de9b763329b6a3d3947612284ce64291ba07e821608399626d9987e02e875e4654f4f8639b75155ccc254c8de637a8555353cd4e51d4ccb2ab8cca3439535353d3d61ad84ce46e95323538d0e54d8aba8644d4f54c84ce46e93d662183e61ab859214286b66118d4e54d8ae661d872a6a79a3e1078a42622875e1d49ba26e5884201e9eca1b74d4f0f986ae16495324f5988613c859a09b86b6039953a3538d5a6eb848a470990d039caae43690d65b89c422d98ca22b49512719a0c2543952a49980e63d358870f986ae16484f2166825e1ad90da4359bb268e947613393d646e953261d9536343963a611953e6a68de2107953a62196e27108ca22b4a0c2047587754c93d63308aba37a8de6864855754e953e149cd3268843e71ab94f20f9a19a1499876153e0a2155854d61dd87654d9baa53c452761d953653c9baa1ab94f261d95361ad9a150f9d87654d94f21ab86b614983e64998606685da1611f94750f9d4f20f99a166eac6024f543e711f83e65bf8315685cd8254ea1823079ba9149d4f21ab9a26867852614f85531549a1561dd4f21ab86b6343947613393d646ea17a865a1a2499a09a83094fa74385e6035a0f261da1a71499a25868c5fe0369876149988683c9a2561ddb2661d855283c9a15865d47613391ba13ca19a0989cea499838a4dc869a13e617b53c86ae86594761ad8d0e53c86ae29583e211f809a360a17a54e9b7a6dd8d4a6db619f53c86ae686a19d865e196867a1a28669a1b869851a1519a19869da2e14b9b0d868c6ae85e99c9867c6ae53ca19667b9a26866c4f240261975c385566dd61870e0926513cd476861953627e89ea1ad84ce4f591ba54c8ade2aea19217d860253e84f253c61936e98de637a953e54ea122862618f3609b6e3529539862d2de0e19371861cbfe30089fa27a86b634489321ad8ae234361833079b763549bb185ee17a4999cda53ea17f17993d585ec5fe4f561771a78cb67279c4e372617326f869e32d890625c8dc985bd8ae29396cd85aca3a674616732985d9858c2da176615f37e9cfd856dcda71280820ae61572788a9a3208d151a2c5e61a2615372c971d83fc6a20b49e1a83f837d83de0f60df4cf31368cf272b5807601979a6b4614f34a86420cd862d852c6ae1ae9b91289ca26840c9825be60af840a0ad)))) (q (q (q (ReplayFast.packedGroup 6 0xfb94966a5949217d94a9525c3a671a91660a286a237f9b0a70a84ae66254930fb8cb252d86b66b5548769c9a8151ac5f61799495280c2d273a893a43490ce60949f30b48f6a4ef8cb216789c2536a1224b394de51a9d4237e893a73a8f820c997965b094920488a0227c8ae26d58abe5279ce65215b576d59ba61699ad527cc9ee27c9825280c9fe2808ca275a56c324e8dfa19799be8578ca25b05d434ef9d4222a8f824f08cb25289cae4158f9a53597f67775d4351a9d41524ccb25249ce652958df63783526915d4332c94a25239ce70cd8d2e18e8cf1738c67a3259ce272b5a9b09c89926a65ce33bc9c470b184da7385c3f1d18d1522bc2a622b57230a99d11366cb865c88d993e4cf925c75a7b40b971d5c8d7227629051478d1e27f34d5f09d8d5d5b0df0e2b84cb35b08cb21568dda7b9893a69e8c5a5b899be73f88a28518ca28275a7b69e949a15694de51a948e15692ce5349a7a52694de51d8b8a5288f0b3258d2e7508f0a36a5b2367f935969eccb21568dda8269ee567fc38646a57b326397b1673cc5e046458319094a1147c3ee179a03a67f9a7a1ab851e6a343db16083d9614c3ee1a38b9206d84c95bcc2c681b4cb332c96c3536855a5378de25344cb332c859e15696c286c546b1a3867a51a56c332c855a4338dda197859e7b98c5a5b8a1462819dbe3f4e01a141859a00783dd281cd363f48a0558ec9fa32e933340185d932cd332376949a4d68cb23b8c65e8334cb332ca0821569ee532cd2ce492948e09c869a0ba855a53782b60df94a251d8682673830a0e3985208a91a932acbda6db4c2330885ee3b847ff1a89f6e7bb45671ab8c05156c55a536a1224d58cb253587fe523935a528855a5368dda58e949a70f85662df8ffe23e9d0e51d8b7e06a81ba06b94c246a8242205456732c94d61ff948e58e949a17b94a2136935a70f855a5368dda301947632a9fea5b084fa15981222ff86ae15356c36b7849e86f9a7932acffe6c88caa13e563b1569d465364cb332c92cd532c0627394cb315694da32c87fe4d68382492893a751a1d532ccc9e4d68dda83093311ffd35a15694da1ff94ca4cc47ff376855a5368d321ff8dc653594d2751865e51d949a4ef828a149a02d31bcaba80a47ff53594a24d6833a15694da34c90d24338dda23e8cb632c8caa52686760b294d2301865e51d8dc258e9c4652f87fe5308c6e36189565b04c6f4d694d20b294be1ff94c243490ce31b8b0e5b0c81a06a836639f8eea82e93bd58ed4a20ce90d24338d823628c6e25589aa2ca94be59d87fe20694c1156cd461569ecd0bcc03601282f24c151a730a827a5bc85ea7d7455b376855a771963a4929f6e4694ed31a785e1318cc9e24ca086346455b43490ce351855a27889fa3188c8224aa0ca8754c6315689e251d90d24338c9e3768c6259886be7bc8aa2534856e34685d24ef89325b04c631a8935a58e9331156d47643490ce3278dda4ef855a3188c467459e7e3728b7e7b0866e1a8869e530935a52694a206e83ee3b4a0e1156d3be51d8dda52394a287286be1a7949a1038559872cd4619a57b3243889958ecdda8728c9e62b90ce434a0c22939ef2351869e52694a2534893a51d93be87183ee875963a13486ae4b3864269f9a8e8778ae22a397b22ef947d877de9e044950a876d90e618563b3119b9658e61d74ef949a5289476376948e839a1d316783ee873c5e6136a1c669e61cb3519ecf7b394d17bccc9e5989ef237261c726f828a5e6897279f455b0fb84da18f9a7e13e81221598bfe6699a021569ab969cc3ee19c9a721899aa16a0c3ee6a056c352694a25b094b186ce1b25235d5b75685b1870c40e0a28aa63744eef3bb8e8683861bf103828a32c8ffd7bfc37e0de89022609f6971ac40e459840a27f801671a5a8319c9a810d1c04201283467bf61bb0e191f186dc38e46a61b3537924a52692ce3b994a1469d1a64d65ecf7b394d57b9d4d67b994d184bc51a84b501f1f3901d797ca52797405b0c1805a03d4eb329e8aca3ac883d2e5cbc229f87f606f8b963cb8e55065c07e08d819586bc75284f587b04e98797aec2927ae5ec772188ad1b8ca461b89ec60ef61ab2748d0d7f2c0a27f261a30e3926d793d6fa2609e4d52ed4ba241619f329893a7788fe2344483332d85e1200c70e20c8801866ceea76b5e0f3068c8e783619709d9dd5864c932771618f24a8c667b75f2b2649f29744cc66744618b00a8199199dc42199618724e9da1860c3165d0875e62b617f3288c9a71056ef24e96ed75ac93a0449d6a3468d122218a4e85edf462b85da724c8c9e7b78d1a3188c468219da5829c6822e48d2e36a5e8726a8b667a1477724c8775828c8062eb53434d0867e1a0934d4d0d3421a594117dcca567dc594329a99411d1c9061d183257c7d44a1a0940d7c2c3ae0e985d17b2cde650f5e0b3789445739ca2a829400b2758401001c00a0019c3b0839525477c20e47748ef23b88d623f88e27d18746) (ReplayFast.packedGroup 6 0x3b1c41e01785420c18ec684940b707f80b55a4c9e22798ba5077c03601081dd153c54e5a4970e666854667b45531549a1a689455386985513afcba662f8ebd5a4c54e5c3853614f99a15a2c0562e5c21203c40b702d84ba04a8b9528fc25e0ac4613184859e141422704e822620180ca078407701d8a3d394c4ae394483b0189d8d1cfc83a1cf4f5701e8f5559ec0568194f0b19e8f0959bc6a27bf46e301e86e120cc2da20c4917245a19530eca3630e564714b96b1529cc9e85b51132219111520cb06740421f0879b4551ec9167ca4cbf1b48cbd4c1d6ba06351b711e91b5123c48e591473f244873d230cdea230511b7b6a00d445c91a7ed511323a973932fccbe06350ef2639ef93e3c5a66d34e5b0338e593dbcca22a698ad3d5ca467e983bd366ca3a70c40a7088822a0294cef60d957132bd1fe0e3932931ad1f64a5838e4c84be3471a1a24ba4ba350f9e0a5124adb270898623a837527bd1564a588424a249eb28e9fcd0c6c10e0c649af0ba8cad232c30218348b34e993b230693ad1f8c9ea31a478324e9e691cec40e6a045bf54ea1d2511418f06391050d1dcd60ab88b1063c5be06391390bec9be0d1418f44691325a590961e09142190899e34a818e0cd913251e85be44689ae0be912a52091162098f8e69e42fb42587824508642267818e0cd913251e85be44688762448c1a13c8f92406826e445904240f8f563fc82fa5ab9b9e4449e761ce4783063913251e911a1b287e2452878234b9e3e44a905624b88aa2698f9a73e90ee3039e3642e47e344c911a282804227f803637ca1224278baa43681ee2e381ba6634783425899221d818e0cd8a0a44c947a16f911a26b86ca27f8ba24528d2e2e19e3e414905a3d78f723fc878244589aa0be8ada5ab9b9e4449c161c3886a5a88be10bed47a59b907220d9f1642e418f4258a0a44c947a16f911a1b289fe41f8922366818e59e8ba24528d2e3238b8678f90524159c5a0be94a644a9a9a7ca90ee303865e43496927a142fb3d48f9a248913251e911a26b8ada5ab9b9e444981e1ce8cee1c382fa232418f4468d9a41f909644c947a16f914234a86424c1912a268968a45086ca1b48a0a27b8f6e1f787e20638b6d3dbc99e44c881e21896ae4448f6e5a8c18e4344f6f1c3947a1b286d21fb8b2e359902e40f8f6e3fc96962f84d9b41f90960cd913251e89ae4458782209899a366914a59e914234a86425c7902e3e396972e390d9366c9ae34b8d9959ed09684896950d1e1220d154a724988a726986ca009804a22994a673e55d31a89e1952bdeca51254a731c82ad3e4cd2a26b87823e4548326896d151fc87e1b3892e57445d73069e9217590194c1c27613c434734c834541dc33a7a94d733589cbe77e4a172d996e116fd4a659e85be452909637d94a635c8a167f0a00d35ccdf6009804a0bc9c960ab4a17529802601282b237d8a0a2848a1627f89ee00d907e43d912a09d8d7244c845a67685a610599ad35cc04a284850637d8a0a28589fe27b99c611691312edc5ea13699b50bccc9e37d89be1b2892a229895a3729f6a1a782f114ac52a670851a14b96dd16fd0da529907216f84ce41d45bf36589fe2828bb644694a616f948242745bf2e4868216f89c2009804a0ba869a4c19b8a0ac830267d45bf1a090f6325a0a64158eea71190ee325a0a64149d5600d89fe1058b921a085be4509096190a14e35c947d529d6aa41c96a2746804a28494a616785065aa911a282804227f803652b80e610581e22ed81b65ad8b9245256b76579966169994d5a8d6aa52dd6a2427455368994b61549a1952dda2614f9a1952bc04200d82d2078837d529d4a643d54ab37d9661529ca1201289fe00d82da5908ca67368412177900615a88d1527c6425c7530724a8ca64c148af319892e22b54971369b2514ad9c25b1851614a9a39524cb8a1a099f54aacdfa3b885bd495c9722598905494c95e5ad524f7d08d892e5caf22e5457f026857e57340fb086873603e52471188f29490cb661344e1331698711c4c70e1c48e11489c90e2ada011483d186489838e4aa4fd337797a53dacdde4ee8c1a78c4a070a99d79280c5ee6de45bf1978dfa31696e2133a1462818fd27749dbd113cdde78342ff0bf99ca0c2984d0bfc3020bf987d0b1d476433844e4ef859e0fb82c671a85be6a4867252849f30fb9a9116fc5f249242c74ef83ee1138cb219b86a20b185be17c85f6179925649092523258d2e72b9052415905a7558eea76489f217082c22808f6a4938b8a13281aa0dc920e25789828539db65364f6b18d862e0cd920d280ccb21a8925672b9052755866e37e94da853920d27cccb24ef844e1a882c616f85f24959cae4169d920fb859e1ad86a2495866e32c86ae4938b8a13186266af828a6ff42c732c924652b82c681b8eea4158fee52945bf1a894de4ef83ee325866e32c9cae4158eea16f844e0b19249113c9f235182d23da844e2808f822b993c251d93be32c859e)) (q (ReplayFast.packedGroup 6 0x2a88bae36e80fa09440f716780f5094c97625c896e23a89522338ada824a071093ccd25da40fb13393bd03ac0fa03a8b7e002972625c88e61ad975a37583625af89d25da84360d793424f686864f340fb03a8b7e002972625b88e223a88ce03e89d25a196be206963e0c984320c2923103ec8ce5e188e603e40eb2df800a5c9897225b88e223988ce03a824e20689d25da843609497863718d1a0a342530029726238896e2df824e20689d25da843603a897625c88e645986b67378dd64d3424f03a839258f843209380ea0948b7e25c88e60bd439303a82522df800a5c9897223997e22a6976a10d824e0bdc6b637542532df800a5c9897223988ce5e18dc609497e22a6976a34684360a3ccda51742532df89722398dc658f8432093d4324f68b8e51540f70c2860d03acb7e002972625b88e223988ce03a975a1ad978603d881a27480fb5da8d1a10d8cda51040f7002972625d88ea03d8372737916503dc0ea5d680e62e493a103acb7e25d88ea19b837603a868203d936e2e1937503dc00a5c9896e238881a274976a10d933903ad36a2e29391014c0f621e888603a808e0ac848261e8052161978215a897625c88e623a86ba1ab83725e1a0c25d68dca1768cce4de40f703a800a5c996ea5d38302597963e10c897623a86ae0dda07225b88e2088a0165af923248640eb014800e23a88ce59f806a03a963e10c80f65daa12a3a68e3209396ea0c8830659f967a5af96ea0d2820e03e8252453424f5da963e23988ea23385865e08d16334824e5af8326083830a03e915a094c2325d940f703a963e10c967e01a8052003800a5c989d25af80ae04a80f6093c30a59e40f70e48e2638a8e8e0f094f62739782380856e161974609296e903ac00a5c980be03a800a5c9805202f83a625d896e21f888603d8586020804e09389d2056424f5e088e6233976a3458cd251040f759f96ea5d3834a81740731cc941d014c0525ba8302014974e002972601c963e02f800e48a80eb10d93465da407301496ea00388ea23380d610c83060c89229014c87a0ad88ea23388860ae80820c9400f220850a15085125ba900a5d1400b0fa800a14291120e7400b106887a0148e9a38c800a2918a3a2908a2e5d897725e0976a1c18d0a59f963e01a80b208380f203a872a0c194725ba400b2208886002859e16985065d1400b002967e0148e963bf841a21e8886232860e5ba82f67c1400b01480725d8807a3a68e962768efe3978e8a3648406002841a03d800e0939746094859e21e88ca18396ea0bd808228f4253106800a0148e8a1018d923a680725d8807a03d8e9639789da003824e80c9745093c35216983ea23988ea13585de4ac400f3d1975200397820ec974609396ea0c0834a0a0424f020858683a400f5d4866e58c88720a396ea0fe9746169a12e2fe9712093800e09484022a184e22a0888e3d68f1218c8d2a4b186b25e144e31b9879e1eb8c3630c8d2a3318cd625243fb220888615a90050a3c3020d288920a343b3220888615b900503dc05201c976201e8e9a38c841a13f963d01cce9e3e58e9a38c841a0ec887a221807259f806a13880f6139963e02c820e3b180ea0fe96e9139c88221e8d0a5da8a7a1879766139872a2b28ace2f78bd63308cd25e197725e08d7631d44e725b887a25484e5187d75225c887a254874e1be9e9a1f297825dc84963638d5a53640f73a68e3201c967e1388e9e3e5800a106887a03d861e58f8d0a1d39d2e5da9e9a1c087ca29e978227889e65dc8cd22838ac65e18bba3889779187c06a10684ff02c9c39138c08a027963e5ba80b20838ec503dc07259f806a106976603d808a027963e5ba80b20848ec503dd76659f8e9e3e58e9a38c896e21e895203d976a29e84e21ca84e741186f9138caca2b38bde2f58bca33497865dc977a5e08d7a29684863f640f721e8d0a431963e1ca80b22e540733a78f963a68e32106887a02584e25d980725da8d0a431963e1ca805e02c830a03d44e3025887a40787ce5da8a661be8a7a5e0872a3348acd01cc87a1c197720258a7a2f58aca2b1872a3349e9a5e0405310683ba106887a01c400b10683ea21e88e623a85e20e7800a3a98e8e01480732918a3a5d897721c1a05659f40530028eae3bf8ea63a388e623a83ea178839e5d685aa106887a221a12601480725ba860e0fec2f60ac400b23988ea0fa85e20e7975a16a841a21e800a3648e8a0fe9e1e100976a271a12601e805e5d88d0a58f43fb106887a00080b2849a12a58f8a460fdd76a34297610e7c50a14484fe5d1400b5d693365de85aa23988ea0fa85e2106897625c896e254800a0fe968212c963e5af822a2b6821e75c967e5d98216472400b00297525d685aa23988ea0fa85e2106897625c896e25489d613897460e78ef600383f61a0867e1ae8dca2b69389138c8e623a83ea178a031002d75a16a88e623a83ea178841a220888614d85065d1861e13884e600380095a5c07e21f888604e9e95) (ReplayFast.packedGroup 6 0x4c893264c6930243b903a230881e20b880a4c443c30f0a00d093cd3e1a7824d03ecd3e03e84f9089d2ea0e48d3e4be863e10084fa1388225139c5ea03a44e34bc85ea13686ae6c3422710082264ba92fa37d8c9e0e489be598909642492f20f691a64c644030898df63278d3e1a7a00e7c282e22a8909674583c68599c4e00b84110fec4da73142274ba839234f82264c992fa30786060fea10213e94964bc43fb08986a234f8d322609d764b796fa4ae92fa13e92f21368739089c39234f8d324c992a64be86067e7863e4bc840231e8a4e296932237a83fa08944bf0e29169089c69e0899b826e18bba6e242278528225100d3264a986060e492fa4c99f9e4bc869e3079b8e0fec67e4b743f7260895a0dd82de2379fb90d8c36274d43c7237836222843b334f96625b594a64d9439f13685ee6c4439334c932a26083c657483c60e7839234f8d32348895a0fd8dae36d8df658983b20b685da40283225848c7e792827e675860251143f734f8d32348a00e13e83b256995c624e85bd0f1c3f60f18d320e093b10fdc3920e783c634c898234886a252a95c6589863a0cd86065be837654e95a60b086721368c9275743c734c929d0e7cd320e783c64a743db260895a24a9c663468a8e31043c70f196d62a38db2529893a36f839234f8d4234c828213e8e0e2b883da0fda086443a1d243043f734c910a87490bd0f6cd3243e90fe82143c73488d320e48dbe2609e1a36c83c20ecd5c64ec96260ec95a50f0c83285d9c9e09783b75a983150ecc63a5c6439f34c95c636c8dbe0e48d3e34c89820e78cae0e093b25be966e54e84fa56984da19c82326d0439f0e78db236f8d3258788360e591fd0e7cdb234c960234c8cae0e093b2074966d0e5c6be1338669007c01e046439334c95750d8ca4e346435759080f903dc0f66ab432324b983d0c2d87e6dd98b631e977e2939b6268b9b6a1cc843a1b842f73079b750a3c3d629a96650a0cd3e24e824f0b69c9e402831d089cdbe36c9bc1056c49e12b9ab503ec97226f82da24e9de23189f4686740f710e9a0103ac4da6c340970ad9eb101cca3a0f18b41004c96e21e895268d8f021d287e9003c88221f9ee9001c0065bd801211f977211d975211e967e003963e25c895201c97823638d5a025820e13391a1025c0065bd801211d975211f977201c9782356974a14f800e58f847a59f805623988ea233842610f97265da89d22a68a565af81f604a8ade344915e10480160f886b6176857212f83565ba40735d2800e58f80065bd801211e967e01584765d488ea23399425ba832214e83560c192124828576109843e5d197265da82822748e5e5af8e4607d8095004c00e58f80065bd88ea233807254296ea0f698025d4967e0d5974a0c88306004920901cc00e5e080ea00196f6026978258f88e223988ce72183de5d8974a295976a3458772334843e01c40eb5d2800e5ba88ea2338322003963e0c180065bd887a72197622249236004c42610f97264d49769003c00e02e80065bd808608a81165d380065bd808600380ba08a811a0e8969659f974a25c89526509782004847611f9752363977214f8d5a0d4a0ea28c865645b85723c882165d190025d98bfa1d7824e30b401300196f600399425e083a25a5967e5d2896e23989522338f2a3ea9c8615f8a625da8d165d887ee5d4977233487b20d4930d003d74a00196f625c88e625488ce00399425e080123ca8faa15f89e2298976a345975236397723348d5a516842a5f89725004c0065bd800e65097825d280860e8897625c896e21f887a221895211e847611f815a5d48d8e5dc804e14f8d5a02f80ea5c9977259f974a00196f625b88e623a89525d887ee1ec956615c85de5d185a6564400f5af974a00196f602183a225d896e21f887a22188e623a96ea003847a11d847e59f815a5d4977204a80660d5804e02a80be5c9839603d97ae15d85de5d185a609292b2422801210a8e425da817634287b25d840f75dc975225c887a25497823638d5a4b0931e10a88920fd400f5ba974a00196f6021887a23988ce3ca8faa7218a6a5da97625e08d162248cd250e842a5c9974e00340eb68d8f021d387e9025c12a66540070019749014ca521da400f21f88860e980be013897625b965e045822a056400b1cc8839001c00e00297260e9888221f80ea5de8aa25a9963e01784320018b062868a1e2928a5a0f0976a5e08e963348efe0c28619001c00a5c980ea5de96a658f8432017800e0ed8e963bf800603d915d001c052002972603a977a5a9963e01784325d4800e0ed8e9a3928e320018e962768efe5dc80fa22088865da82265d880965e08cd235696461849745001d75259f8006477409721e88ce29980961f39cc27a64227002972603a977a5a9963e017800e10c83b63a68f465dc873282a8c3a59f976608996be02b820238640fb002972603a977a03e88e223a88ce0a2a1722eb42532c18ba903ec00a5c980ea5de96a658f8432))) (q (q (ReplayFast.packedGroup 5 0x25689be60f82f20f643c72408c7e0f18c8115bd26249e835648d434701280261b283450d5c5e6136835513fc4fe4e045630e0855f0e19155156c3820e1915113fc38249b43b30e3917d0d5c6720fb9d590c8c6724dc42c35d59019093d73e43c40fb25682260e482821908d3e34c8d2215f80fa0c88df65b396d624e8c0e09384fa15682c2183835643c90f60ec94020a3915e1ab9a150b0c93a0938d3e13e855a37d94a634c96ce3208c0e5b5895a25e8d2213f826e73a96660c582c223f86ca02287523f2a0f215790f256293667a894fa41d95962168809157c26e190833626784da19d834a18b8f0640b8d6a2f685ca40799021ab9905156c93a37d898257493864d2a1d24dc44ff5b38c0e37d94a624e96d6327833634f897a348897226f835643c90f60eca086745936619b958a53e9dce2a582c241d959620681aa0d98e7a755a14e0e19f3a13385590d5c6420cd899e13686760e1862e3c38f123c18ede39b8e8640b8562157835a8388d6a01a85e604a8b3a85a9f6205b43230e482260a0857e03e895a26095d2190833634f8d32348835609384fa15b832213f8dea37395a24eb867618b8f0e3ba944217985b20fb953513fc26e13f93ae0e191fa13394d513fc99e30784fe40e8ede3e69e36186938617b9cb9186df9e500456f31f856e30a827e1868dea13c461b1908dce4eb9b3a0e1866a184c4ce47e435726095d22678d22242892e0d5856e30a827e3cf889a37a8f7e37395a24eb8f0619da14d15bd60e69793a50d5c92e24288de23686420cd899e1a785da0f084d63768f3e58393a63078f1619f952903ec9825748d2203e856e1a7824e0f0890a24b8dda3cf960903ed12e44c8df624e835603e959e50fa1d254c460f09b8316846a0f268f851668a45bf0e191c515fc22626095d24e0838647184ce523456f586959e7e793a90a3d9420a3435726f835503dc0f6618453f0069e2d13fcdea76142830a095bd138c38e47342830a095590e5c5e6759428344091060a083960e482261918df60e092825b5893a09383b24579506560940e17983ee1ab9a8d0e5c2260a08d324e38df61a89d1a4a0838e0e591cd0a0d55a0e482262678d2219195c23078dea358903a3e69e3650342274be898208995d234f828213e92ea0e484e224e8df64bc92de87492b9138d32650a92a5089c22648544031ab94a90a0c226485869e32d92ea0e48d3e25e83c20b6824e0a08dda36c85da235893624b900a0c580d6) (ReplayFast.packedGroup 4 0x3e82260e4828237d8be281c906218080a50abd57e5dd9271029cc6a81c90622ae8c1e37a82c1023c05203e9172089405303e82260e482821908d3e3508d3226086a20f68db237d86ba0b796fa0de9006843805275d83f60ad9c6a02380a66cb9b3669f9b0e6b899ba12a85aa152955617e952d029c2ae18a99de6d780a66a842af66c9a6e6b980a714c85a60c09269023db3a6ae9bbe16b9b01014c282089839219086a20f686ba34f82de35089820dea10e0dd88de5be8df603e8d322568052222834660f83f674582ae303977e2968082023830a125949a51a93bd014c9820f696fa1a883760b984160a082260e486421ae8d3e0b7900637d8db203e8d320ad8c7e0148be20f19f7617e82f5014c9820de837623f88de08a823207482fe06381c2745805214f8a6229780a5014c0522b9453f353929514ac2c652643db1a886be0bcc6a203e8282089839234f8d32260895a26f866a12184ce11d9f6e0dd82de5be837a45989020b9900637482f20ad853e0ab9fba07880263038b9e2019d160f68a4e2f88c6a0f1a03637a9b9a0b08bd66eb43c751095363739a8256842f31a889820dd89023748d3e0b790067db80fa34c82f20f1852a2f842f334f8d32)) (q (ReplayFast.packedGroup 3 0x48383026ca830b17985fe497430318a9a11029e14a69985126d3408f014808e36d869e36f80a50a3c55a4e040a703e82260c084fe34c8d3e256828e13e80fa08983920a086420cd8d2202995ce5bf809a7f282fe7dd856d029c64213380a50c0cd3e13e80fa08983920a086423508302133845232c9b066de9a566ff9b3e144830a6e884ae45999810c2d25a4f185f253a430334f84fa03e82260e482821908be2029c0a60bdc55e48840a71399f81023c05202384ce02986bd0abc2ae37a923e55442e719f867245e838e48742e334f8cb60b8a00e2a8841200b82ee4cc40a7) (ReplayFast.packedGroup 2 0x34f8d32014808e19a86ba12186ae120846613384760b884fa0c0828e34f84fa03e82260e482820c282e60d1a0721799ae90d1cd3e13e9b121369ae90c2d20e0c28346136925e0e391b10d1dade6c798fe3528afa0d2812e6c9844666d8ec20ad9c8e222889e3cc9b150c0cbe202982e6))))) (ReplayFast.packedGroup 0 0x14c0fa0898282))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,55399466),(2,3699591022661129),(3,8636626584839842),(4,8319551822711436),(7,13763663172230),(15,21918982287),(20,34291411106),(22,4758338403678032390),(28,2021455024098396676),(29,2238015589686994965),(37,619972898578949994714262045),(41,2364612639252061125685),(45,3912966606691853),(48,14321487254151),(57,97838),(58,3392973869116583477),(61,2143214871364120891942),(62,34291411097),(63,3283766948358286364),(65,52769415),(71,26883465353),(72,24474904213),(79,61429389),(81,3897946999632505999),(85,53303467),(86,4294052922707957263),(95,58550957),(98,1894291770786889143430),(99,105667),(101,23123008137),(103,27425579149),(105,4620604876304791740),(108,17075068495),(112,6838846670840452),(113,3735817411837107844),(114,1118157804029904973844),(115,14321487258247),(119,26213949583),(121,27690344591),(122,211743),(135,21243959945),(137,34291410972),(147,33463022134),(148,32140283086),(150,9024343484254936),(152,16655796233879),(154,12599998100115),(160,34291411002),(161,14315832778760),(162,62745767),(168,15146913442949),(171,2290681229318393459252),(173,28501422229),(175,4400728854022599188),(176,1182847685825552740381),(177,23127204407),(183,49888915),(184,9024756459859636),(188,4620675307313120415),(189,10878116182552),(190,34291955907),(191,12939161532441),(195,2272956331817456446089),(197,40183944),(198,7613657560721541),(200,10866148535838),(202,5660817893912503325),(213,1126334332071501910554),(216,9024343482151095),(217,10066995192540174),(220,21381065870),(223,25543126158),(229,3392981027887278633),(231,3429006858427067957),(236,10877012556313),(237,32121893524),(238,20079522631717),(239,39209685029),(240,9024748270741657),(244,203559),(245,51734693),(247,30646815364),(248,30648912516),(249,1182883714622579308063),(254,2364612248773882309167),(255,10351220965264902),(256,34290916541),(257,199463),(258,47795846),(259,60386471),(260,60378758),(261,30917873286),(273,20492643227146),(274,208749),(275,2292234984105475128),(277,31452124810),(278,4367733418487251569),(279,61429386),(284,14175577117833),(291,62212749),(292,17349171313293),(303,19335493657),(312,19342572057),(314,20217631100425),(315,16011277),(316,2310249382205471252),(317,24474904210),(318,32528492723),(320,31588443803),(321,32528492178),(327,1644756391684516109865),(328,6274108106240053),(329,9024756743525052),(330,24472796817),(339,16792828323893),(340,16792832002101),(341,21380013195),(344,20438859293),(345,66976445),(352,23118248477),(360,44912293),(364,10911423485731878),(365,4186036773160776233),(366,27831123601),(367,12388846812701),(369,7859196147039273),(370,7330603511881781),(372,25549431974),(373,1182847685960441557021),(388,33331408912),(392,20493045880330),(402,32930355365),(403,3948149370017293),(404,47797927),(409,1211263826855631904922274),(418,5588619080542999071),(439,11406618723912196),(443,34017225417),(444,15146926027397),(445,8600133716748421),(447,31326309001),(448,15696547383940),(449,31865277069),(452,276136581428261460399113226),(455,4439684908055106198),(457,16383072345223),(463,5912987796862439944),(465,2273154701721233339030),(473,9024342274187465),(475,4493762392988131464),(477,8776879538801800),(478,60378767),(480,33461973640),(481,13694015496033802),(484,14252498297483),(493,1347057294844625117542412),(494,1182847720801220989469),(504,65136361),(505,16245767637132),(508,29175148198),(510,605636479971939107771462),(511,4620675177528247455),(512,11759150042456590),(514,16383207118022),(515,14321487285390),(516,8388132922269838),(517,16383207115918),(518,16383071587470),(520,14183645126737),(524,17549015993497),(527,10351220562611727),(535,1996074709655453241476),(549,27019522696),(550,11970670340647444),(552,34425137303),(553,17415074580120),(554,34013014681),(555,17139789556377),(556,8883532692253214),(564,58554549),(571,31332601481),(572,10875024765470),(573,45161097),(581,11969020128410137),(591,21244223109),(593,31998188233),(602,30917873289),(610,23376050819604),(619,6697630563909266),(626,31320526473),(628,61165199),(631,7011619336587609122),(634,20080727443977),(635,14039212139032),(636,3428580590706515497),(640,4618309492729212469),(641,28635902614),(645,17419501660845),(649,34426678943),(655,14592593963652),(669,3377775690813640562191),(674,7660278695564446758),(676,620167079386043755004524706),(679,8953906156134070),(697,65131208),(698,62215823),(706,4620675383697983692),(708,62215821),(712,17626476140715),(713,203557),(719,8212340430670980),(721,16455287546505),(725,2236333553466789681826),(733,33885100204),(734,4295746193206367394),(744,34157429288),(747,66707150),(748,62740106),(749,3211774283601949204),(760,24199110708),(762,12964166747085904),(765,6633810581368381481),(769,66976446),(770,17212950832818),(776,4263158111562269),(791,4439367835569164935),(792,4620675315371705506),(794,39919728),(795,2142816967784736251433),(799,17350658468020),(801,6020790444393520654),(810,4258021590190815288),(811,33860679705),(812,88193),(815,27968486544),(818,62212752),(824,13238136269230136),(825,1211263826925865763698850),(826,13237654550507049),(827,17488080339508),(828,605636477998175472085530),(832,16317580155052),(834,31328406153),(835,34425137384),(839,32936921749),(855,2292234987460901401),(860,310076433066994231655051324),(864,17626207213756),(870,20080727443972),(871,13449243308651070),(872,13449243308645438),(873,13449243307596862),(874,13449173917031486),(881,17626477227246),(882,17626477227198),(885,17557085609150),(897,33348768484),(898,7081983121665035268),(900,6638217433104573008),(901,32139233480),(903,62215847),(907,203529),(908,207625),(911,137993),(914,207629),(916,3910831196610054),(918,8670640303853191),(920,24199098937),(921,213789),(922,11497396838026),(924,8318657934729868),(925,22280833894933),(929,219935),(932,20218434833935),(936,40026002959),(938,187205),(940,1034912703362023575055),(941,217897),(942,199467),(943,4584082117095671948),(948,17556532186262),(949,6730611074864262),(950,34154075303),(952,17626191194783),(953,4472477100292633),(954,215863),(955,21379690544654),(956,196407),(958,203577),(960,28506688165),(961,211771),(962,4475982331013661),(965,605617924223379442525210),(966,34155126502),(967,16455422279351),(969,34156380718),(970,30646815369),(971,208751),(973,30646815373),(974,201541),(975,2310249451334429213),(976,3736558609911311),(977,207685),(978,208709),(979,17488603832878),(980,215881),(981,5232362016805),(983,7516303143849202714),(984,2273154701721233337481),(985,24333586565),(986,2292234983696791069),(987,17625666899609),(988,217935),(990,208721),(992,27017948305),(993,5588935808879710742),(994,8670227180917398),(995,2364612248774285487655),(996,310076349532959159538972186),(998,215929),(999,1182883713795790499887),(1000,121515),(1001,87693),(1002,31317904009),(1003,6838365634499204),(1004,6633810993684193327),(1005,2292093699007478831),(1008,203625),(1012,2292234984099442741),(1016,32944540872),(1017,17143959761079),(1018,13449174318341663),(1019,13449243306257967),(1020,217969),(1021,3507191623460580272700),(1023,17626478013678),(1027,26488166565),(1028,2153197033565141429910),(1030,13378874294433309),(1033,17626477198519),(1034,13449243308358715),(1036,605618015212231006646325),(1037,16383207119558),(1041,2032968233056112547972),(1042,1182883750150548782136),(1043,605617924223379307260442),(1057,6777926182828798005),(1059,26881104521),(1080,2153016184723300751497),(1081,23125311005),(1083,13378874286306869),(1093,6777925770106137129),(1094,4620673729184755362),(1111,61172903),(1113,47795855),(1124,7046786292437520),(1125,13763931607686),(1133,61164173),(1136,19339426329),(1140,187179),(1141,9434640178747908),(1144,20285677914633),(1155,20438866984),(1161,3470298135244044544585),(1168,34019318416),(1169,30646553225),(1171,1211263592351795425933474),(1172,17626205091995),(1173,17281662946454),(1181,26875322985),(1194,17419495358097),(1199,26875318812),(1202,13449243309407287),(1217,66684558),(1232,17475970031144),(1233,61165190),(1236,31317905061),(1237,45169816),(1239,2310319753499799065),(1240,32123213455),(1247,10351839440555529),(1253,21239725623),(1262,26267918594622),(1264,33338513513),(1268,14173287538216),(1276,6697417146656808),(1277,31320001156),(1279,17557485631676),(1285,14045648573004),(1299,8734606169010216),(1305,12530063539743),(1307,22183746186),(1308,32935873173),(1310,23380213643801),(1311,17552106155673),(1312,17349448422060),(1313,898986838243854597774889),(1314,64317077),(1316,2198590496517863005716),(1319,6849983638351935005),(1321,17626476956313),(1323,34125181480),(1325,51199120),(1326,595841864647958121852769412),(1329,8386823752571957),(1330,22279223282185),(1337,9024618080852645),(1343,2292093695784418351),(1344,34273584281),(1351,14173287538222),(1352,17472094003246),(1353,4757809466641222660),(1361,17142482847961),(1377,17488603836986),(1387,14592721089141),(1396,34267280537),(1397,12514203021841),(1402,34154075369),(1421,496772189428932916024329),(1422,8140671262207122),(1424,17140997254809),(1428,31049471626),(1429,14389802781321),(1430,11496591528580),(1431,22454278793),(1434,9024618750634649),(1435,34426666638),(1436,29968110729),(1437,45176463),(1440,10351222039006729),(1441,61165193),(1442,4758656093816885766),(1444,66707173),(1446,62738054),(1447,17475970030632),(1449,62738057),(1459,34290919577),(1460,8883533780453017),(1461,34290913433),(1462,6904026972940187708),(1464,34022480053),(1465,4258307123239483448),(1467,4492422150982280337),(1468,10915890115400217),(1473,33348770537),(1474,13238136266059289),(1477,6777925769848181273),(1479,6849983638351935547),(1480,17139791915673),(1482,6627193233942674),(1484,7444350964144305695),(1485,1996074744839839223940),(1488,64828052),(1495,2199348578998900782639),(1499,14539958842324527),(1506,13766347526788),(1507,4438591989052152457),(1508,13449243308357151),(1509,47795849),(1510,15284770008231),(1512,33885100197),(1514,66616863),(1515,32930613892),(1516,11971292036370964),(1518,4406368963678239),(1519,4439155627148522128),(1528,60378761),(1533,28506649177),(1534,12814822948522060),(1535,17626474052791),(1537,2365190050809460587558),(1539,34426713271),(1540,10464725373572),(1542,29175148210),(1544,10877042236038),(1546,17350656381644),(1547,3842111726177807),(1548,6904026559683007032),(1553,4620286973400348729),(1556,5444822201351819793),(1557,12071441),(1559,8601642183781028),(1562,17131724417160),(1565,1921853942472090087977),(1566,23123008132),(1568,2365749485699796924588),(1569,2236369828901089247857),(1578,33350341350),(1579,17625670865049),(1580,33348244198),(1582,61689481),(1584,8142874722520726),(1585,28642218644),(1591,4185966404964468765),(1603,3392558803611570697),(1615,33347183241),(1616,64309909),(1622,14592727389828),(1639,27417975433),(1647,17419512426677),(1651,1163753641890675138040452),(1652,20079519484429),(1663,23123213853),(1669,4618312109858519081),(1670,6626916061968437),(1671,16455819415183),(1672,16655795961490),(1676,2021455024095250957),(1677,28507736741),(1684,16797136153241),(1686,10877042234505),(1688,17479207779871),(1722,12527383637021),(1734,14321487269511),(1736,23126941725),(1746,1182775521026580179476),(1749,4619861047132606519),(1765,33467740819),(1768,2365477294646656792623),(1770,17349179200204),(1777,1921998830070982023740),(1801,17626326723742),(1803,2143215012239865051183),(1804,20079519484420),(1805,25543126155),(1807,1178142607094646495851158),(1808,4566173758381447842),(1810,33468265096),(1812,27836912270),(1813,17341764377142),(1814,213845),(1815,27017948296),(1816,29039080084),(1818,13081172067487),(1819,32138435755),(1820,44898953),(1821,17209454042763),(1822,32930621074),(1823,8142873914863257),(1824,17625670855349),(1825,51730597),(1826,31854777994),(1827,203589),(1828,166669),(1829,17626476948149),(1830,6849983777411741756),(1831,17549015999641),(1832,4566420599288202402),(1833,17626477220583),(1834,33461973652),(1835,26268053304887),(1836,196477),(1837,65131203),(1839,213885),(1842,13449243308617247),(1843,211839),(1844,4477021452532756),(1846,33468265108),(1847,48053914),(1848,4512334934207001),(1850,33460399252),(1851,34290890911),(1852,60395175),(1853,32140284616),(1854,16797136956100),(1855,17626208522421),(1856,17349179200172),(1857,7754814357316236),(1858,32805067465),(1859,64828040),(1860,17139791915668),(1862,34290876057),(1863,8777913827689634),(1864,9024618089248923),(1865,1792600491682435763332),(1866,34022468244),(1867,14595962014345),(1868,31320004773),(1869,17625670332599),(1870,31332602023),(1871,6777925770116633144),(1873,66976439),(1874,605636479688952568639001),(1875,196473),(1876,13449243309403679),(1877,213819),(1880,3897948443682615958),(1881,6626916070092853),(1883,2364575797764532493865),(1884,16452047937679),(1887,28636426900),(1888,32930613901),(1889,6849983639429609013),(1892,217903),(1893,196399),(1894,13483181986302990),(1895,27025814161),(1896,3897948306243662481),(1897,2365785688215351028386),(1898,23380884744733),(1899,10913279717174822),(1900,1211263736361292946569378),(1902,219989),(1903,4403548216751642786),(1904,11979542804607061),(1906,17557489051864),(1907,2365677497923269665942),(1909,11969020535539732),(1910,6777925769435049497),(1912,17625667169945),(1913,9024618767167669),(1914,9024618759286453),(1915,17418838702235),(1916,8918925657080994),(1917,28636441241),(1919,4477021444127257),(1920,6777925769841634857),(1921,31333126309),(1924,8318658069502604),(1925,2162420403674222519970),(1926,25543128217),(1927,10351428197436934),(1928,14321487286926),(1929,32123213450),(1930,8883537140631764),(1933,6777925769848187433),(1934,16245767606917),(1936,13449243306260015),(1937,612804715951486085588665498),(1938,17345809543797),(1939,34288004767),(1940,8847524772546700),(1941,34273584287),(1942,8954237106563124),(1943,16039071025805),(1944,4169151857939541654),(1945,16805829148),(1947,24201998485),(1948,13238136257932841),(1950,40118793),(1951,17626477228782),(1952,34291970798),(1954,7392742940),(1955,39919662),(1958,16864778488452),(1959,27017947281),(1960,7613588840718468),(1962,1182883853432964804127),(1963,6904026559683809368),(1965,27824827531),(1966,501413100772409268164168836),(1967,16313948932740),(1968,4602202692574348450),(1969,8599858830199444),(1972,4620673869442281122),(1973,10066998415078414),(1975,34290919640),(1976,5336527038643188241),(1981,4602447398061304482),(1984,13449243307570735),(1986,49901219),(1987,17626204326588),(1988,6886012573490379823),(1989,6633810581368905769),(1990,1182883855499109613085),(1991,34107842088),(1992,25924455921207),(1993,34139075191),(1995,6777925769438981673),(1996,21246320752),(1997,17625670343397),(1999,17479208596022),(2001,8213862748890262),(2002,4439755275993715350),(2003,11970669802986004),(2004,17347441210),(2005,15696548432533),(2006,17475993411710),(2008,150285),(2009,4204440468734941320),(2010,17626477227167),(2012,4475784073818229398),(2014,17474108322320),(2015,17475182064152),(2017,16452059996303),(2018,4512334934207005),(2019,271296174662301883736263684),(2020,4620604874016782509),(2021,9024618890623149),(2022,17061789055513),(2023,4406369501080095),(2024,17488603836956),(2026,14175577119366),(2027,6849983638758520891),(2028,1211263592246104870713506),(2030,4403268670215762066),(2031,32138447566),(2033,4439684908055109270),(2035,20079519484425),(2036,3735817413582200452),(2037,8953906156130998),(2038,14592727393421),(2039,31856875685),(2040,8425176198619791),(2041,2254473557982238286980),(2042,62740651),(2043,21221620241),(2044,21244179485),(2045,12390725859857),(2046,24467546166),(2047,9024618629549244),(2048,24200636433),(2049,4618310317374732300),(2050,39919656),(2051,34426707127),(2053,14252095644301),(2055,6413459796016656),(2056,4313690220284972174),(2057,17626203261628),(2063,4566455713055209645),(2064,48053902),(2065,34022468292),(2066,4294724056216865929),(2067,4259152724485021836),(2068,923708835992394799626),(2070,62738063),(2072,62740111),(2074,4620463719910828722),(2076,21246320680),(2077,6849983777409644604),(2078,8530729332992165),(2079,122591),(2080,34022468279),(2081,4602520039787431074),(2082,16930540708999),(2083,7085414972735129),(2084,15834514535062),(2085,1211226878406259956591241),(2086,34425106073),(2088,34154062479),(2089,13449173369910831),(2091,3897948924718953110),(2092,9024754713187978),(2093,17557083487415),(2094,10915477798539807),(2095,30648912521),(2096,17625670871193),(2097,5444222898795205134),(2099,34409115295),(2100,9024687472196761),(2101,3212407602299559465),(2102,6489025786398395913),(2103,9293627406424585),(2104,19661703626254),(2105,32931145907),(2106,28367202948),(2107,12376901443111),(2108,31320001161),(2109,2300121126672312119958),(2110,4456393353426447503),(2111,9024748802096793),(2113,34125183609),(2114,17341769642550),(2115,61429391),(2116,17140329846928),(2117,2364720687567690043964),(2119,14175577119369),(2120,66976415),(2124,12814753958240844),(2125,20438914697),(2126,8954167179932176),(2127,26881365641),(2128,4476242227374957206),(2129,17625668504245),(2130,25400736824),(2131,11056491107476509),(2132,6904026833880381499),(2133,1192337413392882056915111),(2134,8775501788295826),(2135,34022478005),(2136,16930540709017),(2137,17136699139222),(2138,20080727443981),(2140,9024751764336278),(2142,4205392174315573398),(2143,4566420737120361122),(2144,9024338508722836),(2145,4492423457056567953),(2146,14038137638532),(2147,34290903733),(2148,17626476964041),(2150,14818745019035174),(2151,9024341327048345),(2154,17625670307471),(2155,16038116791945),(2157,23123212825),(2158,14587878456861),(2159,17626477980839),(2160,17626461465767),(2161,9024756198239399),(2163,317530380089848293164368286246),(2166,1736990112672211292710)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26126,get4 s26126 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26126 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1988b664ff49c706e8c85252c81a063494313391f1062cdfa31688a225041830608189250cdfa3299dea31696e234385e224ca14674e490312284d123fc2ea1a68ca6178a166737833e0df8dfa3b89c7a86a48eb3079f19070c69a07047fb1fe894275248e36299a5610e9bf1151dca2360452f6b9849e65844931249b2a68a85466d644931249a3e14b9bb1068c01600a81a1237c0b229e9f8d232c52a4d548c3528863a4b348930e093a50c4c9a634d8c4a361404722497aa4dc86824ed402300880460ae430f0c4a0ea0c3489f00b80160ae48935ea938d223c18e070488b09b835921fdd1e3444873054837120ecb0657a483320c94ee19e94e920cc6821a39549208c01a65647eb228a1651ebc93a74d479f2789e291cec03a4ef46fb37d865619686bd13bca9a5f884ed1b8c69e20c45d32a3954513bc2da7129c5e2b9439f1748aa20e742e332d82ea0b885e10d0c97282d42e3793a05a0df40c302e81e60788342786a13500ec4ce802857e00e84ce0b884ee1e780c113bd0b642e919a0b4943e2118836506942e22589360419eb60439d260c742e30b490b642e86a284895d20df898205188da375a05a17886e1030c2e200e857e0b484ce42d90ba196944a50f80c22258936041a08e04397960c78292013834270d81867ad84fe0dc86b60f18bae4f4993213b9ba1030c2e213390b642e857e00e865a512941a50f873a1ad80c21be88691ced3d616a9f1e53f94411bed43e506944a0b8803a15f82d205f865a13386be19b80e653f8b8a5109caa1e0893a46580ba0dc872625d80a65a48c5e3228ca23698ae24148d0e72f8c0e50392ba4069445030c6be19b80e653f8b8a5109c2272a87822eb91961e280c10b8c03a15f817e19684ce1ce886e46687ae0b8879e1be42e30b490b642e86a28489cee574837e50394422b9898205188da375a05a17882e20cb9c065148ab650847af50f884650646fb1ce919a1be886e42d90ba1eb88221fa9caa1e0829e465819a02e992e07e9985208c6b616a8dfd1ebc2d2281873a512886e1eb86b637e93d650394422b99f1e40a97f67019b7e6ed90524af94163349c5a0d39f4e50d47af60587ae1fad4422b99c1a49d943d1ebdcfe24e96e2292a1791e7c57e00e865a37694ae2e8a0ce51096e23168466326847e61746fb21b82d200a834270d9eb684f95d213f83721ad9faa2eb88221e094422b986fa52b919e4649c191cec2d242d90ba2258936041810e0c7829201383427ad95d213f83727ea8bae46686fb219944a50f94264ae8b8a210816264a46e737885f918ac6821909bb900ec4ce00e82f1187d4ae51040a7260895e7e4403b133a00a4f980a61a8869a00e944a50392ba7e2940100ec4ce42e82d24f980a603986a21a686ae1ad94ae510853e73a879e1e08c9a3288082186855233e8ba23158c520ae803a0119c4277c80fa3af943e5318bbe2e28bc6504940a1369b51186d94283c8d0d152c9fa3c6447734996da36743fb26aa03d0e7c40e1048cb682240a713380a60bcc61e4d240a702993e60b7876a13d93d61ae940e50086720e784da5109b2e37e863a18f92c10b8d3d61b98672575922d029c4ce1af847619882f20fe876a15282e21ce80a616bc5ae515945e37a946116bc5ae5148de651642e30b89025029e14a69980a61518542704948a67e454b46292ae0e1933d0fec6be4f583fa4fa90a64f793ee18693e215286720b79c6a8529ad213d8f8d0fec62a1af83fa46390b242b94064ac854a0b784f602986fa0e3a0fe48e43fb15f82de13d83fa50342f313382f2826876a81c42f313386be19882f211d87ae32684fa15f865680287ea42a90a616a47eb1af8ba202947af133857e802879f270893a1e098ae72a82d2020a0ea1d199cd1dcc3363c542f319582f21be8ca61da93420b88dc91dac2de0ba837e1cfc9ae58e87790bcc6be4f382f24f2a09a48342f3428867a19d93da4ce82f23278dc91ced3425a746fb1be868219c94091bed3fa1a394111b9d3d67c78c061b8c32e51146573278052372462b51094ae301944637a943d187d2ba0e19199186cde637a93f1183cb6626aa04d17edcae190a15116bcdde51345ab0b4a0f6786432f4ae857e26782d21a8837e574832e74690b642e9402503944250f8d2a1908c9237a85aa4f98a0605194362428936306927635c45ab2678c1e41386724f5457f156934915bcc0e19b904d157dd56853455b4ae93be0e184ce466454b4f9940251197ba4d2453f13ea0e6300a0c114ccd3237b8d8913fc0e678644e779e873d124c5121469a69121c2b628f8591119c93a779445315d97ad0fdcbba5fe43db28d806e1b743c705281e10e4ca2e10e9c310decafe12884450ddc9e2340434730f8c090c2c9aa1fa43030889fa90b9c92a241428f2689e11031c0c63b542832958add089c9321da40fb36289aa066408f6f89c1e124992d014c052023869e7c2408f01490ea03e805279b82260a0907a0eb82722ed90f1) (ReplayFast.packedGroup 6 0x58b95ca55e95aa451914a54f84da19c87723038c1e58a9caa1e085aa04886b6343a0f21244b334a8927e2cc928131ec4ce45f4c771ad9b5d312cc1e11d4097025808d11dc99e11d4c4317b8b8130ecc0e3069a520234c373239f127539f2d1a9d49a52386a65284c33742955d30bcb566a84c0b2b080e211046f72689a5116cc3ee16c42ab0aa89a21bd4b83264827e6d246a734b8b810fdca220fd42e31a982e10d8cca60d84bcb08c9f8529dcbca29d444f244844d300c42e836439301783910f6c7b20f643473268345245c9922454bfb37d94a51c4c23275c46c71b187111d1c9361d14bf727ea1552fad80a6014bb73158ce52e5cdf67694b8319e8cf12d6cdea4894b570e99c6929dc4ae29d4b37679834a6464a076318586742494b0b48a051ffcb921ff46d326e8cba7f146cf1b386d22524adf6dc9ae612b99611dcc99e1dc48af24e8c660a9972222b83165d08add2c2cc662288b092ccdf8a49b4a5329495c52c2cc660a988ae5c8986a1bf8d0d2b7c6fe3454adb544958e0fb94252b3c92a3159dc92accca67204a670e193ad163ca6616443cb0a783ca1634a830b489c27ad88022a0804d2a4d5aa51283ee54f4a8b47191ca7e291cd0c9cca685842d70278a3d040c2d604083252a1c9aa7414a832378c5d155c5560134a67770858d297c9066309cf1294df8a55d4a433448fe23464a1f2929d3901cc07a01c4a172d88b55271e1be6af488f20b89c5074c1d22234a0f115801a0f749d72a39fbe381499b03e849521ccbb28188871260c3ee63949437b081e5237c9760dc48bf6ab8bd26ac489383b954d217c73623748037ad81da01347ff06d88011edc3ee76b9f2d023c08e4c6455f24d811221743c32ae8fb50cbc93a37e96e266f84ce73f837685189d674342bf59085a909cc55e414408f58295ba0af83c209c95ee0cb91f2210808e84887b6376961634b8de6583912244a88fe16a959a19b80e63258b8a36a8f0a416956a3fc96e22fa9cfd1edc84222487b623f959a7e29cae55a905a3fc8e111edc892210960e1ed959a72b905a3fc952a2e29f1650d47b72999529023c27257b832e47c82be0f087fe22f82720af95ee47c8842058808e72a826e584833626686422ce87b60d6408f36595ee47c88420588dfe584912244a86422ce85fa023959a823886d1ffc7fe21096165849d1a2ce949e583903e3fc8bf650d48bf3789611224e12258547ff1ff960e37a96111ffdd1a585410b0428f650fcdcb25e443c30cb83f10edc2da32d869e3b49c9e5ff83c20ed86bd1e1c016862456f327825b0968b0914cc812219418b1a68189140c05260342bf4a4931a29094cd09cc2720af931a140856e584960a37689da56695ba448912a24e85ea55a853e14c96163c28b8a54a471703985a914cc9aa376912234c8c9e7a096d65298346621856614c45eb19789aa31696e22d68a9115bc2720af931a140960a378961674693a62948cb1140c2725838502584856e5858de6582456f2738cb1140d60e09c8dea58242bf0af92924c6960a140961222495ba23fa12256696163b9956a4aa92425b845034c6912a44882723768de2585889232787fd0afd31a09c9292583960a37a8de658482be585427309c95b9137c03a3039e350cbc4ce5334273582832e18d931a0cd8272137959a5338662196961255a899e7e29616140960e1be856e5b34503566931a55a9f8a58584da584899e0cd912a4488c927929f9e17b8f164e9903219b82d2574837e2428145137c2720cb82da533865a1378ca67369c4a856825e13fe16617786b25a19de1137d31a0cb94ce1989612267865a55a960e7929d8640e8f9a78d943509cc32e09c94cd0afe12222442734a4931a19682b655a82720af959a28785ea13683824e986a20b784f666d42bf4c6865a55a827219884de5858cb61a780523728df65838c7e79282bd137c662196956a09c961277f838258393a632982ea1a69cde0b7837e176850258e838e47c9fe252495290cbc32e53343f386e93a50cbd31a2838a5e0fc84de273931a584864226f960e566832e17d8aba0b0979e6da8c0e7928ae61f88936133985e47c9f720e182d24e944df566960e5859cae4158f9a3ba84de26a8b66250961656683864e9803a17d9f2e2ae8ce222e8c0e3e18d8e26084fd137d60e5848dfe1909b7a17d94350fcca5e566931a283893a0fc96162738df6584952a871864275b832d0fcccc20cd9126447879626c8d2e72b8c967e2867a414905a55a8e667559cbe2859612190899e853901a359863213584de3038b362cc859630c826e3fe94360d689de04b8b820fc8ab22a288be1c587863d74a5f4c68a0e297960e250952a29996161a782e20e193a5299d12a44886820e193a68238a365764a5f4c6912a4489cda71280823eb93a6294c3862504a430e3894128dc84653f4a1f4a496167389599283c4ce47c92920e39319276c2da24e9c4a3299cda37ea0950edc56a0ed49d70448ae1273c9aa)) (q (ReplayFast.packedGroup 6 0x6ff8b8a4cb86a22899bc219c92f120cd092425998208081fa629992601f8fae19441b306c8bae6ff882f20b8b8a547482f5818b8e54f41b357f96222eb81b26ff481357295aa19c953d194d2f24b792ba0fb9abe0a291661949bfe66084ae6c146ef45580e24a146db1279abd0fcc3f24a992160e286ee4b346135a99abd0fcc3f218492a61b692fa4cb86866f089da1aa46db4a986124c293224c992ce4cb92fa5e4905a3fc932e4b78b8a133916a00e88427c546130fc92ce75192f24b79d4600e83ee27143f34a9882e5f983f21b6932a4c292fa4c88612265833a5c79bfa3e4902e4c481ea5cc877e0ed92f283881aa133881200e97a21a243f320b832a4ca930a4be93224cb93260fc971d15bc93a15b482f4a986da485838a1bbc4ce45a46db2dd83b26fe425b327a11209646a7265a0751a2db7a6959a1610c96a662943b30ec94d9184d32a799930913fcb3a57e43b35348b3a52f42f70ec82f509cdcae19e82710ecc3820ec44df1ada099124cf6e86743e30e191fd0d8c3864ec432b83486bd0a8c2d27584097025838202582a20ca94de492836251d948e52894d2276866a536868634b8ca624e83321248fea30390523459d5674c862e1359a190d8c6a60cac2a202583e21b6832a27684de0e18361137c4fe18484ce0e1893a46e84923039d361ad84dd184c38613391cd13fc2da32986127369c4a52284fd184c2da24e8ca674d8d161ac84ee17844931a18d2e0cc84927c6902e23181ea3c19cce0d9863212b8da116fd9420c544df32982da178838671291ba47d96a61a58b8a6ee43e302583e2025832a133838613791c90a8c0960a894de523924a5358c8e52886a65e490563e6838646a9d9e52c91164ef44e713989890a8c09618484ce02582a202385be76a83867169202405803a1809085177c38647e451b0e191c90a8c0961a282a20f8c38630c42a3184882e0ca85de0d7804613389a60b682a20e18c8e19883320d791ce34b979241490567558f9a18b84d647d851a47686ee0f88c2a0bc482f20b86130e1861120bc32a0e184ce32391fe23a91cd177c32a0e185dd1fecdfe1af44df0d791f646e84de0bc47436d7870f1ad9b791bcc386480432b0e183291b6c0961a2c4ce15844df3258fee3bc8689025c096137935a0e38c79137c4de1ff86a5137c4de0e387fe177c4ce2a244df537838e0ca436313391fd0cac4ce480429720b891e3258b861c387f9025c2960ca80960d8935a0af86a50d8cdfa24e86625fa97ee137909a4e0909e17782da329a08277887ae0d8890677393a630f9df209f9c427e599f26fe939e3479bd21b687a24e687426f845df4e08dfa1989b7a4e185e64d244df5fb97ea24e9caa0af878200e979a1869a15025d26e4928dfa19880968208b310cac29613785de4d693824ed93ae323832a4e98b8218093490cac9a64ed93ae32386624e093724e3804634b9f0241490567558f9a0ca84d64ea851a4e686ee1bc8c4a4d245df1ff89260238a521779f26023891226b94f220c954e55b8c364f949af76a8c423df95825db94f9249c2d224b89261a682de58ea09226b492729489261a9d4de52883361a94a5358a95c255c9f8a5684927249956e55e94f255688325539e424158f9a3ba93e61edc5f61ed49277c986620b489a60a889262948c2234b9f8a567958a53e9e421bb868241490567558f9a0ca84d65008c4b0f88c2b6869e35308d50656095be1a385ee3fb90563e68eea1ed940d294ca5234b9f8a56794fa790868241490567558f9a1468329294d50656095be17b98323fb492719895ca54f95aa19c85ee1368c7613ec31213e9b3d246c8562eb44df0a592a249b92224a6924a323891a4a68b324a0926e269887a1a682ea4a88d2e2708c8e198907a41f92661a09f0241490567558f9a4a5832a2e2851a6ee92865a4854a2499e627109df21378d8d246c08e3988b81146c91a74f8ab61468cdd0a5c296537935a52883361ff86a5211cd2a3cf45df572957a56a8c2258a44932679c990a5c29612482da1ff93824ec93b64dc938e011899e3498c4a4eb893a3299c4a4ea9e424149d5672f832a72684d630385de5a18d151ffc69a1da42bf1a69f0a27082bd1dcc92e5b48145124d2a24a0929e49b922249986820ba869a312929a85984d68539d564149e424a542972cc84921dc9386569954e43c90f653e95820b4899e1a0833631295a272a878209b80825679e42414905a3999d5672f8f720d6a14e72690ee527851a303808e563829674296ee5628a8a1ff81fa565a14a20099611dcc4922948c9626787724e094f220c955a7c08336414905a3999d92211957272a826e0d6956e2e28c2a30cc4ce4714c2b07ea0c600e4847267955a32594f27c0905272f9c9a303883256b84ce471956e5278a3630c95611dccd262679f8a4e3910244195061a392ca414905a72f8ff27268d663038c1e30a95c20239caa0a596ee2a295be2ce95b674295b22118fb22af940d124d3b6) (ReplayFast.packedGroup 6 0x2f5821221740ab01e9bf20249abe29e81b20199bfa0009926015805a1e580aa660812a07d816a39083d220f9b061189fe902ac06606c9bfa01e9bf20009926015805a1e597ea5fb871282889c66c191d639083d272384ea532849a6f49bc21ef87c60da8dbe261409306c80666fe807a6fc800264980560168a221e5a05a0a285a26609b0604c81f60598afa2498b863939bd21ca844a0f58f022d08ab22ad9441016c07a6fc8066695805a2388422184405b06c80666fe807a6fc8002649806a1e5a16a3a68e4a0ff81766c181262ec40030008b32002d8a65a9812d000c002695847a00288f6629400b0009a5611e80921e580626af800a6f8805a6de400b0379b061e587ce6f4800a127987a660405b02c8a7a30087363ee8fbe3f184063ce8e325a094ca01685a66f499f26cf857240340630358aa21049c8602a9bd284594ca0188f4a38d819603c40030379b062be879604f98a65a99abe10896a66af8a7a0379b062be8a223d0998202e83022019be22f58b423f38fd61018b263f08d9a0ee8ac60008a02787413f28887960e48e9a3a78f4611294ca2d09bd22f587ce6f8407b01981b22a3807a6af813e05e824a781891e111424b05e868a019417b06c806601e9abe04f99262a39bfa05e9a562959e060de9b0609284476298c220e6c7521f9424b06c879602c80560928e42475437b1188b1e283424b1ca9c8e38b83da5a29bd21d29be105ec1b2019813e6498a8e6fe879601aa16a3a68e4a0ff817a05d9b0604a9c6e66088060a39be21f9821234298a504fd1b61a2873903bc0b20869525037cb1e04f407b0198a8e06c97ea5fb96a627498a60a2841203480ce40489e629596922ea8cb61e29b1a7148a5e850885a24e868a037406703b9bf2019807a27a847e06c87961239c866499bd2845865228aa052065c1f213440ef019807a27a98a6298847e6ff81b21e591b664983de7218652015809a6f499f20659b0603b9abe6e880b20928ea6247937d092c39a1b08f3a3828e760929c021929b3d03bc07a019847e29883de02699f227a98a646d9926015865206c87962749d3a660872a02b81fa6de816a0c180ee390419701e806611f8a620f7801a72241736fc81b21e598a623881f62e1873684587ca6f8407b695807a6fc817223a93bd01eda5605c81966c193be68580662929bfe06c87962749d3a660872a3a88ec23b29c8e39283fe64987da6f4807a29186dd065da5605c81965a19a164ef41970199a5605c98a64ef841e3879abd05cc0666ff81b21e5848a11b99266c186522bf83fe3908e3a2c98eba1118ea26e899822748b8104bc8326af406f08c84d1019dbfe6fe81b21e580666fc83f63f38eba01b817262988266af89ae6c18ea20de998204b992611e819526bc4624ef883310a9b79209c0865fa97ee16880be6c18ea2660822a1de981204697960b68936630417301b9bfe06c87960fd8fde3928fd67238fce10194ca6f481726af842e13a8e926e89982118967505cc1b21e585a27219b0611e992604b805605d406f6ff81b21e583f63f78e4a3f58b263f38eba6958392629806e6c18ea266083fe05c99250ffc06a475417302e8302251908d01bc1b21e583f63f58b2669583926298fce1018bba2bc806e6af842285a8e92649998211a819501bda560e498a606c879662e813e64988ea68c40676fe9bfe06c87960ff91b6295992620998a683c92466c1812e5a19abe0de8eca392817605c806601b81f267c9bd26508d0a1d489a2694811d209d1b66499bfe06c879601589ae16884626af891e4ef43ff6fe9bfe06c879669583fe6298826649806a20c89af6c1812e05d8e3a3ae8ea218899822749ba120cda5606c9bfe6fe83fe6298826649806a1e596860f1998204a81763908b26685a1690f1c22a02e814a69683c62519196046811e78e9caa64f48276958a3a2bc879671c9b062099abe29f88326609a163d0483328e80ba423823a1ca87526f89bd284c807a3aa86dd209c9d22e399826f88ea2474a1310ffda5628e83fe64988322099abd20cc05e06c87961079fce3a68e4a26b4827695805e2748a890ffca3a6ff88266c188326af9ba202c841e29f91e20ff4833274998220c8ea1209c46a20993bd08bc0ba08b4c231d789952e3c0be08e4b87015812a8378e3e05a4b836fc8a2e23a99d101dcd467819d320a083de721872a1428cc2316809a6f49c0201d99f1067c23e122819d2cfdbf22ccc43e6de4a8b66081663908b26209a16903bce2e03b4a531d7898908ec07e08e8b3d27aca6211f8f29271c4624d849af083817908bc22e04649972a39e05262c24221b492728887b258d491f1099b79194c12e04a86526c148eb10d9b79037d16248280de4ad48c7685803920ccec22c98831059c12a07d816520cc9ea209c4326de46532ba99810fcc41e4ef41b30fc930a20c932206c9be220986524c441b319481b208c966d194c5ba19448334c8930a45a88426f892fa0fc92de20c9f86))) (q (q (ReplayFast.packedGroup 6 0x29187ca327875e08e811e019886a00c8a7a5b38b9a00340071a789be567854632780e600184ea14b83ee01985e66ac9a6e1d787522be817601c9aa501acc9e26f86ce0569e7e04b90de01a45472b9993e54c875205687c671489d50dbc47a15184b2049836e0e493d50dbc36e192875e29e8239151c6de2b4836f5a48925002c14201f84d211e9252002813a423999e84798120879672266871a273885640d8936786836e25c8d3a1b79f462e9400b134803a050807e134847a0028d3227380fa1b7a1ae29b87ca1f19531002c142134847a1518aea12c95320e48d82314930624987ca002803208e4aeb3608c52134814211e86de2498ad305680e5249cb461ea45471b78a467c395323818159050c4d211e86c1002cd8233e8c5201f814203e800a25c89662b48065050cd82314814284f8ad21519df22ca406324980612b2daaa6d9842a6f54ac710f9aad2a5c0e61af4a8b033901125bca7a1d29f4a254896e29fc7ee14c4a7b21a872621b4a6f1d7a13d291c7ca64f841d28acaa228a8411290cf6e28ecd1a24c811d28bd6a6803979528ac02a2ec4a1f7b78d0e24c8995283d8e610a99190e6c392107811e1d78399280c2fe271449f12788bd271d29e37892a1249c92658a8de258949273798dea58b48e7239892526bd7d62ef97dd261c8fa2a58a41249dbe62ef9be9127dc2e2f49afa127997923dc42662648eb6db8bd26da48e72f18bd26fd45af16b84ba173ca9a4d1915e1d598aa0338a5e17385521648ced217c7aa20fcaa2816828a104869e32d80d2372897a2c5a021209c4ba00e4807018943e803915e12e47db08d807e5e247cb1ef8bda6929ab21069b6d1f1c7be14b84ea1069ab2651817608291e91efd8766d947ab2a38bae2e996922c69e2238547a721b8ad21db47a347e8dea47f473354d8dea54e46df0e480391b0c41e00e468b6aa9af21289bdd107c41e8769a8d107c68a107990e68b468b616841a61f46531949bda2f49bd5194cbda2f79be5192c64a6f78bbe6f6464b2f38bda6fd46131e29b19108d86e126988d0efd86e0ef98a10e4c3921089b6a1069a4512ac9e210441ff625983a07f98410ffc3fe628424b0929bce09284a912cc4b218445436f29aa610a9b6114bc52e6a3400700196ca127972d12cc4b2651849a65544b312c84a669b4513144854266e461365b9aa21279aed13ada0e680849e64d4423108839112ec4ba691985a10f9a2d12ec4ba10c843662644bb6da843a61f44b76fa9af612b9975108c42a1089a2d125c1fa0839841102c40e10289e200583dd0ead92263984a263d417b0ea849605e9ab10dac24a6f6836a64744ab1e9991d125c3aa01e842e0eedbe61ec991903dc3ba03d4457102840e00a96510eec3ba108842e61644477478d19101c4ae65e43ff61b8ea261043d361b98a212b98410efc4a261843bb691989a1079aad0b9c87a0b943ab6f2989210b9aa50dec3aa0de9ab61269afd0eadaee6ee84a26a843936ab9a0210d9a8d0dec4b612a9a6d0dac7a66f343031258cb1092dbc61ea87a2644421b2748a9a5f8997a62780ae1fd8206394415b0569ab669b84ae65141b36f79af212b84a265c89d26aa415b06c815a128997d06cdafe12e995505ec7b263941776aa87a26a941732958e05037c0de5b9416b27094b9059c02a11541570219659054c3d626a8d823629d82794413f26a9fb104bc8e625c8dc5049d52255040ef3468d0e24a8a6a1628c81037c0b20c1807902cd9ea63487b267840937e8932501ed83a62787b2624407784e91f901ae086019c11a047893a3174063586a106587405b1cc8f55010de5e6f3400b77c80f9000c0660008b0600289ea11f8a626298b6e0109bf2016842e0f79abe0059699016c066000800a11f8a622c18b6e0109bf227a98a606c8796123992619480560189abe02c805a1f29be2084873605a8e3e03c405b06c87960198002002847e27a98a62988b062db80426fc848e64986526f4a11628a820e81440432a38075002c0661a29a56000806606c879600298a60169b06010992601a83fe3908b2670c83be28b9bd26fc875273d404312288f5002da5600081b21e580d6017800a6af807a6f880426c1809264983fe3908e2e03b9b79024c0b201787961f69bd2291872e1b78f4a38d821a03c4043000806606c97ea5fb83aa11b8aea2c49c8a0559982649804205481722928a8e791948101eda5600081b21e587ca1f59bd26498a460169b060ff9f627f3405b3e88001002c0d6019800206c8aa2094878a0029b1a104400b00080662a8825206c87d6687885664999822878171000c06601e9bf2000800a000807a2cf400301681b20199bfa01e9bf20008a221e5809262996a60219abe29e80de6f887e62f58a6e4919b062be8f422d099823f5822a02e8fc2046872a2b240df5a99abe09080aa66080de60b9b05037c46213440ab09088061c4a0a21a880c1024c1b20199bfa01e9bf2000992628880560249abe02a9be2) (ReplayFast.packedGroup 6 0xc800602a806a02c808604b93f67258d0a050864a0ca87e60da8a1e1148ada1a7839d050c26229440b30c083921f28a6e1178bb23509e7d01ac03202a800a00180b205d846204b806a1af412f32796d628e406b1a880860e8a0f27258d0a01a8c221f9836d01acc9e26f812e79f806a01981de31840b300c80aa00280060e483021f18c6a1d78a6e2fe8ae227d845d02ac00a00c80b205080861348462054873205e865223980aa127417b64f817219241530e88d8214989ce29a97ae19488e62198c4e2e78b9a1164143291839102cc03254c86be1a7959e0fb9a8e17d961901ec39264f8ae61ef875209287e657c400b00c800a1af86a215f400b002807a0e88032001822602c81522f68bbe295817a05c8a1e2a38c9e6508cb213381421958dca3118d4211641431a883160bf915608384961c48285002d43e003807a00c800a31a85be5b3400b001822601e80324c891f60588cb257c846254c8142075800a6a38ac6618400b0fb800a0a341d72958e062b9837a05689461a881e501fcd82650892501ec00e107807300e84d101bcc9e1338b2100cc07a01c80623308ba201f8032075824201b808605d84620988d0e23988ea22f99425eb845231980aa10a99e61429b320239c2e65d9be66bd85a64b7813218882763b08efa18542630218c221d7886a046822e1c941773ca8faa05d406f01f800601c8ba201e8032075824201883020e4839a1d78a6e24e886a1e2898601b8ad21e283c6206406f789806e20641d710780b22ef817a054891a265415302c8bd223a88f622f403301c80622e8807e001932232c84ce47d812605481d611880860988d0e6508b3609f852e10a803109fd812860822d098c086308875e08b8159075ccb2133807e01c8ba2018932247d81520e48a6e1d7800601e839a0c083864ea9caa2ec91960f18a79054c4ce037cc6a0e187824ea407b01c80622e8807e001807a03782425958a52262875a1508d1a329815223a88be10a83ba2b641530498422260959d037c07e01c8ba201e800608980b20ec84ce21b842205480dd05edab66dc842662840df01880de32b994227188a2717415337884fd037c31628040b36ac989e1099b6d01ec41e294839101cc07e0018d820758cb2133846201c9f96054842e31c8f0200e88561d3874a0898bae23991f60ef953101cc49a0758cb211884ce3608a6a01f800601ca0be2948c5a23988ea22f803a2f2842a127817a646407332c803a126807e32c84ce21989ba21b871a0758d8228884626508a6a001822601c8c3e3168c56844876e1e9808e33ea07a34e878e3628b2a2548bca241807a12c92de544816202c827e46b407b08982620c586fe0c580e614b930a01e80de02c8426484851669f417b46e92de0589516379951901cc22613a8bca05c849e22f817a01c92d913ac31613a86ff0bf834a02c928913ad16a4b783bf08383bd126c1d63608a2232c84ce01f80061268a5200e95f21088a0e5b9449b32c800600e84ce089842357c932205891f5089d8e6642842660e41d701f80060c08cb213381d67e58d3a10b845e1b0874e84f41d732c807e133886e1b0875e1b740a3206886901fc0062758ba232c84ce2b284621fb807e19489960ca80a21f98752075842632a9b65075c2862f6989d028c07e32c800627584ce2b284621fb86522a38ba628287aa2eb83a201881d60f59a3602886fe2c28c6627188a2089432b6ac8bda6aa428f108849a1099b5d089c2fe32b829a37888027d641d732c800627584ce2b284621fb807e1948a8e2e98bae265871a1ea96920e88062089808682f981202e8a0a6e5804e075832901fccb200189d61338aca11887ee81f8bae5a480622e891f60498aea1f9828e7848f0213a80a2254871a714807e34687763439812650974101fca8e1d4807e0fb959e40482ea0b69f312bad3220188ba257c836a05883d668d991e6398ab20fb9c551fbc64a47d87ee0494acb1338ac92b4ca8e3af4acb1f18ba1288c3d631c9a35275cd820018cb2133803a1f18a6a65089d62888c5a0f5a0be0da83160bf81524a24a2338186522b291f64c88b36085a00658649d7133803a1f1846219288c5249c31631a48c747d95321fbc68a08583a91f1c7be1f291f608598e66368547106990913ac92a24c8f0110bc95a79443f3194836f0da95f108ec9aa7e5897a0c287ee1d3808a29e8119087c22a107417729a8d0d050da6e6b9842661b407f63998620849aa901ccb3610b983a0d2984d00cd8e60d299a5001cfa6001822208f823600c9bfa6af9b066609be262984ce0fc9a5646d9c866fc8a2210b8bd68458eb100cc006003c4ce32c400b1a7959d001c006134847a2314007134847a0508006423999e847821e1e58856251803a1af86de1a8869a03987ca2a3875256783ee2e99ab26809a8e6a98aee1798071001c00a050807e134847a0db89be00184b254c93d61cc8c9e37289720e487ca1d78065001c36e26f807e11e86de00e8006)) (q (ReplayFast.packedGroup 6 0x47f407b2408001017c7d606740437de91f900adca276c400729288ee294875e1f080a1000c02a01080066fe97ee5fa800201e9bfe5a998a60179bf21ce80062cc407b5fb97ea2ee805e6fc4043000800600a873a5fb97ea6de8042133805e6fc843e629979601697e1017ca56015c05645740436de93526fc843e6298f2a05d8a6a61194e100ac0066958006000873a6de843210d98a65a19bf1004c07a07f4007000800628a800200185a200a9a4a5f497d601084ce11580120159be62399b6e10d943d015ca9a4d180d22a2404300a97d25f5800200185a2134846a0108a9a27496864d1915e62780d2033a00e01790121929f0e293896e29e85ae2369d3500ac0020018a2a32c802a1338043000800601088e6000800600e846a168805680384ba5f88aa601f80aa7788a3902ac06208e842101fd91a6368436642405700e800200185a25e584b900accb21338002001915e4d1802a82c80ce03496862748a9a32c846a16880560178bbe26b864a5f6896e29e8ca6173405f0008006457934600aa0b203380d25a189d211a85a200e805e29e874a01f8ca625b894e2588a7d01fca9a7ff8805017c81601e814269384326dc4057592964e40489e611740431de89f6843401327889e60598411001ccb2133800600080125a9989e010991e816997a07d8aa210480ce034802e005828a01597d601791f61e89de232982e60ac915602a9b6d017c00201083020048aa2104803600196a66278cb20159be664783a602b88ea10f8039004c00600080420c09afa32c80562399be6017989e0048039017dbf65f497d65e597e2016822a1019531016c08602f815671f8119015c0065f497d600080420c08a9a0a09e0624c805a0a293463298e59004c43e6db400732c84ce0108302000805e2a8a05a0a2841203480ce02ca07e001802e00580120158bd202d91f5015d91a65d81f647d87a23299de20b982b24559b6a0c199e5004c00201083020178aa2816828a10480d203380b281f80065a98d82650806a47d916a2f48b35001de0601f872a00496ca5a397c20f6812a07d80561ec800502cccb2133800201796a601083022a8828a10480d2033964e592807e6268bd2816806a47d40af3608a6a04f842101fca56404405f0038002010805e2398cb202b80d600e80b21de916627e8aa6803807e10f91f6083990901fc0420c088e601f80624c880ee2cd407f010807e0c040b301088e602c843e02d8ade46f40b7035806902cd91a65d84b607d91bd02bc05e00080420c080ae02f8156021811a24d97e25e58a2e2788aaa2a982da778a0be4958062234817102bc05e23980020108302626983a02b9166803807e01891f6037932102bd8a20ff83d23b391be4b8844a05883f5017c0420c08002016c3a62a68a562de9346457801603480ce4fd88d2404404302d9afa01681f208d822208f989e65e8042000823e08d989e088997a02b81f21338aa21049bda068879604b9be619487362148f767238e2e5329bce7219a4a017843a03c404302b81326f69bf619284ae1fd81be3958f7a3cb884e2128a761ca872e1e580426f9405b02d8cb211e9a4a00080b22a896a6104989e1e1812e1e5816e6f987ce10e805a6f340b302d8cb211e9a4a02c9be600e84366db40b302d9bf66be8cb211e97d25f580020e98a9a27486ce65e84ae4d1821a45797e2005802a03480ce1e187266f68152404886a02c8ad61cc41b332da1bd05bcaa2104883e1848bad02dc00e00080b611e81b102dc00202d81b659787da28b97e25e589360b69de22aa8aa64958062362894e05b41b702d882632c41b351b8f3600a84a905edde23db841505ccd8a05bc95263040b70008a9a04b97e202d412f46d89d22a683a681f828a4d182ee0058036034885e08f878604b8cb67b4869e372a17229389720148756606a1421668ab21248a3d04bd6922eb9c5238540b746d80022748a9a0e986ce32c84ce4d1915e005802a033a00e05480b20188bbe26b864a32997da7d28a7902cc002457a00e4d1878603380d246d89d22a6943e04b91f602d80b1054df0e77c899902dc00227493461c980ce034915e1b38a9a0e9820602d87d2493812606d95fd02dc1b25f297c602d414346f91ee2e4920504bd64e59283d202dd0127c3812502cd93610c996102ac30667a407b01e991607d997101ec21208198cd01bc0865eb400b33e8d063d88065001dc9205b40031ce800600299266af9bfa000806e24798a601e80aa08a82426609be20d280b667c9bfe650824208a8d0e265a1921ea40ab24798a66de842a6fc81426499be283c80020d2821667c994215c9b3e81a85a6472406f001800a6499abe6fe891e629807a01b8a5664f81722b992466f89bfe1d49b066e88bc21939bd101ec00a685406f20c9bf101ac496633820260e40331cc9531002c00a00e8cb1002c00a00c800601a84ce01e806e05d830101ec00a01a8242133800601e9c863ea87e60fc407b1f2807901ac00a) (ReplayFast.packedGroup 6 0x3a1802a83881362c081aa00594b204481062188182091411719680aa4d5400f00394bd02ac11602a865a252808e04a812504bdf0a83e85e1049d4a22638de234986360498ff65354127378902e40e9cce3e69e42049953643590da8238c8e2d6950d04ac0aa19694a272a858609b82be24e894a023898e1968de218d8126414905a3998ff24b390ce43494760cd9da216a8b8a0d691aa1ac8d0e2ab82162fc41277909cae53e40ab02a811719694d102ac0aa19694a102acde2196863604594d649292ce43390d2357838e267808e46a94767908682414905600d9cbe3e6a0760ec80aa28181c252c9dda526411719686ba51d92ce492838e46a83363788d2618d9e421a090527559cbe18b901a1358c0e1ab87ea23240f34709265004c93a736801216186b21eb40ef252808d02bcaba4d7407b19684d201e80ae5b385862fe96d67a78e1610040e36a49a0610c9865034e1c26a440bf17d9e722b080e24088eb611040af196807a53680ae4b340b73038c1a02d40af19694d602b865a32c90ce52890d24d686a257482d20df82e225781465268c3a24d93be17d93c20b040af19694d602f80ae1968cb2528949a19d80c67a793be2b993c217d9ba61ac9b81031c26e0a984f202340bf19699fd02dc6f602340af1ae83b501ec65a01e92cd02acc0e30682aa023407b01e865a02a935a1ae8a2623240ab19690e501ec65a86d924901cc69e7c29ef501acc92310405f210882a4c540570b6829e0c6400f378800d00dcdde11d402b34b8631006c1fa22240133298011005cc26305887624386c67aa401371882da15a85d9003cb3a1a940030038006000801227480162388739004c0066298002660801a00180023e89b0600480066298b3e00380065fb97ea0008a4a015401300199820049bfe12b93be1339185004c00e0e980060008b062a88a2a00480aa01e8baa104828a6c184d26f0803611f84a6446918629288e1006c20607d9be20179925003c0066af8006629873a2478007001800e006822a5f88aaa5e596a600a806a1a680c2202897e737406b0798e6a053880900ac006003801a08a802a28b806200084d22d9861e032979601c97e227a89d2219886e1d6806a1b440730ba82da24f811501ad7ce5c084365e7401b01a801a001800e274a05a459a00e04c406b006800e00189d281680ee04b8006003877a2a98aaa8169166006800227480ca73f9de23468d0e12e8d6e35f9c7680282321ff84ce07b90360dd401b0318001005c77a27d8a6211f8b6e11f9fde102877a29883de006848e72180ca13483762a18ee207b40132c18ed9003c01200180160038a2e018802b5f88aa602f934605e8a39005c00600496a603b86ce02f934662e800227a800e134846e00a861e3c980f212d84362b740130038002004806a00586ce004800e0018002134848a11b847e01c9e7e04a882501cc0b201f80b60f44017004800e000801601ac06a03740170018aa210480360a280022c183a60948ba601c9119004c0120038006000801601ac90201a40170109d4686f401300380022408002003800600580ae134847e00484ba46640af000800600380160e984d22d98b5e2d4876e84486ca11140170e98a9a29293464578ae200580360349ed28208932049883a2d38b5202b973500ac3a601c802a7478a4104cc4ba2e8412f12e861d04ac3a62a68a4a8218ae103cc0f269341270e98a9a03dcae224c80f503cd93612b9a0d03bc1b23ff40ab2a88b062e9828a09484ce751883e2168b7501ecaa23c7828900adca2343400700080061228cb1001c00e0018002134847e00a97061b7402b000800e134847e00a80ee0018b0602a80f21b780060009cf62a3825224c8b6203b8c9e11f8b0634486be714871a32789be1a8869e1b0803a696893e32f803e1efa1362868b960c38bfe049807a08585466394127471839647240f311f8b6a15b9baa1d9811e03c40ab000800e134847e00a80ee001825a1b78a8e73d8856094402b00380ee00080062c1a1223018dc2134848a11f86de2d9803a1b08b5e2a398b273d876229487be3448cbe35f802a41a803e02a40f7728887d03bc00e03b40f303d803903bc0020018b0603c812603b86de13440ef298847e03b8b6d049c00220e800503cc002001861e01897062c180f21338bae2e987220dd885a1e2880e805822a2a19c8603d40f35c184d211f86dd001c0023e8800503bdcfe7f740df1e891f5033df7e4a640070008006031c47e32c40b33d3812502bc53202b895625e81a502bcb722c3853102ac20a02a40732969f35001c00e01c80062a5821e0564007001839101ed8da0859a41001c0b210780ae01e80021af80061ef80e60ea8bce08591f5001c0061d78a6e02e811e46580c673a40b36ad9a4e1069b7102bc39201e80022b998b227d80ae0189d0260a9ca61b0895a25e993e43840af01e8526107993e3c9868a23180422f3821664840ab08598cd028d2a20e3932d01fd20247d8de2)))) (q (q (q (ReplayFast.packedGroup 6 0xc789364c040771808fd1007c0c204a80d20078046016803719080760e193b637780360319d7e22c407701d92020318f6a75f808d007c0d204a80c20ed8dda32d86e226f80de5ef88ce24b808e007826e13c805b0f893b1007c2da0c597e2016801e1e7818e58e40d3034809237f86be00392ea011860285240d34ca80c204a8cb61b8950226f82da05680de4af80d24b7867e4a940df1b8810624d969a0d08275034d7f26e08a5e180892e4ba808e3069c0e1e785765f885b5031c6420318095030c03a037820e03495a643d90f24e195a20308dda83f82b9030d58219080c219b86a256a80963da80ed030c2d243c90f656082de02a890a24b808e13c884609b954e0c580c206d40d308380de03493ae58995c21908d2a0cd8376001800e0c895710ddc33634a864254d86720fb835655c800e30b86b600097966af40d308380de0dd85f600c80d20e786a2018439f0cd93b24dc864234a80060d5800e4e040d356186a24e3403337680620e780320fb80d10ddc5f608380de0dd866e0e983da1a880e685283921c3894a190808e58b8912051961d0f6c66e4ec8642852870d0e9c66e571938e1a8a14a572839211380ed0ddc5f632483a60f682d22d59e1a0b7837e102808e175836e54e83ee0dd440b25782d2252877213d90d683590e90f6c3124ec9b9219086ba6d7421345f91ba2d582110e9d1ce4419102541938e02a83ee24d80be56c420f4bc82b24c980de17d92a627082d20e992de0fb83761ad86a25ed9a9e08381fe6e989364af43772d59a91037c0de156430718d81a5037c4060c180de0e1835e0dd91ca47f91ce807800e17d86421d043070d792fa4bc916a0c183da4b744071779325100d6a65a6889e0c543ff65a995210699390fdc1066089c510fccc8e3069eae4ee43df7d495c9094ccea4088eb609443db06b8eed0ddc37647e43d709b97b10cac63a0ca43970ca863a55c43130c4938619f94f90c8c35654d431319d8321095c3964ae40af37980ad080c87a24a89a6315a04674a83122298d863609fba79b809e71089662d99ebe09582010f4c32a18e95790f2c32a18e93810f1c63a55343bf0ca863a471421b2f8838e31a821a4a643bb1a682e50ecc68e20443af0eb86721a392fd0ebd2d619e92e50ead32a4c88de24cb43a74bc92de19c92f90e8d32a4be863e4ba439f0e780320db867256f8dea570439f84295a10e6c6a20b943974cb932a4bc92de0c992150e4c32a0dec37a571863a55d437b1918642556437747391fe471917e7e791c90dbd5c654e8672569436b4a6838e4c943474b78b8a4c8432f32b929d0cac00602543275bc868e3bc92c90c6c6961a492d10c3c64602543074bc92a682e92dd037c38603742e70b982f715884be48542ef14692f10b9c2f64a942c74c9932e37993210aed5aa37795a50acd3264ca8dea4c842ab4eb88f24ed428f07793050a1c2a624b8c660a0c18e06785727b1427f303819d09dc9be0b686e232d8a5d00bc5f60fba1be6a7401f00b801d009c0260874263830a17e360404b59a8c5a1198c9a06f8ca22288226067986a1418faa0128665096cc5a5b88cca063425317d83ee302424b13782da329893a0c985e2736948a0568fe5021c086020818d091dc52157423b24e8239090c8d60a49c6101bd94201b831508fcaba17d9ba508ec16e0cb413704d8fed08ddc3611c837d08ccf0251c8179089c3ae0e88179088ccfe3d8421f01286ca81182b9086caba30782c1084c67227c40c302180c1074c2d20df810a07440c30df8802030420f2b987e27f58745081c00e16294e507fc9c245988de5e6409b65083d60269fe504ec34e0d498d502ec0ba04e40672208c9a07f8065052d9be5b88c5a32689ea06f413b0138802052813a2eb9ba20d4993263e84a263c4203328871d07fc93a3118c9a70f41f70b4869a70d837e737829e25f831e5d083162358936178978e02e96a6004811a134a04a022860d07cc69a0df82de37f813e1cf41ef17f80da61241535e6840e21e815105ac04e2218169078c95e74841d734c8dee7a08d866208d0d06fc00e61741b7003972906cc53614441a70038095068c00e0f2419f0038595063c00e166417b003859105dc00e19a417334d834505bcdfa17a41670039dbd058c00e163415b13b915d055cca277341533288bf5053c5f616c41471a38c35050c4ce0b1413f003a0cd04ddd9683140073768005003c65e003405724d805504cc78a2168e72073818104adff24be41274c985de4eb41170e392f9032df9a4a640b70b49b9615540ab0b4a0ad01ed2f2146938500ac4e24a040176e48bea1069a65004c18e07880ca04b400f003865a536400f003807a19694dd003c65a534865a02a801204594a219692ce378865a18d935a53586865e4803641480b672f800d004c65a02a811600494a219692ce22b808e2638876378865a34989b218d83364d690ce43290d2519949a3259d5217e9f1a0e1905241794be6e591aa7558f5e) (ReplayFast.packedGroup 6 0xa916a0cc835e473809a0ef850a22a808e264891221d803e48086963238b8a36990520d7828e26d91ce4718d2e3d782f21df906a41b90661a58c8e2e28da64168ff24149c5a00586623518aba0f08be60f9881e1e68b2e2bd8c0e28c8c124798b4a26a83fa1f78fce34e86d62779dd629c826e02c402b00a80b602ec3864c840b700f802a0e182ee4b7932e06b806200e402b00f803a47d91ba10182ee17d802a480403f005866200e8df275180b602e80c23279e8237c9d4686f8c060d79dca66f8c3e314803e03181ae03940c70ff806e0b9403f00f81de25040bb7518df202da1be02e80c324e82f502ecc9e7519dca66fa0e600740b7149840602d959e00b953102dc23e0bb40af30780ad02cc18e06783ce78540af181863e6dd40936a79796622407f1548122153407b2f8838e6ba80a23c29281016c18e0978179007d1ce02491c9006d2664a5803249f401700e8016016801a007807a0e3807d01ec9c64a5401f006805a0ea401b01e805a006801600789c21a682ea737837e25d83061af8dfe32985e229789d2816893204780ae02880b24a7961e54e95e20368b8a2af98c902cc38e03c92821bb8682190988d02bd1ce48091f646e91da2e286822af9c09026d1560e0917d01ec05a00680160b982ea07c869a0ba8ca617883ea0df81aa4be932e4c892de0d186827669e41016c01600682e20b9403317d802b0fb8fee1a381468669055006c01680280167fe803200a8016016801901dc8120ec867a541405b03c838e32b807e016401b4a592a2455929e4a089c609c9f8a26786420cd9cae135926e4148e6672f901a3039266067801a018403300a801600c40674e59a624ed40631a38b8a04d40330ea825500ac02a005839a1be402b005803200a405b0c9920100adffa0188dfe016802a0c1806617d85f24a640676de86420cb405b4c993224be921602b932d00cc0160169aea005801e1a8806637686be00380320cb85e60ab4067005805a032801600786a201685f600a835e2d5832e03c8212190821a0fb800e6a3405b4bc932631a8aba0ac921645a970a4088eb67a29ee1007c2e6005c03a007824a007801601d805a5718336569800e55d85e6571863624e953a0db83ee0d5a14a34b8dda58b853e873405b01d8016007805a22b808e56991fe587805a01e962e32589b2264887622b9b9605f914244f893a54e8b8a1a383864ec82d272a8782571829e019833634b850636a90524169c5a3d79d921df9852831960206a8a8202d837223e8ca2041895e203898a5788232285890e813847a058407b7468361016c39201e805901dc01601d863602e81a6026801e01d800e005863602e81a6376803624e8636069807e02c83b20fb86ae00385c6120815263a9a060389a920d2821607e843666a9ac26529ac6020875e08b40bb01d801e1ab86f9024d1ba83591c501dc01e0058076001864202495be37895c9026d59e37895a9024dd1a7fc407b0de800501dc01e005899e24e80766e5807a02494fa56795aa47290f609395820e183361909e424e190520b49caa1e081fe16a8e6609b80820d686b607e80ba6604093007801601d807a24e809a03080920b481fe031866e03992ca0fb905a7648ff21ad9abe6a786420d495be47398f22e2847a1329a0a08284363ec40c76e5817e1e09caa02082d2019850624e81fe1af837e786823607689764658f8a33d822606f85aa11890da5219105024d3961aa93aa4dc80924e340c324e95ca4518a9245293b619082d207f85aa1ad9abd026c35e5ea86f21aa838646e91ce47d80932e283ee1909bba0a29aa101ec93a1be8df6746a1c6039807a0fb9abe1909ff101dc392016c93a7b78df6871837a01b9a15005c0164ca403724e806e3438d1283c9d0d005c05a00780760ea893a00d9caa1e086ae02082d20039e1a0b7837e70d823625781da03f809a0eb86ba005407701683aa007805a24e80360b481fe02480761ad92f24cb83464be83ee6af9ada0e888721529b9669d85061899a8901dc0921e09caa02082d224e81fe27086be78682de0df9c3608d897607680fe04683ae0fb8f8a0888cf601d409343690821c540776a49ac630b9ace10d8d5a681847e6b2403700d932d016c01e1be86ae0078df624e86fa871866e7469ede01680064b792a63558d524bc916a4be83a20b283ee06b833a6e588ae3118366023850639e8e7e3a09c5a3ba9d9213086261709a8622d847e058405b0079d1a4b792a6007916a37d893a8719ede3039d1a06b94b60bb83ee42492fa6af995283883a2079893e39e88ae2e59c5a0239ea20f5930100dd16a4a9831a4b7932206b8b8a3fa905a764a0c60bb401f00e80c200780361a6812500dc01e030932658995c2190803601881a61fe403747e82e2299401f03082da00782e207c401f030801e01d9ff2016869e19b803501dd32a19b869e4be80920b692a645a932e4b7833a4ee81ae4178e860d988ba01d92ea77d808e73483f209b8ac2)) (q (ReplayFast.packedGroup 6 0x46a9d9e53494b22239475005c79e15e97e20c5401324b947e0a840071338005002c3327b54007010801e00f8006010801e23f8015001c016007a122010800a37686620018012080808e0ad80562f88022314a0e6011a0be00e806600a4023360847e01f401300280161988006007a1222708042376893a0b4853e72a878200c803a1af803605c802602080e683a81560178c5631480222089c4277c899a03e8bb200492ea55e956e0d48b8a22498ed004c006531802e004863a147958100bc34600b405f376807e43a8261011dd6606c853a1439991007c2e600780420028dda8268075007c0420059e82327801e5b8a15e66f8b5e174401f0b98016198800a376803a751a1be010800614f807a00580420028dda751a1be198803a14f801e7a08bfa5b58e1634c9ca605c96ce01b8c9e27389be42480462548d7e1d182ce05c8ace7a0800652d92ea7289ec22c788660c09fda14885ca179805e563401f751801d010c0620028dda024813e01095a20108016024a12200282c658a8c96570867a34b961a19880060188dda00e86be03983ee2e28daa41490564169c5a3ba9d925bc84ca13180ce06a862622a82d2170808e0dc88ba264833e49481e211f8c4e6888161024c04204940770028dda0058662709404300280760b18042024800a01d809a0aa82c60f780420188dda00588aa04f808e00586620028dda00e86be0399f3e0fb85f626489127c9866e0b480060d4834e0288c0e09481ca2268aba3df96225779cce34ba0a62258daa57f97960438b7e2519eb606698e1028cd82078848a0dc9166638409b01d800a01083860b140770059d46848809a4ea93724e180160028dda751866201d409b028838602e809a4b740a3005a12245f91ba47d809b005800a3769d4619882ee01dc03a17d852686f8c6d019c27a07b4063005800a198800601d806201940930e380cd018c076002801619880060188dda8489d4686fa0e600e807b0079fee18e9ff501dc0620028dda00582c67518c0686fa0e64bc803a03992ea83592f9018c00a0058662001806275182c6019ccee18e83de570406300586620028dda360847e01f8cee8488006800916a471863a473404734c866236282fa710402b48592820ca926d004c3d2572400b00586620048dfa1af800a0ee8016198801237e86be039800a00e802a011a12200f8be20158c6a0288b8a01e92f24859ce24be405745a83be473404745f92224e180da17c83ee024403f0058dfa23f8c5a5b8825a85782260818b5e2d481be27e8a1203d400b00586620048dfa1af803a00a893a27680e600c803e27082d272a8782052861a685853e020821e83a800a4bc83c6560400b0fb9a9e68285e610d90ea6d5800a098403f427909a4e182620fb8c5a01b9abe6a79a0a14d938100ccf6e103402f4bd92fe83592ed006cdf2149823d004c01a586801a00b836a0068016198803e848802e0b4913a4c991365708396004803a848962a568866254d9e424168ff22e2806206a837e0dc86b649480a62cb95f62108bed006c0320068c6900cc01a005803e00b913244b80321a680121da40338489622323953256f9f024169d924158eea3e686824c8959e7e2956e22a808e244803a44b91320b49e72053985278095de13595fe303810606781a27ae401b005803e848802e011801a1a682ea7379f0a0b7803a0df897e0289e8e2ae8032248860a3e7811500cd07e4a086820f0881e20d89ee4a38b660c281927f4401b00b8046015803a006892218298562ae80323e79581015c046005803e84880a200b4047005803e84880461a69f0a00e8aba1da801227f8a0a45290da4419cb62e9975d011c03e005802e848804600e8aba01590d643680e653e950602a807617d8d2e2429049015c2d200c90f643c95821a08a360f0958a20d884222589360419596563810e251871a7ad854a2a78169011e122198932e57295aa54f83d21429e5a244803a2ae85f67cb83ee40880be3ad95e611080d6225403f00a93ae00a93aa0b980160268d96198803e0a389b200b802a4a9909a4dc8b8a4e380460cd8d2e0f2902a28d88aa414905a4e693a63fc8936041805621d89924d29c623d78aba0f082921df8be620788420138b2e4e781860c2403f026802a4e18c8e36593720199f124158f9a3ba803d026c02a00580b202693ad02cc02a4ea409b19893b67518df200e852608f9385004c2ea1a69c360df82de737801207d880100bc02a00b917e005866247e907247d91ba4738b8a1a0902a415905a3e69d923fc809a1a682ea737803a0df8aba06a8be61328b2e0fa9dee04b8c0e5c59155026c02e47e91ce46e868240a90563ba8f9a47d91ca00fc7b600e402f480802a005a1227518df2460803a45e802e45d402b005835e00f802a1988dfa1af86aa82682f500ac40600a80ba005803a00a803e0e18aba0d792de4cb86963ed838a28d881e20d884248593024c4930a0fd8b661e2830900ad1f646e803e0058662) (ReplayFast.packedGroup 5 0x37d96ce34380863ea805a12181b5008c00e31681d5007c0124b394a237d8c9e32c805252385027da88c2526935a1368382492853e6cf856605d40174b38cb2005801e523401700492ce43390d2008935a4d583866e5893a46a810204294d201380160929499005d2ce00594de4338012434838646a823a5368d26042808e21d8cb21a49d524178e8600281aa51d81ba530824652c890e1ee9eaa52f870a1e4402300492ce00594de32c830643390d20238992008893a86185aa1e082be72a871652891aa19b814a526826e0cd9cae5369052416864209c8e66764835a07e870e16984ca2e294d1008c0124b394de32c8306492838e46a94d2008818a1a682ea329a04216e94da17894a251da05a20b8629008d2ce492838e14a91a9005c0124b3892a81180160a18c664929cfa25793560e39cde23291a9006c2864d54017536802a4b340134b38cb2005801a536802600580524b3801232c94d652383824928022023806a526869e1b8840282d4023004801a4b380160e0924a21e892e0088276526402352394d65369f9e528401b00592ce32c94d652380223019d4637c866e52694a223085ee01a84da006808d008d2ce005948e32c801d004c0164b38cb20088012526948e751801d004c0164b3802e0088016523935a53680164b38cb21a8949a53590ce30794a205d901a4109dba76a808e00482de49280ae71e9e55008d4d600894da4b38016167802e523864617b935a1a882de528817613d80e900bd4da00accb2009c30e523402300592ce32c948e4d6a122007c8c2025401b85284f9005d4d6005949a006924a4b3801e0e3814246a401f4d5801b005949a4b394a24ef85f632c801a023892e22a82a6536828230382c22ae94d1006d3be17d8c920038cb224485d653694d20069f2e7c894dd005d2ce32c94d643490ce5288336008a0424d6935626d83860b69df646a808e3e0810a21d899251d801652c867e5378d2e5e48f6a41490565369c5a3d78f52007877e53094d213994be26a885a411880e073824206040234b394a2008935a1a6947643394d632c94d206591aa074924a4ef82e2248860a2ae8f9e537402351d90ce43494d632c867e439838677d82da46a808e3e0810a24494b200594de5e48c8e3da90565368f9a00794c253481c62ad826a099829209f8cdd005c2da3e09df602394d6003869e30186e272794da00594d205692761908c1a6fb401f32c9d46537868640a8382416924a3dc8386))) (q (q (ReplayFast.packedGroup 4 0x94da009935a0cc94de349899e1b59b221a49cca4d59052417893a0c59d0e3999c5a72f8e8609b835a7759c9a002815e2438c0e06a94b27d98d15008d2ce00480164338cb200383060078096009935a1b28d0a0228382492893a534802a04081126e593be72194b27a6870274b81822af8fe62789b6a637896a1069aad000cdfa85780223428001009c02600ac19646a402732c800e4b3801e025801200992aa5364027528801232c800e4b3801e02594d200586ca433a1864928306009949a81081c208a809e0bf402700394de34992ce2678cb2007809643380161b586ca0049cae1b9905252f9c5a72f891681d808e2cb89a274486ea0a694b204c8296530401f32c92ce00383064338016004801e008858253640231b28dfa8098bb5007c8c25238cb24b3800e0c190ce005801252886425368dfa80996e23168706007813a0b58165007e15e37e86ca24e804a05b9f55005c016003d2ce0048df643494a2007800e00894da1908002009869e80380725a987f1009c01e00392ce0048df6528802253686420008d2a863808e264833643390d232c949a0098c0e7eb902e41081ea3c19dba51e924a83f96d64d6831251d89ca00286da18c4027863800e) (ReplayFast.packedGroup 1 0x632c92ce004800e0078096009801a4b38012009935a008800252683827129249000c02202392ce00480164338cb200383060078096)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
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
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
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
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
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
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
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
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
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
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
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
  have good : Claims4 f s26126 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z960,(R (R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z960,Z960⟩,⟨Z2021,(zp false [30,57] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z172,(R (R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93) u112 112),Z172,Z172⟩,⟨(R Z1305 u93 93),(R (R (zp true [22,28,38] [] 0 0 (by decide)) u87 87) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1428,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1428,Z1428⟩,⟨bk113.1.1.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1781,(zp false [17,29] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 27 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 61 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1014 u24 24),(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2065,(zp false [3,6,29] [] 0 0 (by decide)),Z2065,Z2065⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1321,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u120 120),Z1321,Z1321⟩,⟨bk45.1.2.2.1.1,(zp false [6,18,24] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u88 Z398 88),(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1529,(zp false [3,20] [46] 0 1 (by decide)),Z1529,Z1529⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1869,(zp false [18,63] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨(R Z2757 u22 22),(zp false [24,30,39] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u88 Z1135 88),(R (R (zp true [21,22,62] [] 0 0 (by decide)) u22 22) u87 87),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z277,(zp true [7,14,59] [] 0 0 (by decide)),Z277,Z277⟩,⟨Z1351,(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1351,Z1351⟩,⟨bk109.2.1.2.1.1,(zp false [6,29,63] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z480,(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z480,Z480⟩,⟨Z1587,(zp false [5,20] [46] 0 1 (by decide)),Z1587,Z1587⟩,⟨bk49.2.1.1.2.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨bk45.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2792,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z2792,Z2792⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1169 u24 24),(R (R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z328,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z328,Z328⟩,⟨Z1386,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1386,Z1386⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,24,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z512,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z512,Z512⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,20] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2648,(zp false [18,30,39] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 20 2 (by decide))⟩,⟨⟨Z907,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u84 84),Z907,Z907⟩,⟨Z1972,(zp false [29,33] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨Z2843,(zp false [29,30,63] [] 0 0 (by decide)),Z2843,Z2843⟩,(zb 51 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 59 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2046,(zp false [39,51] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2949,(zp false [30,57,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z185,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z185,Z185⟩,⟨Z1309,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1309,Z1309⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,29,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨Z366,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z366,Z366⟩,⟨(R Z1435 u32 32),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨Z606,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z606,Z606⟩,⟨bk43.1.1.2.2.1.2,(zp false [17,39] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 62 1 (by decide)),Z35,Z35⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u120 120),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z2075 u48 48),(zp false [3,9,30] [] 0 0 (by decide)),(R Z2075 u48 48),(R Z2075 u48 48)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,11,25] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1325,(zp true [25,26,59] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,18,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1542 u32 32),(zp false [3,30] [46] 0 1 (by decide)),(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u22 22) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1879,(zp false [20,29] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2769,(zp false [24,51,53] [] 0 0 (by decide)),Z2769,Z2769⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1141,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u120 120),Z1141,Z1141⟩,⟨Z2175,(zp false [3,29,33] [] 0 0 (by decide)),Z2175,Z2175⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z292,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z292,Z292⟩,⟨(R Z1355 u92 92),(zp true [26,37,61] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z488,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z488,Z488⟩,⟨Z1591,(zp false [5,29] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u93 93) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk109.1.1.2.2.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2807,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u48 48) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R (R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u48 48) u112 112) u120 120),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z335,(zp true [7,35,37] [] 0 0 (by decide)),Z335,Z335⟩,⟨(R Z1407 u92 92),(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2662,(zp false [18,30,63] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 22 3 (by decide))⟩,⟨⟨Z929,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z929,Z929⟩,⟨Z1984,(zp false [29,53] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨Z2851,(zp false [29,33,63] [] 0 0 (by decide)),Z2851,Z2851⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 59 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z993,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z2050,(zp false [51,54] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2962,(zp false [39,54,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z193 u84 84),(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1313,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u87 87) u120 120),Z1313,Z1313⟩,⟨bk43.2.2.1.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u88 Z382 88),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1468,(R (R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1468,Z1468⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,63] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 62 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u88 Z1122 88),(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2088,(zp false [3,18,29] [] 0 0 (by decide)),Z2088,Z2088⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z262,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z262,Z262⟩,⟨Z1332,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1332,Z1332⟩,⟨bk109.2.1.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u96 Z1560 96),(zp false [3,53] [46] 0 1 (by decide)),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1883,(zp false [20,33] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2779,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z2779,Z2779⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [19,22] [16] 1 0 (by decide)) u84 84) u87 87),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1161,(R (R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u48 48) u93 93) u112 112),Z1161,Z1161⟩,⟨Z2202,(zp false [3,29,54] [] 0 0 (by decide)),Z2202,Z2202⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z298 u78 78),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1361,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1361,Z1361⟩,⟨bk109.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z500,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨(R u96 Z1608 96),(zp false [5,51] [46] 0 1 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1955,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1955,Z1955⟩,⟨(R Z2834 u120 120),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),Z160,Z160⟩,⟨Z1275,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u120 120),Z1275,Z1275⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨(R Z349 u87 87),(zp true [7,37,38] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1411 u92 92),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk113.1.1.1.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1755,(zp false [6,57] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [20,24,29] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(zb 25 4 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u93 93),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1991,(zp false [29,57] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨Z2861,(zp false [29,39,63] [] 0 0 (by decide)),Z2861,Z2861⟩,(zb 53 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 61 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1003,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1003,Z1003⟩,⟨Z2056,(zp false [54,63] [46] 0 1 (by decide)),Z2056,Z2056⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112) u120 120),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1317,(R (R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u87 87) u112 112) u120 120),Z1317,Z1317⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,54,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u88 Z389 88),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1490,(zp false [20] [40,46] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1853,(zp false [18,29] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2736,(zp false [24,29,51] [] 0 0 (by decide)),Z2736,Z2736⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1128,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u22 22) u87 87),Z1128,Z1128⟩,⟨Z2102,(zp false [3,20,39] [] 0 0 (by decide)),Z2102,Z2102⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R Z271 u22 22),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1341,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1341,Z1341⟩,⟨bk109.1.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨Z471,(R (zp true [11,25,55] [] 0 0 (by decide)) u120 120),Z471,Z471⟩,⟨Z1583,(zp false [5,9] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨Z2575,(zp false [18,20,30] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1887,(zp false [20,53] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2783 u120 120),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1165,(R (R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1165,Z1165⟩,⟨Z2206,(zp false [3,33,39] [] 0 0 (by decide)),Z2206,Z2206⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z309,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z309,Z309⟩,⟨Z1381,(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1381,Z1381⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,20,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 Z1655 96),(zp false [5,63] [46] 0 1 (by decide)),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2635,(zp false [18,29,53] [] 0 0 (by decide)),Z2635,Z2635⟩,(zb 18 5 (by decide))⟩,⟨⟨Z883,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z883,Z883⟩,⟨Z1962,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z1962,Z1962⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z164,Z164⟩,⟨Z1284,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1284,Z1284⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,18,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨Z353,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z353,Z353⟩,⟨Z1421,(R (R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1421,Z1421⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R u96 (zu 63 1 [62,61,31] (by decide)) 96)⟩,⟨⟨Z559,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z559,Z559⟩,⟨Z1772,(zp false [17,18] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,29,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 26 5 (by decide))⟩,⟨⟨Z945,(R (zp true [19,25,61] [] 0 0 (by decide)) u84 84),Z945,Z945⟩,⟨Z1995,(zp false [30,51] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R Z2865 u24 24),(zp false [29,51,63] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩,(zb 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 57 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z982,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z982,Z982⟩,⟨Z2032,(zp false [30,63] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.2.2.2.2,(zp false [30,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z176,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),Z176,Z176⟩,⟨(R Z1306 u93 93),(R (R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87) u93 93) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2241 107),(zp false [5,24,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z360,(R (zp true [7,55,62] [] 0 0 (by decide)) u120 120),Z360,Z360⟩,⟨Z1429,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1429,Z1429⟩,⟨bk113.1.2.1.1.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z579,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u78 78) u120 120),Z579,Z579⟩,⟨Z1782,(zp false [17,29] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.1.2.1,(zp false [20,29,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 61 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1065 u22 22),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2068,(zp false [3,6,39] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1322,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u87 87) u120 120),Z1322,Z1322⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1538,(zp false [3,24] [46] 0 1 (by decide)),Z1538,Z1538⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 5 3 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1873,(zp false [20,24] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2758 u22 22),(zp false [24,30,53] [] 0 0 (by decide)),(R Z2758 u22 22),(R Z2758 u22 22)⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u88 Z1136 88),(R (zp true [21,25,35] [] 0 0 (by decide)) u22 22),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨Z283,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z283,Z283⟩,⟨Z1352,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1352,Z1352⟩,⟨(R u109 Z2328 109),(zp false [6,39,63] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z483,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z483,Z483⟩,⟨Z1588,(zp false [5,24] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨bk49.2.1.1.1.1,(zp false [18,24,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1913,(zp false [20,63] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨Z2795,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1170 u24 24),(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,39,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨Z330,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z330,Z330⟩,⟨Z1397,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1397,Z1397⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,24,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2650,(zp false [18,30,51] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 20 3 (by decide))⟩,⟨⟨(R Z908 u22 22),(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1980,(zp false [29,39] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨Z2845,(zp false [29,33,39] [] 0 0 (by decide)),Z2845,Z2845⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 59 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z988 u87 87),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2047,(zp false [39,63] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2952,(zp false [39,51,54] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R Z188 u84 84),(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1310,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1310,Z1310⟩,⟨bk43.2.1.2.1.1,(zp false [5,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z368 16),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1436 u32 32),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk113.1.1.1.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [13,38,55] [] 0 0 (by decide)) u78 78) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨bk43.1.1.2.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 62 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1091 u87 87),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2076,(zp false [3,9,39] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1326,(zp true [25,26,61] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk109.1.2.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 61 0 [63,45,29] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1545 u22 22) u32 32),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 6 5 (by decide))⟩,⟨⟨Z688,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z688,Z688⟩,⟨Z1880,(zp false [20,29] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨Z2770,(zp false [24,51,63] [] 0 0 (by decide)),Z2770,Z2770⟩,(zb 35 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1146,(R (zp true [21,25,59] [] 0 0 (by decide)) u22 22),Z1146,Z1146⟩,⟨Z2177,(zp false [3,29,39] [] 0 0 (by decide)),Z2177,Z2177⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z294 u78 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1356 u92 92),(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z489,(R (R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z489,Z489⟩,⟨Z1592,(zp false [5,30] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1943,(zp false [24,53] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2810,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z2810,Z2810⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87) u112 112),Z141,Z141⟩,⟨Z1254,(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1254,Z1254⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,9,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 59 0 [57,43,27] (by decide))⟩,⟨⟨Z341,(zp true [7,35,38] [] 0 0 (by decide)),Z341,Z341⟩,⟨(R Z1408 u92 92),(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1731,(zp false [6,51] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨Z2668,(zp false [18,51,63] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z930 u84 84),(R (R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u84 84) u87 87) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1985,(zp false [29,53] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨Z2852,(zp false [29,39,51] [] 0 0 (by decide)),Z2852,Z2852⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z997,(R (R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z997,Z997⟩,⟨Z2052,(zp false [53,54] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2963,(zp false [51,53,63] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z194,(R (R (zp true [41,47] [32] 0 0 (by decide)) u48 48) u112 112),Z194,Z194⟩,⟨Z1314,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1314,Z1314⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,29,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z383,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z383,Z383⟩,⟨Z1471,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),Z1471,Z1471⟩,⟨bk49.1.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨bk107.1.1.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [7,47] [16] 0 0 (by decide)) u48 48) u112 112),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u88 Z1123 88),(R (R (zp true [21,22,26] [] 0 0 (by decide)) u22 22) u87 87),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [3,18,30] [] 0 0 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z268 u22 22),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1338,(zp true [25,37,61] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1563,(zp false [3,54] [46] 0 1 (by decide)),Z1563,Z1563⟩,⟨bk113.2.1.1.1.1,(zp false [17,30,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z750,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z750,Z750⟩,⟨Z1884,(zp false [20,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2780,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z2780,Z2780⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),Z87,Z87⟩,⟨Z1162,(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u22 22) u93 93) u120 120),Z1162,Z1162⟩,⟨Z2203,(zp false [3,29,63] [] 0 0 (by decide)),Z2203,Z2203⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R Z299 u78 78),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1362,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1362,Z1362⟩,⟨bk109.2.1.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z501,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z501,Z501⟩,⟨Z1617,(zp false [5,53] [46] 0 1 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1956,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1956,Z1956⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),Z161,Z161⟩,⟨Z1276,(R (zp true [21,59,62] [] 0 0 (by decide)) u22 22),Z1276,Z1276⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1415,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1415,Z1415⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 63 0 [62,59,55] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1756,(zp false [6,63] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨(R (R Z2679 u84 84) u120 120),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,(zb 26 1 (by decide))⟩,⟨⟨Z934,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z934,Z934⟩,⟨Z1992,(zp false [29,63] [40] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R Z2862 u24 24),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2862 u24 24),(R Z2862 u24 24)⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 7 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1004,(R (R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1004,Z1004⟩,⟨Z2059,(zp false [57,63] [46] 0 1 (by decide)),Z2059,Z2059⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1318,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1318,Z1318⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u88 Z391 88),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1519,(zp false [3,5] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1856,(zp false [18,30] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2745,(zp false [24,29,54] [] 0 0 (by decide)),Z2745,Z2745⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u88 Z1132 88),(R (R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u48 48) u87 87) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R Z272 u22 22),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1342,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1342,Z1342⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z472,(zp true [11,25,59] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1584,(zp false [5,17] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u87 87) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1888,(zp false [20,53] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R Z2784 u120 120),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u84 84) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1166,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u22 22) u120 120),Z1166,Z1166⟩,⟨bk43.2.1.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z310,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z310,Z310⟩,⟨Z1382,(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1382,Z1382⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 (R u88 Z1660 88) 96),(zp false [6,17] [46] 0 1 (by decide)),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨Z2645,(zp false [18,29,54] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 19 3 (by decide))⟩,⟨⟨(R Z904 u22 22),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1967,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),Z1967,Z1967⟩,⟨(R Z2839 u87 87),(zp false [29,30,39] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(zb 50 3 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z165,Z165⟩,⟨(R Z1301 u93 93),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨Z354,(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z354,Z354⟩,⟨Z1422,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1422,Z1422⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,30,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R u96 (zu 63 1 [62,59,31] (by decide)) 96)⟩,⟨⟨Z565,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1775,(zp false [17,20] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.2.1.1.1,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 27 1 (by decide))⟩,⟨⟨Z957,(R (zp true [19,25,62] [] 0 0 (by decide)) u84 84),Z957,Z957⟩,⟨Z2006,(zp false [30,51] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R Z2866 u24 24),(zp false [29,53,54] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩,(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 57 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z983 u84 84) u87 87),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2043,(zp false [30,63] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2942,(zp false [30,51,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z178,(R (zp true [28,61] [16] 1 0 (by decide)) u93 93),Z178,Z178⟩,⟨Z1307,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Z1307,Z1307⟩,⟨Z2242,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2242,Z2242⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1433,(R (R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1433,Z1433⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u16 Z582 16),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1784,(zp false [17,30] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,51,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1067 u22 22),(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2073 u48 48),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R Z2073 u48 48),(R Z2073 u48 48)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1323,(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),Z1323,Z1323⟩,⟨(R u45 Z2312 45),(zp false [6,18,30] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1540 u22 22) u32 32),(zp false [3,29] [40] 1 0 (by decide)),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨bk113.1.2.2.1.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R u16 Z682 16),(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1875,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1875,Z1875⟩,⟨(R Z2759 u22 22),(zp false [24,30,54] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u88 Z1137 88),(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2155,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z286,(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),Z286,Z286⟩,⟨Z1353,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1353,Z1353⟩,⟨bk45.2.1.2.2.1,(zp false [6,51,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z484,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z484,Z484⟩,⟨Z1589,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1589,Z1589⟩,⟨Z2600,(zp false [18,24,63] [] 0 0 (by decide)),Z2600,Z2600⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [14,26,62] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨bk109.1.1.2.1.1,(zp false [20,63] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2796,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (R (zp true [21,47] [16] 0 0 (by decide)) u22 22) u48 48) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1173 u24 24),(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u43 Z2225 43),(zp false [3,51,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z331,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z331,Z331⟩,⟨Z1398,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1398,Z1398⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,29] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2651,(zp false [18,30,53] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 20 4 (by decide))⟩,⟨⟨Z926,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z926,Z926⟩,⟨Z1981,(zp false [29,39] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2846,(zp false [29,33,51] [] 0 0 (by decide)),Z2846,Z2846⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 59 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z991,(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z991,Z991⟩,⟨Z2048,(zp false [51,53] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2958,(zp false [39,51,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1311,(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),Z1311,Z1311⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z371 16),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1439 u32 32),(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112) u120 120),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u113 Z2521 113),(zp false [17,24,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 62 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z1093 u93 93),(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2079,(zp false [3,17,29] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨Z244,(zp true [7,11,59] [] 0 0 (by decide)),Z244,Z244⟩,⟨Z1327,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1327,Z1327⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u96 Z1556 96),(zp false [3,39] [46] 0 1 (by decide)),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z696,(R (R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z696,Z696⟩,⟨Z1881,(zp false [20,30] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨Z2777,(zp false [24,57,63] [] 0 0 (by decide)),Z2777,Z2777⟩,(zb 36 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1159,(R (R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1159,Z1159⟩,⟨Z2178,(zp false [3,29,51] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z295 u78 78),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1359 u92 92),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.2.1.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z495,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z495,Z495⟩,⟨(R u96 Z1604 96),(zp false [5,30] [46] 0 1 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1946,(zp false [24,63] [46] 0 1 (by decide)),Z1946,Z1946⟩,⟨Z2827,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87) u112 112),Z158,Z158⟩,⟨Z1255,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1255,Z1255⟩,⟨bk107.2.1.1.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨Z344,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z344,Z344⟩,⟨(R Z1409 u92 92),(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1742,(zp false [6,53] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨(R Z2675 u120 120),(zp false [18,54,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 24 2 (by decide))⟩,⟨⟨(R Z931 u84 84),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1988,(zp false [29,54] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨Z2854,(zp false [29,39,53] [] 0 0 (by decide)),Z2854,Z2854⟩,(zb 53 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z998,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u84 84) u120 120),Z998,Z998⟩,⟨Z2053,(zp false [53,57] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2965,(zp false [51,54,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1315,(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1315,Z1315⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,39,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u88 Z385 88),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1477,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1477,Z1477⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1837,(zp false [18,20] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2731,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u88 Z1124 88),(R (R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u87 87) u93 93),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [3,18,39] [] 0 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z269,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z269,Z269⟩,⟨Z1339,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1339,Z1339⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z455,(zp true [11,25,26] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R (R Z1570 u78 78) u93 93),(zp false [3,63] [46] 0 1 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 13 3 (by decide))⟩,⟨⟨Z764,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z764,Z764⟩,⟨Z1885,(zp false [20,51] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R Z2781 u120 120),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [19,25] [32] 0 1 (by decide)) u84 84),Z88,Z88⟩,⟨Z1163,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u93 93),Z1163,Z1163⟩,⟨Z2204,(zp false [3,30,39] [] 0 0 (by decide)),Z2204,Z2204⟩,bk107.2.2.2.1.1⟩,⟨⟨Z300,(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z300,Z300⟩,⟨Z1365,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1365,Z1365⟩,⟨bk109.2.1.2.1.2,(zp false [9,18,30] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z505,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),Z505,Z505⟩,⟨(R (R Z1624 u87 87) u93 93),(zp false [5,54] [46] 0 1 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1959,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z1959,Z1959⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z162,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),Z162,Z162⟩,⟨Z1278,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),Z1278,Z1278⟩,⟨bk107.1.2.2.1.1,(zp false [5,18,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R Z351 u87 87),(R (zp true [7,37,55] [] 0 0 (by decide)) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1416,(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),Z1416,Z1416⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1768,(zp false [9,20] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨(R (R Z2680 u84 84) u120 120),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,(zb 26 2 (by decide))⟩,⟨⟨Z936,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u120 120),Z936,Z936⟩,⟨Z1993,(zp false [29,63] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R Z2863 u24 24),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2863 u24 24),(R Z2863 u24 24)⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 61 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1005,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1005,Z1005⟩,⟨Z2061,(zp false [3,5,29] [] 0 0 (by decide)),Z2061,Z2061⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1319,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1319,Z1319⟩,⟨bk107.2.2.1.1.1,(zp false [6,17,63] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk109.2.2.2.1.1⟩,⟨⟨Z392,(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z392,Z392⟩,⟨Z1525,(zp false [3,6] [46] 0 1 (by decide)),Z1525,Z1525⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1862,(zp false [18,53] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2748,(zp false [24,29,57] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u88 Z1133 88),(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u22 22) u87 87) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R Z273 u22 22),(zp true [7,14,26] [] 0 0 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1343,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1343,Z1343⟩,⟨bk109.1.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨Z475,(zp true [11,26,41] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1585,(zp false [5,18] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R Z774 u80 80),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1889,(zp false [20,54] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2786 u120 120),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(zb 39 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u84 84) u112 112),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1167,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Z1167,Z1167⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z320,(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z320,Z320⟩,⟨Z1383,(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1383,Z1383⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,24,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u84 84) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 (R u88 Z1666 88) 96),(zp false [6,18] [46] 0 1 (by decide)),(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨Z2646,(zp false [18,29,57] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 20 0 (by decide))⟩,⟨⟨(R Z905 u22 22),(R (R (zp true [19,21,37] [] 0 0 (by decide)) u22 22) u84 84),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1969,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z1969,Z1969⟩,⟨Z2841,(zp false [29,30,54] [] 0 0 (by decide)),Z2841,Z2841⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z166,(zp true [26,61] [16] 1 0 (by decide)),Z166,Z166⟩,⟨(R Z1302 u93 93),(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,20,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1423,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1423,Z1423⟩,⟨bk113.1.1.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R u96 (zu 63 1 [61,59,31] (by decide)) 96)⟩,⟨⟨Z573,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),Z573,Z573⟩,⟨Z1779,(zp false [17,20] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 27 2 (by decide))⟩,⟨⟨Z958,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),Z958,Z958⟩,⟨Z2017,(zp false [30,53] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.2.1.1,(zp false [29,53,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(zb 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u84 84) u93 93) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2044,(zp false [33,53] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2946,(zp false [30,51,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z182,(R (zp true [28,61] [32] 0 1 (by decide)) u93 93),Z182,Z182⟩,⟨Z1308,(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1308,Z1308⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1434 u32 32),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z593,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,33] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 6 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u120 120),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2074 u48 48),(zp false [3,9,29] [] 0 0 (by decide)),(R Z2074 u48 48),(R Z2074 u48 48)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1324,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1324,Z1324⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,18,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨bk1.2.2.2.1.2.1,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u22 22) u120 120),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R (R Z1541 u22 22) u32 32),(zp false [3,29] [46] 0 1 (by decide)),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨(R u16 Z683 16),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1876,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1876,Z1876⟩,⟨Z2768,(zp false [24,30,63] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1140,(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1140,Z1140⟩,⟨Z2169,(zp false [3,29,30] [] 0 0 (by decide)),Z2169,Z2169⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z289,(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),Z289,Z289⟩,⟨(R Z1354 u92 92),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,54,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z485,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z485,Z485⟩,⟨Z1590,(zp false [5,29] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2797,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (R (zp true [21,47] [16] 1 0 (by decide)) u22 22) u48 48) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u96 (R u88 Z1241 88) 96),(R (R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨Z333,(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z333,Z333⟩,⟨Z1401,(zp true [35,37,38] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u48 48) u78 78) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,29] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2652,(zp false [18,30,57] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 20 5 (by decide))⟩,⟨⟨Z927,(R (R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87) u93 93),Z927,Z927⟩,⟨Z1982,(zp false [29,51] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2848,(zp false [29,33,53] [] 0 0 (by decide)),Z2848,Z2848⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 8 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z992,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z992,Z992⟩,⟨Z2049,(zp false [51,54] [40] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2959,(zp false [39,53,63] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R Z192 u84 84),(R (R (zp true [41,47] [16] 0 0 (by decide)) u48 48) u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1312,(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1312,Z1312⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z380,(zp true [11,14,26] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1467,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1467,Z1467⟩,⟨Z2522,(zp false [17,24,39] [] 0 0 (by decide)),Z2522,Z2522⟩,(m.conC 4 (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 62 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2082,(zp false [3,17,30] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z247,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1330,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1330,Z1330⟩,⟨bk109.1.2.2.1.2,(zp false [6,24,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u96 Z1558 96),(zp false [3,51] [46] 0 1 (by decide)),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨bk113.1.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z724,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z724,Z724⟩,⟨Z1882,(zp false [20,30] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2778,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z2778,Z2778⟩,(zb 36 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1160,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u22 22) u93 93),Z1160,Z1160⟩,⟨Z2201,(zp false [3,29,53] [] 0 0 (by decide)),Z2201,Z2201⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u84 84) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1360,(R (R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1360,Z1360⟩,⟨bk45.2.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z499,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z499,Z499⟩,⟨(R u96 Z1605 96),(zp false [5,33] [46] 0 1 (by decide)),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1950,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1950,Z1950⟩,⟨Z2830,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [22,55] [16] 1 0 (by decide)) u87 87) u120 120),Z159,Z159⟩,⟨Z1267,(R (R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1267,Z1267⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R Z347 u87 87),(R (zp true [7,35,55] [] 0 0 (by decide)) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1410 u92 92),(R (R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2505 49),(zp false [9,29,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1754,(zp false [6,54] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨(R (R Z2676 u84 84) u120 120),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,(zb 25 2 (by decide))⟩,⟨⟨(R Z932 u84 84),(R (zp true [19,25,26] [] 0 0 (by decide)) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1990,(zp false [29,54] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2857,(zp false [29,39,54] [] 0 0 (by decide)),Z2857,Z2857⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 61 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z999,(R (R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z999,Z999⟩,⟨Z2055,(zp false [53,63] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨Z2968,(zp false [51,57,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112) u120 120),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1316,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1316,Z1316⟩,⟨bk107.2.1.2.1.1,(zp false [5,39,63] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z386,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z386,Z386⟩,⟨Z1489,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1489,Z1489⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z618,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z618,Z618⟩,⟨Z1850,(zp false [18,29] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2734,(zp false [24,29,30] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u48 48) u112 112),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u88 Z1125 88),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u22 22) u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [3,20,29] [] 0 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R Z270 u22 22),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1340,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1340,Z1340⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z459,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z459,Z459⟩,⟨Z1572,(zp false [5,6] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨Z767,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z767,Z767⟩,⟨Z1886,(zp false [20,51] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨(R Z2782 u120 120),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1164,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),Z1164,Z1164⟩,⟨Z2205,(zp false [3,30,51] [] 0 0 (by decide)),Z2205,Z2205⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z308,(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),Z308,Z308⟩,⟨Z1371,(zp true [26,59,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,18,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 (R u88 Z1653 88) 96),(zp false [5,57] [46] 0 1 (by decide)),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨Z2628,(zp false [18,29,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 18 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1961,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z1961,Z1961⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z163,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z163,Z163⟩,⟨Z1283,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u93 93),Z1283,Z1283⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,18,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R Z352 u87 87),(R (zp true [7,38,55] [] 0 0 (by decide)) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1417,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1417,Z1417⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1771,(zp false [9,53] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨Z2681,(zp false [20,29,30] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 26 4 (by decide))⟩,⟨⟨Z941,(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),Z941,Z941⟩,⟨Z1994,(zp false [29,63] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨(R Z2864 u24 24),(zp false [29,51,57] [] 0 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩,(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 61 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1009,(R (R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u84 84) u112 112) u120 120),Z1009,Z1009⟩,⟨Z2062,(zp false [3,5,39] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1320,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1320,Z1320⟩,⟨bk45.2.1.1.1.1,(zp false [6,18,20] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u88 Z395 88),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1526,(zp false [3,20] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1863,(zp false [18,54] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨(R Z2756 u22 22),(zp false [24,29,63] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u88 Z1134 88),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u87 87),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z276,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z276,Z276⟩,⟨Z1350,(R (zp true [25,55,59] [] 0 0 (by decide)) u120 120),Z1350,Z1350⟩,⟨bk109.1.2.1.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z478,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z478,Z478⟩,⟨Z1586,(zp false [5,20] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1890,(zp false [20,54] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2787,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1168,(R (R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1168,Z1168⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z323,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u87 87) u120 120),Z323,Z323⟩,⟨Z1385,(R (R (R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u93 93) u112 112) u120 120),Z1385,Z1385⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,24,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(zp false [6,20] [40] 1 0 (by decide)),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨Z2647,(zp false [18,29,63] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 20 1 (by decide))⟩,⟨⟨(R Z906 u22 22),(R (R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u48 48) u84 84) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1970,(zp false [29,30] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨Z2842,(zp false [29,30,57] [] 0 0 (by decide)),Z2842,Z2842⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [26,61] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1304,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1304,Z1304⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨Z357,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z357,Z357⟩,⟨Z1427,(R (R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1427,Z1427⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u120 120)⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1780,(zp false [17,24] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk49.2.2.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨Z959,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z959,Z959⟩,⟨Z2020,(zp false [30,54] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,54,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zb 57 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
