import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s32155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055772) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 950362886877184042) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 7674584206371291693076) (lf 16712130791) (lf 16712130791))) (node (node (lf 900803497552822404) (lf 1135023667417153620) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339772813353) (lf 116554675683368) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1153044114113036368) (lf 1728667) (lf 1728667)) (node (lf 9445872510601273245884) (lf 9002812838871671652388) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 810731505810817156) (lf 9150404799263056248856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630403) (lf 1144024264971386952) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1062924286098341896) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 9002812842170206535722) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 954862082686615580) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 1044957718492545036) (lf 59928551661581) (lf 59928551661581)) (node (lf 110621361574202983892762670) (lf 801717703244398604) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3342697) (lf 1071984262045827128) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 954870333990141982) (lf 1335443) (lf 1335443)) (node (lf 31339638579221) (lf 9150485867354883948574) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 116010422566962) (lf 1777863) (lf 1777863)) (node (lf 113643491687329514818043960) (lf 8707664924895688933396) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5167489035) (lf 918817891967795224) (lf 5167489035) (lf 5167489035)) (node (lf 12819341467) (lf 113256140750894) (lf 12819341467) (lf 12819341467)) (node (lf 14832804045) (lf 6051162634893771505672) (lf 14832804045) (lf 14832804045)) (node (lf 8658083965) (lf 9445579732637779984420) (lf 8658083965) (lf 8658083965))) (node (node (lf 10671546503) (lf 9150512885654113337368) (lf 10671546503) (lf 10671546503)) (node (lf 7822338331541218279556) (lf 1135043453861691488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 9445588743135569625130) (lf 3277107) (lf 3277107))) (node (node (lf 88859811120685952419553314) (lf 1117002666804314140) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8117504253868195217548) (lf 1062965520066510862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8657903697) (lf 9002857861673805905932) (lf 8657903697) (lf 8657903697)) (node (lf 3424633) (lf 8781587031169715273788) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 107214597963822) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299797) (lf 9371900839435329765406) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901717) (lf 129757338239032) (lf 8120901717) (lf 8120901717)) (node (lf 2072827) (lf 8707800032884510294036) (lf 2072827) (lf 2072827))) (node (node (lf 927828394254614662) (lf 9150296712871999160344) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1126003272882405530) (lf 9150485879449511854132) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 106994141370981130044981282) (lf 7674512142180183867400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 9445804912619148918820) (lf 3252619) (lf 3252619))) (node (node (lf 118757524684936) (lf 819741997224149020) (lf 118757524684936) (lf 118757524684936)) (node (lf 44535120437257) (lf 122604673761288) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 6567707499954620760076) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 8560136024794692288562) (lf 3260741) (lf 3260741))) (node (node (lf 31338833158153) (lf 1144030862041055260) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125265038) (lf 1004400584444756004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528305913909) (lf 9445831921022773657612) (lf 66528305913909) (lf 66528305913909)) (node (lf 3441023) (lf 9445804926912800079934) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13356032135) (lf 918844288233209928) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 98962489376808) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 1153024867290472508) (lf 1007709) (lf 1007709)) (node (lf 141304224768245) (lf 8707610890496253411364) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 7748434236364146507923) (lf 927825091356901400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216607263) (lf 9298077847537477845046) (lf 69823216607263) (lf 69823216607263)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 8781496947082539794470) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 6442778652) (lf 1302559) (lf 1302559)) (node (lf 8560226109437932765320) (lf 950340894631034892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1024109) (lf 8781388846397831544844) (lf 1024109) (lf 1024109)) (node (lf 3424599) (lf 1071960072789655608) (lf 3424599) (lf 3424599))) (node (node (lf 7315365925) (lf 1134993975837786142) (lf 7315365925) (lf 7315365925)) (node (lf 14027432137) (lf 1153044111160246308) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 846754799298215950) (lf 136905641074869) (lf 136905641074869)) (node (lf 1144021517937393688) (lf 9445804950002544263272) (lf 1144021517937393688) (lf 1144021517937393688))))) (node (node (node (node (lf 1106053) (lf 89620801191966) (lf 1106053) (lf 1106053)) (node (lf 11289920813158069854242) (lf 9371756724247253647390) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8117540287063797563540) (lf 950367284923760682) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 9445471637450629873684) (lf 17114783975) (lf 17114783975))) (node (node (lf 2885804043) (lf 138551552344160) (lf 2885804043) (lf 2885804043)) (node (lf 66524279136297) (lf 139646433230888) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956932425629850) (lf 1099005866588143720) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186097745982) (lf 936838887815708708) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 954862087049461892) (lf 7600959361861928157208) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681079912863791333380) (lf 1135019264605683788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7674692286165279014920) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1044928579018096682) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 1144013269854748700) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 1071979316256817164) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654017663182) (lf 855760899175546892) (lf 139654017663182) (lf 139654017663182)) (node (lf 3408241) (lf 1153051255569743928) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 1134996726899245086) (lf 872488965) (lf 872488965)) (node (lf 64325524299827) (lf 918821191845249054) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023635) (lf 1044951123972915250) (lf 2023635) (lf 2023635)) (node (lf 9445854497302812360920) (lf 855765297222058004) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13758472325) (lf 1116976278524887064) (lf 13758472325) (lf 13758472325)) (node (lf 12684976283) (lf 1135023662652096558) (lf 12684976283) (lf 12684976283)) (node (lf 794719) (lf 6936606350433440595976) (lf 794719) (lf 794719)) (node (lf 8658083937) (lf 9002866882067200196644) (lf 8658083937) (lf 8658083937))) (node (node (lf 13745439023113) (lf 9150539907251877609496) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 950336496316022792) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 8707908112678497615880) (lf 8121032777) (lf 8121032777)) (node (lf 3424567) (lf 8707908131370195288106) (lf 3424567) (lf 3424567))) (node (node (lf 127005875298439) (lf 954875276826345500) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854109071898083468) (lf 1004392886789505044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657395038999347280) (lf 8781505939988143390732) (lf 1657395038999347280) (lf 1657395038999347280)) (node (lf 3187075) (lf 9003056046445689634876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 139651063988270) (lf 11074183301) (lf 11074183301)) (node (lf 134702859460787) (lf 9298275992726942973982) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288921) (lf 1004407183125233724) (lf 6510288921) (lf 6510288921)) (node (lf 2056435) (lf 8781713109969049321492) (lf 2056435) (lf 2056435))) (node (node (lf 14026924169) (lf 810731499300388888) (lf 14026924169) (lf 14026924169)) (node (lf 8389107765) (lf 954862083492184116) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 6272631650169745866760) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8560054953404329705510) (lf 3350935) (lf 3350935))) (node (node (lf 10671579275) (lf 954849988058529820) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877828) (lf 950367282642059272) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 8781316788803793485836) (lf 16846266603) (lf 16846266603)) (node (lf 3375437) (lf 9445579740334361378866) (lf 3375437) (lf 3375437))) (node (node (lf 1400875) (lf 1135043453861691420) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1004406082002976804) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434528969722038816768052) (lf 738668407972724750) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 107212584484888) (lf 9445795923012080205892) (lf 107212584484888) (lf 107212584484888)))) (node (node (node (lf 9740061028098481635332) (lf 109964249792584) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339772698647) (lf 1116992771199516712) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 1071979319612260414) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 765702100364902436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46732801155093) (lf 1134990677302951960) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 1135007169977778230) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 6936741458422261956616) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 8707718977986822127654) (lf 3178773) (lf 3178773))) (node (node (lf 999886538786652302) (lf 98959536537628) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663051) (lf 950350790235832332) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 8560036924712169029644) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375457) (lf 1062953972912341048) (lf 3375457) (lf 3375457))) (node (node (lf 34637770743847) (lf 900806791724908574) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728707) (lf 950362886608748582) (lf 1728707) (lf 1728707)) (node (lf 134705544077493) (lf 8560136005003482988558) (lf 134705544077493) (lf 134705544077493)) (node (lf 13086556188) (lf 9445831974898843418734) (lf 13086556188) (lf 13086556188))))) (node (node (node (node (lf 1597573) (lf 810737553727979550) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 7822239229252087496734) (lf 12148170899) (lf 12148170899)) (node (lf 778329) (lf 1044957720505810986) (lf 778329) (lf 778329)) (node (lf 2039929) (lf 6567806583544469602324) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 1144050657881211000) (lf 13624254603) (lf 13624254603)) (node (lf 66524279119897) (lf 927840484519739438) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402717) (lf 1099008065611399276) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388927) (lf 1098968476816965668) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3691192343) (lf 7600977376260437671960) (lf 3691192343) (lf 3691192343)) (node (lf 125907840344261) (lf 1144027563506270286) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 9445579717244617195528) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 7010609518202224869418) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414891845003001860) (lf 100062001020956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323589) (lf 1004392886386851854) (lf 130306155323589) (lf 130306155323589)) (node (lf 8657952877) (lf 1098955282677432332) (lf 8657952877) (lf 8657952877)) (node (lf 3178869) (lf 8707718990081450033212) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2483134469) (lf 1144001175226966046) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286629) (lf 7822347315643144585246) (lf 33538930286629) (lf 33538930286629)) (node (lf 1826967) (lf 1153044112099770418) (lf 1826967) (lf 1826967)) (node (lf 1153058410315186392) (lf 7010609506107596963860) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 9961448981879698046982) (lf 711652307095502872) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12819194011) (lf 1135043453861691438) (lf 12819194011) (lf 12819194011)) (node (lf 1827023) (lf 9445363544462503018504) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 8707800041680603316260) (lf 8658034785) (lf 8658034785))) (node (node (lf 3825410057) (lf 1134990677303361560) (lf 3825410057) (lf 3825410057)) (node (lf 13490512007) (lf 950349690455752712) (lf 13490512007) (lf 13490512007)) (node (lf 108807751456828358694338600) (lf 9445804897225986129928) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309881) (lf 9445804915917683802154) (lf 3309881) (lf 3309881))) (node (node (lf 1035927981061849222) (lf 954876376337989660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100948774286038799349235726) (lf 950362885400789012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 9445669791436188024844) (lf 16577896691) (lf 16577896691)) (node (lf 3416479) (lf 9445795918614033694780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 107214464090164) (lf 1105927) (lf 1105927)) (node (lf 103915996881045) (lf 112155286683688) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 1044957721713770556) (lf 14564368585) (lf 14564368585)) (node (lf 70926889558077) (lf 9445831925420820168724) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1712265) (lf 954846689523728408) (lf 1712265) (lf 1712265)) (node (lf 1548469) (lf 1144013269855109172) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 7674584199774221926408) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1062940778772758566) (lf 3178761) (lf 3178761))) (node (node (lf 1946378253) (lf 1144001175226662940) (lf 1946378253) (lf 1946378253)) (node (lf 128106595147913) (lf 1044951121154342920) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 6272631652368769122316) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 9003074055346641010738) (lf 3457359) (lf 3457359))) (node (node (lf 128654337392778) (lf 810734797835272222) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223439) (lf 1044951123033391140) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320661) (lf 9445471634152094990350) (lf 136905641320661) (lf 136905641320661)) (node (lf 900827138058944536) (lf 8781695128555888640080) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 9740205152083657170950) (lf 112163273048140) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 93696104730989123407757334) (lf 109957605818408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 1044951125180874820) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 8560054952304818077732) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840616371656237060) (lf 810731502253277208) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 17114325175) (lf 918844281589432392) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 8560054936911655288840) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 8707800042780114944038) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140077751713934) (lf 116553870065692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758980235) (lf 116007872430092) (lf 13758980235) (lf 13758980235)) (node (lf 138554371817676) (lf 765688906225369100) (lf 138554371817676) (lf 138554371817676)) (node (lf 3490145) (lf 1044942872669356088) (lf 3490145) (lf 3490145))) (node (node (lf 61027123585067) (lf 86867861422110) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327135043605) (lf 1044957720237375526) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150688575524852891828) (lf 9003056021156922195982) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 107214597963804)))) (node (node (node (node (lf 1597575) (lf 900827138461597726) (lf 1597575) (lf 1597575)) (node (lf 8929043885775664726162) (lf 9371765731446508404766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974919) (lf 1071979318270083114) (lf 974919) (lf 974919)) (node (lf 70926621024313) (lf 9002776801278559600660) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11476885643) (lf 83565970948120) (lf 11476885643) (lf 11476885643)) (node (lf 11511308765289750364184) (lf 1135006070465789998) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6241820701) (lf 1153052361456877678) (lf 6241820701) (lf 6241820701)) (node (lf 9445881518900173848766) (lf 8560136017098110894116) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10268893319) (lf 9298077831044803428376) (lf 10268893319) (lf 10268893319)) (node (lf 125908377247941) (lf 1144030862041153620) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 7674728314962298044424) (lf 16577847527) (lf 16577847527)) (node (lf 3457325) (lf 8781496949281563050026) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682161262724) (lf 918844280247222300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629957) (lf 950362884998135822) (lf 130306960629957) (lf 130306960629957)) (node (lf 8657952849) (lf 7674692288364302270476) (lf 8657952849) (lf 8657952849)) (node (lf 3309941) (lf 8707746011679214305340) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630814725) (lf 10939531304) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 9371873817837565493278) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002143725928598) (lf 116012436029496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615723) (lf 9002857866071852417044) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892706443) (lf 7526983234382605828120) (lf 13892706443) (lf 13892706443)) (node (lf 855787295240175770) (lf 819754094670823476) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8657838161) (lf 7010402333927667777544) (lf 8657838161) (lf 8657838161)) (node (lf 17249050873) (lf 9445777891021384646692) (lf 17249050873) (lf 17249050873))) (node (node (lf 84122707067016) (lf 9372080980121890029592) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729259987013) (lf 950352988990685192) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 8559928838321111941132) (lf 128108541542600) (lf 128108541542600)) (node (lf 3547567) (lf 1062947375842525234) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 1144027563506122780) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 1004393987374891044) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 8781713105571002810380) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539325) (lf 8707908142365311565886) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597689991) (lf 918841538581725238) (lf 9597689991) (lf 9597689991)) (node (lf 846776247694688404) (lf 138546786975784) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564270233) (lf 1071972722408276028) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419772) (lf 7010510435711887654948) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10403094675) (lf 1143997876691861528) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 9445471630853560107016) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 7231970444888118886438) (lf 3293449) (lf 3293449))) (node (node (lf 6241361933) (lf 109955994943516) (lf 6241361933) (lf 6241361933)) (node (lf 128106595131529) (lf 1071972718918615048) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 7010501415318493364236) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 882808885621522488) (lf 3424597) (lf 3424597))) (node (node (lf 4093992973) (lf 927828389891735582) (lf 4093992973) (lf 4093992973)) (node (lf 6510223433) (lf 1071979317867429924) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028053) (lf 765690005736996878) (lf 139104933028053) (lf 139104933028053)) (node (lf 954870333587488792) (lf 9445804936808404729936) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 110511187370119) (lf 113262784675918) (lf 110511187370119) (lf 110511187370119)) (node (lf 1107989974220161190) (lf 1135019264605519912) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 1044951125986181200) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 801730897383931940) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516071190661) (lf 7527091320773662916632) (lf 99516071190661) (lf 99516071190661)) (node (lf 2105533) (lf 954873078608461896) (lf 2105533) (lf 2105533)) (node (lf 15906709733) (lf 7674647250169005228040) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 9445795906519405789222) (lf 3408159) (lf 3408159))) (node (node (lf 6509797401) (lf 139646432821276) (lf 6509797401) (lf 6509797401)) (node (lf 1679437) (lf 950367282910494732) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 8560054939110678544396) (lf 8523735119) (lf 8523735119)) (node (lf 3309923) (lf 1062963868517138488) (lf 3309923) (lf 3309923))) (node (node (lf 61027123585039) (lf 6715425577628246376478) (lf 61027123585039) (lf 61027123585039)) (node (lf 102762974726246480931749908) (lf 1153044111294464038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 6567779561946705330196) (lf 8121147447) (lf 8121147447)) (lf 116559171977244))))) (node (node (node (node (node (lf 90119) (lf 138549404860444) (lf 90119) (lf 90119)) (node (lf 30240126951443) (lf 810734800788160542) (lf 30240126951443) (lf 30240126951443)) (node (lf 134705007206549) (lf 1004406082405629994) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 8707601874500905631764) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 136350381572192) (lf 1138699) (lf 1138699)) (node (lf 31339772813337) (lf 1117009263874179112) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 1062977069569114216) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9445534696641506197540) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 9297978751853001097240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 927853679867445324) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1098953083654176776) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 846770192461004842) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 98962489376796) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 1062965519932293132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983758) (lf 6936777489418304241676) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3162479) (lf 1099005860212703288) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 107212987695134) (lf 1597587) (lf 1597587)) (node (lf 64325255864371) (lf 9298059819944828796958) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 122607492333618) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445145505848) (lf 9002812830075578630164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5167620109) (lf 927825091356753944) (lf 5167620109) (lf 5167620109)) (node (lf 12685041835) (lf 1135020364117164078) (lf 12685041835) (lf 12685041835)) (node (lf 16980353237) (lf 6124949611188743929864) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841377) (lf 8560145024297365651492) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12282224791) (lf 9298086838244058185752) (lf 12282224791) (lf 12282224791)) (node (lf 8412634141899923931268) (lf 1144050653250650208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 8781587002582412951560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 9445615764733333897258) (lf 3326259) (lf 3326259))) (node (node (lf 88859811084653856798556166) (lf 1135017065582231580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 1071979316391034894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577380159482921549904) (lf 9445579719443640451084) (lf 13577380159482921549904) (lf 13577380159482921549904)) (node (lf 3449251) (lf 9445669817824467091516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 112163272884270) (lf 10000375941) (lf 10000375941)) (node (lf 64324987297813) (lf 1116979577060327454) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 134154579509304) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 8781587009179482718228) (lf 17114816755) (lf 17114816755))) (node (node (lf 9597722761) (lf 9297870665461944008728) (lf 9597722761) (lf 9597722761)) (node (lf 1126004372394033306) (lf 918833286473154612) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1892581) (lf 8707529810309797806088) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 9445831934216913190948) (lf 3285391) (lf 3285391))) (node (node (lf 118757524668552) (lf 900806791724777500) (lf 118757524668552) (lf 118757524668552)) (node (lf 57730333745221) (lf 950362884595482632) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 666609714423037964) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 8707709977384637136946) (lf 3342661) (lf 3342661))) (node (node (lf 57728185999397) (lf 136347495694364) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 116009483042852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300565) (lf 9002677718788222386190) (lf 68727329300565) (lf 68727329300565)) (node (lf 3473791) (lf 9445831948510564352062) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7305658333200028598407) (lf 927851487487967304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638441930803) (lf 1116991671687872552) (lf 34638441930803) (lf 34638441930803)) (node (lf 761883) (lf 1153037515701092412) (lf 761883) (lf 761883)) (node (lf 141304224768237) (lf 8781397866791225835556) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1220629) (lf 954846689523777560) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 9371864823832450269238) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 9002857875967457067046) (lf 3162383) (lf 3162383))) (node (node (lf 4228112399) (lf 136347495235612) (lf 4228112399) (lf 4228112399)) (node (lf 8560262138234951729288) (lf 1004384090159480844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 893005) (lf 9445471633052583362572) (lf 893005) (lf 893005)) (node (lf 3490135) (lf 1098981670956531768) (lf 3490135) (lf 3490135))) (node (node (lf 7315169293) (lf 1144001175226744862) (lf 7315169293) (lf 7315169293)) (node (lf 114912791199944) (lf 950352991003951142) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104664461525) (lf 1044913185855307790) (lf 139104664461525) (lf 139104664461525)) (node (lf 89620801110044) (lf 9445831971600308535400) (lf 89620801110044) (lf 89620801110044))))) (node (node (node (node (lf 1138821) (lf 107212987236382) (lf 1138821) (lf 1138821)) (node (lf 92487031301390908245950482) (lf 7379517371482252951582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 950373881993625642) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 747678905762365460) (lf 17114783927) (lf 17114783927))) (node (node (lf 9597722763) (lf 139648916504672) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136281) (lf 1135043453861691432) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1153049062921994344) (lf 1810525) (lf 1810525)) (node (lf 115457138711701987074490430) (lf 1044925280483213348) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954862087250813060) (lf 900803494800850968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926681115941660810297348) (lf 1144026463994642508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8560136001704948105224) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1062942977796014122) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 900819985864507420) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1098994316951322636) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017630414) (lf 882782497342423052) (lf 139654017630414) (lf 139654017630414)) (node (lf 3457393) (lf 1153052355081388088) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 1135014319085289502) (lf 2483101701) (lf 2483101701)) (node (lf 29140480991253) (lf 9150503881753393463326) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 1062965522482430002) (lf 1728663) (lf 1728663)) (node (lf 1153058410315284712) (lf 1062930883168108564) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 112159649513604) (lf 1134990677302804504) (lf 112159649513604) (lf 112159649513604)) (node (lf 16845873323) (lf 136347495694382) (lf 16845873323) (lf 16845873323)) (node (lf 778319) (lf 7674476113383164837896) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 9445588739837034741796) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677893641) (lf 9298113859841822457880) (lf 1677893641) (lf 1677893641)) (node (lf 5302198343) (lf 1004379691844468744) (lf 5302198343) (lf 5302198343)) (node (lf 8121032745) (lf 8781695088973470040072) (lf 8121032745) (lf 8121032745)) (node (lf 3522871) (lf 9445777894319919530026) (lf 3522871) (lf 3522871))) (node (node (lf 100066766635142) (lf 112156629106716) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 950350790772703252) (lf 1695823) (lf 1695823)) (node (lf 1657395038865129552) (lf 9445615748240659480588) (lf 1657395038865129552) (lf 1657395038865129552)) (node (lf 3219847) (lf 9445777904215524180028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 819754099167117364) (lf 13221666949) (lf 13221666949)) (node (lf 99517816152213) (lf 9372062969021915398174) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901705) (lf 950367286131720252) (lf 8120901705) (lf 8120901705)) (node (lf 2056427) (lf 9003074038853966594068) (lf 2056427) (lf 2056427))) (node (node (lf 1712271) (lf 900803493189976088) (lf 1712271) (lf 1712271)) (node (lf 68723570810909) (lf 9371900851529957670964) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 738665109437841416) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 846767993437749286) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 86867861291036) (lf 1302683) (lf 1302683)) (node (lf 99135754527527676485877768) (lf 936823494854443016) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 9002677717688710758412) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 9445588747533616136242) (lf 3391821) (lf 3391821))) (node (node (lf 3154468875) (lf 1144050653250650140) (lf 3154468875) (lf 3154468875)) (node (lf 5436465229) (lf 1004407181514620964) (lf 5436465229) (lf 5436465229)) (node (lf 112434676543674628493180980) (lf 6936714440123032567822) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 878288798956634136) (lf 9445804930211334963268) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 9740205143286557491204) (lf 1135017070347386952) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424767508519) (lf 1144014369366392872) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 1153037515835310142) (lf 1827037) (lf 1827037)) (node (lf 141304224719069) (lf 6936741473815424745508) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46732801187861) (lf 1143997876691910680) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 1144014369366736950) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 7010528434717234380808) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 8781505954281794551846) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459926) (lf 100059182383132) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302231115) (lf 950352989259120652) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598604) (lf 8707610877302113878028) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408225) (lf 1071961172301299768) (lf 3408225) (lf 3408225))) (node (node (lf 25841409253391) (lf 918821190502826014) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990867) (lf 1004406082137194534) (lf 1990867) (lf 1990867)) (node (lf 9298276040563618513108) (lf 8707709957593427836942) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13086605340)))) (node (node (node (node (lf 1138823) (lf 878300893987373086) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 819742000042917918) (lf 16308936883) (lf 16308936883)) (node (lf 729159) (lf 1062965521945559082) (lf 729159) (lf 729159)) (node (lf 70926621122665) (lf 765693304271880212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403045515) (lf 1144052856904466556) (lf 10403045515) (lf 10403045515)) (node (lf 66524279021593) (lf 954862082686615598) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321693) (lf 1099008066416705644) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106334) (lf 1153011673150717988) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3691241495) (lf 7822338305145354944536) (lf 3691241495) (lf 3691241495)) (node (lf 112713432342661) (lf 9372081009808703979598) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 7674701293364533772296) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 7674692304856976687146) (lf 3309863) (lf 3309863))) (node (node (lf 98967120789636) (lf 1116992771199516700) (lf 98967120789636) (lf 98967120789636)) (node (lf 114912724033677) (lf 1004393985898496014) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 1152998479011184652) (lf 7449976913) (lf 7449976913)) (node (lf 3195253) (lf 8781505966376422457404) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4630618117) (lf 1144021518340046878) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286613) (lf 927828391100006430) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023623) (lf 116011093688376) (lf 2023623) (lf 2023623)) (node (lf 1153058410180968664) (lf 8560136008302017871892) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 9961593097067773902854) (lf 6641539518842936737816) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16845889707) (lf 1144050653250650158) (lf 16845889707) (lf 16845889707)) (node (lf 2089183) (lf 6051171642093026263048) (lf 2089183) (lf 2089183)) (node (lf 141304359002361) (lf 9445669804630327558180) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 84628054252196339615170568) (lf 1143997876692320280) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 15503843527) (lf 1004392885984198664) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915977) (lf 9445831918823750402056) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195197) (lf 9445831937515448074282) (lf 3195197) (lf 3195197))) (node (node (lf 1035927981061849222) (lf 113256140750876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465358) (lf 950367283447365652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 8707908114877520871436) (lf 16443662515) (lf 16443662515)) (node (lf 3441021) (lf 9445804925813288452156) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1006706695) (lf 1116999922052169780) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460773) (lf 113254932529192) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 1062952873400885308) (lf 16711885013) (lf 16711885013)) (node (lf 70926889492541) (lf 6272640672762163413028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 114358739894408) (lf 83569326489624) (lf 114358739894408) (lf 114358739894408)) (node (lf 2072765) (lf 9298276004821570879540) (lf 2072765) (lf 2072765)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1071947978161717286) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 3087335452) (lf 1946329101) (lf 1946329101)) (node (lf 128107132035269) (lf 1044957718224109576) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 6567779557548658819084) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 9445795913116475555890) (lf 3490127) (lf 3490127))) (node (node (lf 4093992997) (lf 819741997224230942) (lf 4093992997) (lf 4093992997)) (node (lf 53331750395977) (lf 1044957720103157796) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320629) (lf 6936723447322287325198) (lf 136905641320629) (lf 136905641320629)) (node (lf 918841536568459288) (lf 9003056057440805912656) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 9740205152083657170948) (lf 1135019269370642508) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015642841255) (lf 1117002666804314152) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810587) (lf 1062965523690389572) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 8707628904894762926116) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99516071190675) (lf 9150395792063801491480) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325151) (lf 9150503904843137646664) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 8707628889501600137224) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 8707908129171172032550) (lf 3440925) (lf 3440925))) (node (node (lf 2080612377) (lf 6442827804) (lf 2080612377) (lf 2080612377)) (node (lf 15772278987) (lf 950362884863918092) (lf 15772278987) (lf 15772278987)) (node (lf 1135037413930598604) (lf 6936741460621285212172) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3514795) (lf 1062957271447273528) (lf 3514795) (lf 3514795))) (node (node (lf 61026049810447) (lf 1116979577059917854) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762089264516544363790356) (lf 1062965521677123622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 9445795893325266255886) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 109964249595932)))) (node (node (node (node (lf 1204363) (lf 918841536971112478) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 7527172388865490616350) (lf 1482805) (lf 1482805)) (node (lf 103367511432038938879508502) (lf 1098994318964588586) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445950943320) (lf 9445498659048394145812) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13624500363) (lf 810731499300290584) (lf 13624500363) (lf 13624500363)) (node (lf 11511308765289616048152) (lf 100062001020974) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369933) (lf 1153055659186454644) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 8707709969688055742500) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12282175639) (lf 9371864807339775852568) (lf 12282175639) (lf 12282175639)) (node (lf 117111747289221) (lf 9298276022413756923988) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 8781532959386884407304) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 9445579735936314867754) (lf 3359023) (lf 3359023))) (node (node (lf 1026919682161262724) (lf 927851479636181020) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 1004406080526581774) (lf 130305886822541) (lf 130305886822541)) (node (lf 8657936489) (lf 8560136003903971360780) (lf 8657936489) (lf 8657936489)) (node (lf 3252619) (lf 9445615774628938547260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 13087014952) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 954849988864278558) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 127557509644344) (lf 1777753) (lf 1777753)) (node (lf 17114833147) (lf 9445579723841686962196) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671480967) (lf 7600770210677578252312) (lf 10671480967) (lf 10671480967)) (node (lf 1126004373065187498) (lf 9150404814656219037748) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106390194929471084095537232) (lf 8781289765007005958152) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304291885304) (lf 8781713118765142343716) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 972861642219094152) (lf 86864103194652) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 40136939708425) (lf 1004396184519131144) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 8707502790911056789516) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178821) (lf 1071954575231483954) (lf 3178821) (lf 3178821))) (node (node (lf 31338833174537) (lf 116554675683356) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297862) (lf 950352990869733412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157)) (node (lf 3359103) (lf 9445777905315035807806) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208302727) (lf 100066497658934) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574692) (lf 139646432821288) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711884953) (lf 1071979319478042684) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 7231871364596804927524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013707411) (lf 810731499300438040) (lf 12013707411) (lf 12013707411)) (node (lf 34638307647519) (lf 9298059833138968330294) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 6936723444023752441864) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 7674692302657953431590) (lf 3326217) (lf 3326217))) (node (node (lf 6241624093) (lf 112155286634524) (lf 6241624093) (lf 6241624093)) (node (lf 128107132035209) (lf 1153037512211431432) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 7674584201973245181964) (lf 1941613) (lf 1941613)) (node (lf 3490133) (lf 936852081955274808) (lf 3490133) (lf 3490133))) (node (node (lf 7315365931) (lf 954849988058611742) (lf 7315365931) (lf 7315365931)) (node (lf 114912858317001) (lf 1098994318561935396) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104933028021) (lf 6936741461720796839950) (lf 139104933028021) (lf 139104933028021)) (node (lf 107212585041944) (lf 9445831958406169002064) (lf 107212585041944) (lf 107212585041944)))) (node (node (node (lf 10268778629) (lf 116559172075604) (lf 10268778629) (lf 10268778629)) (node (lf 1107989974220161174) (lf 113256140750888) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826971) (lf 1062965524495695952) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 6936777502612443775012) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117108257235077) (lf 7600878297068635340824) (lf 117108257235077) (lf 117108257235077)) (node (lf 17181425852) (lf 9298113886230101524552) (lf 17181425852) (lf 17181425852)) (node (lf 16443580645) (lf 846751500763332616) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 9445804913718660546598) (lf 3473695) (lf 3473695))) (node (node (lf 158331687895064) (lf 819754091852234780) (lf 158331687895064) (lf 158331687895064)) (node (lf 59928820162629) (lf 950373879980359692) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 8707628891700623392780) (lf 8523735087) (lf 8523735087)) (node (lf 3342691) (lf 1071971067906097208) (lf 3342691) (lf 3342691))) (node (node (lf 11142328850567594852390) (lf 7379508364282998194206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704738771141) (lf 950357389318963242) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 738671706507608084) (lf 8523800631) (lf 8523800631)) (lf 116561319460892))))) (node (node (node (node (node (lf 155655) (lf 138551552344092) (lf 155655) (lf 155655)) (node (lf 63225610018867) (lf 9150395795362336374814) (lf 63225610018867) (lf 63225610018867)) (node (lf 134704470204565) (lf 950363986388828202) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 8781388850795878055956) (lf 17114783987) (lf 17114783987))) (node (node (lf 1006739467) (lf 136352529055840) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136309) (lf 136347495694376) (lf 66524279136309) (lf 66524279136309)) (node (lf 1663131) (lf 1062977070374420584) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634747998) (lf 846766893926121508) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 954862087250813074) (lf 9371765728147973521432) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1613893) (lf 954875277631717452) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1152996279987929096) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 855777391849963562) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 1116991671687872540) (lf 1351843) (lf 1351843)) (node (lf 114912724082885) (lf 1062972117002059788) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 9002812825677532119052) (lf 139654017663206) (lf 139654017663206)) (node (lf 3285391) (lf 1153049056546455608) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 1116982328389730334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538661834789) (lf 9371846796239801221150) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777815) (lf 950362887414054962) (lf 1777815) (lf 1777815)) (node (lf 113643749955257345633878072) (lf 9445534687845413175316) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9887797112474035109892) (lf 954846689523630104) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12685041819) (lf 116554675683374) (lf 12685041819) (lf 12685041819)) (node (lf 16980353229) (lf 6272523563778688778248) (lf 16980353229) (lf 16980353229)) (node (lf 8658083961) (lf 8707718976887310499876) (lf 8658083961) (lf 8658083961))) (node (node (lf 12282159239) (lf 9371873814539030609944) (lf 12282159239) (lf 12282159239)) (node (lf 8412670170696942895236) (lf 1144052852273938528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 8707800044979138199594) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120682653817520134) (lf 1144024264971190300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 1153044109683851278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657395038999380072) (lf 8560145011103226118156) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3506553) (lf 8707908141265799938108) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 10939531310) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025196665124454420) (lf 1134993975838244894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288969) (lf 134155384815672) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 8707908119275567382548) (lf 17114816747) (lf 17114816747))) (node (node (lf 1171597) (lf 9371657641756916432920) (lf 1171597) (lf 1171597)) (node (lf 1548349) (lf 9298077846437966217268) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 9445399573259522048008) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 765703199876530214) (lf 3293443) (lf 3293443))) (node (node (lf 2080612379) (lf 918821190502694940) (lf 2080612379) (lf 2080612379)) (node (lf 57729259970569) (lf 1004406080123928584) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 6936642381429482881036) (lf 7449960491) (lf 7449960491)) (node (lf 3408201) (lf 8781496953679609561138) (lf 3408201) (lf 3408201))) (node (node (lf 57727112224777) (lf 138546787385372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 122606552809508) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 6125057700878335901710) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506559) (lf 8707800059272789360708) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 954873085252239432) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 918834384642424872) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007691) (lf 1153044112770859068) (lf 1007691) (lf 1007691)) (node (lf 139105067245805) (lf 9445480653445977653284) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 83569326538776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564831) (lf 954863183003811894) (lf 1564831) (lf 1564831)) (node (lf 7315726437) (lf 9445480638052814864392) (lf 7315726437) (lf 7315726437)) (node (lf 3260687) (lf 9445579733737291612198) (lf 3260687) (lf 3260687))) (node (node (lf 86441664369572064459407374) (lf 138546786926620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769480) (lf 950349690724188172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389501005) (lf 747674507715854348) (lf 8389501005) (lf 8389501005)) (node (lf 3359067) (lf 1153024867290284088) (lf 3359067) (lf 3359067))) (node (node (lf 7315365901) (lf 810734797835321374) (lf 7315365901) (lf 7315365901)) (node (lf 696403) (lf 1004396186532397094) (lf 696403) (lf 696403)) (node (lf 139104664461493) (lf 1071934784022183950) (lf 139104664461493) (lf 139104664461493)) (node (lf 107212987154460) (lf 9445804952201567518828) (lf 107212987154460) (lf 107212987154460))))) (node (node (node (node (lf 1204357) (lf 89620801241118) (lf 1204357) (lf 1204357)) (node (lf 12282405043) (lf 7527091324072197799966) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1004417077522071594) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 6936723450620822208532) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403029131) (lf 139651063988320) (lf 10403029131) (lf 10403029131)) (node (lf 31339638497305) (lf 1144050653250650152) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 1071986467847127148) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985967) (lf 1062939679261130788) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1237015) (lf 9150485864056349065240) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 9372081008709192351820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 8707709954294892953608) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1098971775351849002) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 918834384642424860) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 1153037512479866892) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983758) (lf 1044912086343680012) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3482023) (lf 1153055653616320568) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 1144001175226703902) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412517) (lf 9298077834343338311710) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827015) (lf 1098994319501459506) (lf 1827015) (lf 1827015)) (node (lf 1153058410315284696) (lf 1098959680723943444) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1171471) (lf 1143997876691763224) (lf 1171471) (lf 1171471)) (node (lf 12819259563) (lf 138546787385390) (lf 12819259563) (lf 12819259563)) (node (lf 1040479) (lf 8559919828922833928200) (lf 1040479) (lf 1040479)) (node (lf 70926889590881) (lf 8560172045895129923620) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3825410069) (lf 9371900836136794882072) (lf 3825410069) (lf 3825410069)) (node (lf 13893181639) (lf 950340894362599432) (lf 13893181639) (lf 13893181639)) (node (lf 7047028777) (lf 9445777875628221857800) (lf 7047028777) (lf 7047028777)) (node (lf 3211577) (lf 8781713122063677227050) (lf 3211577) (lf 3211577))) (node (node (lf 126456052375714) (lf 1135019264605519900) (lf 126456052375714) (lf 126456052375714)) (node (lf 61028331806735) (lf 950352989795991572) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255348851) (lf 8560226075896518934540) (lf 8255348851) (lf 8255348851)) (node (lf 3375485) (lf 8781713131959281877052) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 954870335466537012) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573477) (lf 9372080983420424912926) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 1004417078730031164) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 9445795896623801139220) (lf 2072701) (lf 2072701))) (node (node (lf 1155209) (lf 918817891967893528) (lf 1155209) (lf 1155209)) (node (lf 8389107741) (lf 1116991671688233012) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 6936714436824497684488) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 855775192826708006) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 1116979577059786780) (lf 1269907) (lf 1269907)) (node (lf 99135754527527676485861384) (lf 950373879711924232) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 9445399575458545303564) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 9003056040948131495986) (lf 3359055) (lf 3359055))) (node (node (lf 10994736874783047434250) (lf 1144052852273938460) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412361) (lf 950367284521107492) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187076642734132) (lf 8560027918612425900046) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 107212584632344) (lf 9445831951809099235396) (lf 107212584632344) (lf 107212584632344)))) (node (node (node (lf 9740205152082650513412) (lf 927853686511222860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 34638307680295) (lf 918844280247222312) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810643) (lf 1153044112905076798) (lf 1810643) (lf 1810643)) (node (lf 141304224719037) (lf 7010528450110397169700) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 83417800140907063963435012) (lf 7600869289869380583448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17114325151) (lf 9298276005921082507318) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 7231889363602151653384) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 9445588740936546369574) (lf 3293461) (lf 3293461))) (node (node (lf 999903581552459918) (lf 109955994992668) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13893214411) (lf 1004396184787566604) (lf 13893214411) (lf 13893214411)) (node (lf 138554371817700) (lf 9445480640251838119948) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440993) (lf 1098982770468175928) (lf 3440993) (lf 3440993))) (node (node (lf 61026049810471) (lf 927828389891784734) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728659) (lf 950373881725190182) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618513076) (lf 8781496933888400261134) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 98966985670684)))) (node (node (node (node (lf 1204359) (lf 819744752982736926) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 9150404802561591132190) (lf 12282388627) (lf 12282388627)) (node (lf 974937) (lf 1062972119015325738) (lf 974937) (lf 974937)) (node (lf 70926621122617) (lf 6936741465019331723284) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11476787339) (lf 711652306021744664) (lf 11476787339) (lf 11476787339)) (node (lf 11511025036863824265240) (lf 98962489376814) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241820749) (lf 1153051261139943532) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 7010609514903689986084) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268893331) (lf 918817893310365720) (lf 10268893331) (lf 10268893331)) (node (lf 125908377215173) (lf 1117009263874277460) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 8560145008904202862600) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 8560136020396645777450) (lf 3195179) (lf 3195179))) (node (node (lf 125356406513826) (lf 1135007169977434140) (lf 125356406513826) (lf 125356406513826)) (node (lf 130306960662733) (lf 950352989393338382) (lf 130306960662733) (lf 130306960662733)) (node (lf 8657952873) (lf 7010609501709550452748) (lf 8657952873) (lf 8657952873)) (node (lf 3228021) (lf 9445588753031174275132) (lf 3228021) (lf 3228021)))) (node (node (node (lf 2483200005) (lf 98966985670696) (lf 2483200005) (lf 2483200005)) (node (lf 64325524332597) (lf 9150512888952648220702) (lf 64325524332597) (lf 64325524332597)) (node (lf 1630359) (lf 122608163455032) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 8707709960891962720276) (lf 8523849851) (lf 8523849851))) (node (node (lf 9961593105863866925062) (lf 6715326495137909162008) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12013887643) (lf 1144052852273938478) (lf 12013887643) (lf 12013887643)) (node (lf 1826975) (lf 6272532570977943535624) (lf 1826975) (lf 1826975)) (node (lf 17249067261) (lf 8707908128071660404772) (lf 17249067261) (lf 17249067261))) (node (node (lf 84122774184073) (lf 9298275989428408090648) (lf 84122774184073) (lf 84122774184073)) (node (lf 13893165191) (lf 950350789967396872) (lf 13893165191) (lf 13893165191)) (node (lf 1117020816129425608) (lf 6051171644292049518604) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244349) (lf 846774590507515954) (lf 3244349) (lf 3244349))) (node (node (lf 31338833174565) (lf 1117005965339246620) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 1044951121959649300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 9003056020057410568204) (lf 16577880243) (lf 16577880243)) (node (lf 3473789) (lf 9445831947411052724284) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2617319431) (lf 1135014320561684532) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460757) (lf 6442827816) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 1062965523153518652) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 747687701855387684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 1116976278524985368) (lf 3422724115) (lf 3422724115)) (node (lf 16980091061) (lf 9372062981116543303732) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 1098969576328593446) (lf 3227913) (lf 3227913))) (node (node (lf 4093878293) (lf 98959536488476) (lf 4093878293) (lf 4093878293)) (node (lf 114912455598217) (lf 1062965519663857672) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 738667308461096972) (lf 16846250155) (lf 16846250155)) (node (lf 3375445) (lf 9445831941913494585394) (lf 3375445) (lf 3375445))) (node (node (lf 2885984269) (lf 900806791724859422) (lf 2885984269) (lf 2885984269)) (node (lf 5436448841) (lf 1062965521542905892) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 8781397854696597929998) (lf 139104664576213) (lf 139104664576213)) (node (lf 927848735823216664) (lf 9003074071839315427408) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 10268778631) (lf 1144026468625399884) (lf 10268778631) (lf 10268778631)) (node (lf 105015642841239) (lf 112156629106728) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827027) (lf 1071972722945146948) (lf 1827027) (lf 1827027)) (node (lf 139104127525053) (lf 8781415881189735350308) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 117108257235091) (lf 9297969744653746339864) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564861) (lf 9298077857433082495048) (lf 1564861) (lf 1564861)) (node (lf 7852564517) (lf 8781415865796572561416) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 8781695105466144456742) (lf 3490077) (lf 3490077))) (node (node (lf 6509813789) (lf 136347495284764) (lf 6509813789) (lf 6509813789)) (node (lf 13893197963) (lf 1004406080392364044) (lf 13893197963) (lf 13893197963)) (node (lf 138554371768524) (lf 7010528436916257636364) (lf 138554371768524) (lf 138554371768524)) (node (lf 3162467) (lf 1098986069003108408) (lf 3162467) (lf 3162467))) (node (node (lf 34637770711055) (lf 1134993975837835294) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632852) (lf 1062972118746890278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040562678857908) (lf 9445831922122285285390) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 112163272884252)))) (node (node (node (node (lf 1335435) (lf 927848736225869854) (lf 1335435) (lf 1335435)) (node (lf 33538930286643) (lf 7822320294045380313118) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777875) (lf 1153037514493132842) (lf 1777875) (lf 1777875)) (node (lf 113643749955258445950943288) (lf 801722101290909716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7453250302387237781643) (lf 819738698689249304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819341491) (lf 1135017065582231598) (lf 12819341491) (lf 12819341491)) (node (lf 6241755165) (lf 1153055659991761012) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 8781496945983028166692) (lf 2105473) (lf 2105473))) (node (node (lf 10671546515) (lf 7822347312344609701912) (lf 10671546515) (lf 10671546515)) (node (lf 125908377182341) (lf 9372062998708729348180) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 9445615746041636225032) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 8707718980185845383210) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 954873077803057180) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 1004407180038225934) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315726417) (lf 8707709956493916209164) (lf 7315726417) (lf 7315726417)) (node (lf 3375481) (lf 8560226102284798001212) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 138549404860456) (lf 10000343173) (lf 10000343173)) (node (lf 33538661720085) (lf 9150539910550412492830) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288981) (lf 127558314950712) (lf 6510288981) (lf 6510288981)) (node (lf 16980599027) (lf 8781505944386189901844) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 7822131139562495524888) (lf 13892706439) (lf 13892706439)) (node (lf 1126004373065187482) (lf 7600959377255090946100) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 843877) (lf 6272559592575707807752) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 9003074047650059616292) (lf 3187075) (lf 3187075))) (node (node (lf 118757524684948) (lf 86864505847836) (lf 118757524684948) (lf 118757524684948)) (node (lf 57729259986953) (lf 950357387037261832) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 6051198665889813790732) (lf 136355080093896) (lf 136355080093896)) (node (lf 3195205) (lf 1098976173398360114) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999399) (lf 1117009263874179100) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 1004396186398179364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 9445795892225754628108) (lf 68727597867093) (lf 68727597867093)) (node (lf 3383707) (lf 8781713133058793504830) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 107214598307894) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319574676) (lf 819754091852234792) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778333) (lf 1098994320172548156) (lf 778333) (lf 778333)) (node (lf 114852675792889672121417788) (lf 7674593222366639472676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013723795) (lf 819738698689396760) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 7600977392753112088630) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 7674593206973476683784) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 8560136018197622521894) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 113254932480028) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560262142083443769540) (lf 1153044109281198088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893035) (lf 8560027917512914272268) (lf 893035) (lf 893035)) (node (lf 3539285) (lf 1044938474622779448) (lf 3539285) (lf 3539285))) (node (node (lf 7315218445) (lf 86867861372958) (lf 7315218445) (lf 7315218445)) (node (lf 14027448525) (lf 1099000915631702052) (lf 14027448525) (lf 14027448525)) (node (lf 136905641205973) (lf 8707628892800135020558) (lf 136905641205973) (lf 136905641205973)) (node (lf 1116999920173121560) (lf 9003074085033454960744) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 13490004101) (lf 116561319559252) (lf 13490004101) (lf 13490004101)) (node (lf 1107986125593821334) (lf 1135020364117164072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728715) (lf 1071972723750453328) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 8707664933691781955620) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117110136316053) (lf 7822239225953552613400) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 1117002666804510792) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 936823494652919816) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 801734195918815274) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 900818886352863260) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 1004417075508805644) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 8781415867995595816972) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 1153035862406725688) (lf 3211625) (lf 3211625))) (node (node (lf 11142328842320922066958) (lf 7527082316872943042590) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311307415701) (lf 116009885696042) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130803) (lf 6936714443421567451156) (lf 16712130803) (lf 16712130803)) (lf 10939531292))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139651063988252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289650596080848748562) (lf 9297969747952281223198) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9003002018649834406084) (lf 1004407181917274154) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 9002749779680795328532) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885787659) (lf 138549404860512) (lf 2885787659) (lf 2885787659)) (node (lf 31339772715033) (lf 138546787385384) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056347) (lf 1071984269629177960) (lf 2056347) (lf 2056347)) (node (lf 115457138711704186634616894) (lf 855774093315080228) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7822230218758660702340) (lf 7527172385566955733016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 46734412161093) (lf 1117004865827766348) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 7010609499510527197192) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 882798990016839722) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 1135006070465789980) (lf 1368227) (lf 1368227)) (node (lf 130306155323595) (lf 1071972719187050508) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877774) (lf 846753699786588172) (lf 131407344877774) (lf 131407344877774)) (node (lf 3375473) (lf 1099008059235991608) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 1116999920575774750) (lf 1089541) (lf 1089541)) (node (lf 33538661834773) (lf 7822338308443889827870) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728711) (lf 950367285460631602) (lf 1728711) (lf 1728711)) (node (lf 141303956283625) (lf 846758097833099284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13758472331) (lf 83569326391320) (lf 13758472331) (lf 13758472331)) (node (lf 16845873331) (lf 1117009263874179118) (lf 16845873331) (lf 16845873331)) (node (lf 138553297895628) (lf 630578718380752904) (lf 138553297895628) (lf 138553297895628)) (node (lf 70927023808609) (lf 8781505953182282924068) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1253401) (lf 954846690329395224) (lf 1253401) (lf 1253401)) (node (lf 8412670172895966150788) (lf 9372081032898448162936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274569) (lf 9445669789237164769288) (lf 7047274569) (lf 7047274569)) (node (lf 3359031) (lf 9445669807928862441514) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952352403462) (lf 927853678659469340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 950349691261059092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657395038999380048) (lf 8707718963693170966540) (lf 1657395038999380048) (lf 1657395038999380048)) (node (lf 3539321) (lf 8781695117560772362300) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 13087014958) (lf 13221601413) (lf 13221601413)) (node (lf 103915996995749) (lf 1144001175227203614) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120967257) (lf 140752454680632) (lf 8120967257) (lf 8120967257)) (node (lf 2089211) (lf 9445777882225291624468) (lf 2089211) (lf 2089211))) (node (node (lf 1171593) (lf 83565971046424) (lf 1171593) (lf 1171593)) (node (lf 4094074909) (lf 927840485727911988) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 6936741474914936373286) (lf 3318163) (lf 3318163))) (node (node (lf 10671579283) (lf 927828389891653660) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 950363984107126792) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 8559955859918876213260) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 9002857882564526833714) (lf 3424585) (lf 3424585))) (node (node (lf 57728185999369) (lf 139646433230876) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523156041) (lf 950362886474530852) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676557187077582389300) (lf 6272631653468280750094) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3539327) (lf 9445669822222513602628) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40134926082057) (lf 109962102308936) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638441930791) (lf 100062001020968) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007643) (lf 1062972120357503038) (lf 1007643) (lf 1007643)) (node (lf 139105067180221) (lf 6567806592340562624548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46731190542357) (lf 1116976278525034520) (lf 46731190542357) (lf 46731190542357)) (node (lf 2089151) (lf 1116992771199860790) (lf 2089151) (lf 2089151)) (node (lf 7852597349) (lf 765686707202113544) (lf 7852597349) (lf 7852597349)) (node (lf 3293455) (lf 8560145025396877279270) (lf 3293455) (lf 3293455))) (node (node (lf 87421577519247) (lf 139646432772124) (lf 87421577519247) (lf 87421577519247)) (node (lf 8560262142083443753096) (lf 1004392886252634124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127639757) (lf 6936723446222775697420) (lf 139104127639757) (lf 139104127639757)) (node (lf 3318163) (lf 1044939574134423608) (lf 3318163) (lf 3318163))) (node (node (lf 1351139265865924644) (lf 819741997224280094) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1745107) (lf 122606687027238) (lf 1745107) (lf 1745107)) (node (lf 139104664330421) (lf 1152999578522812430) (lf 139104664330421) (lf 139104664330421)) (node (lf 10939072540) (lf 9445831973799331790956) (lf 10939072540) (lf 10939072540))))) (node (node (node (node (lf 1335429) (lf 107212987285534) (lf 1335429) (lf 1335429)) (node (lf 100617462112403) (lf 7600878300367170224158) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002017000365523092) (lf 1044951123436044330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968363702) (lf 9002758786880050085908) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11476770955) (lf 1135043458626453624) (lf 11476770955) (lf 11476770955)) (node (lf 66524279119913) (lf 1144052852273938472) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321741) (lf 1071986468652433516) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887615) (lf 1071946878650089508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080579607) (lf 9298059816646293913624) (lf 2080579607) (lf 2080579607)) (node (lf 117111747322053) (lf 954876377143345230) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 8781496930589865377800) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 1153014971685601322) (lf 3227943) (lf 3227943))) (node (node (lf 3557105701) (lf 954863182198259740) (lf 3557105701) (lf 3557105701)) (node (lf 121510062301381) (lf 1153044109549633548) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976937) (lf 1062926485121597452) (lf 7449976937) (lf 7449976937)) (node (lf 3506545) (lf 8560145037491505184828) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409392645) (lf 1144003926154002462) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412501) (lf 9371864810638310735902) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023647) (lf 1099000916571226162) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 1153002877057695764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 43433863667727) (lf 711652306692849688) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819259547) (lf 139646433230894) (lf 12819259547) (lf 12819259547)) (node (lf 778271) (lf 8707493781512778776584) (lf 778271) (lf 778271)) (node (lf 8658067553) (lf 8560226089090658467876) (lf 8658067553) (lf 8658067553))) (node (node (lf 31337759285257) (lf 1116976278525444120) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503794375) (lf 1004384089891045384) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 9445795890026731372552) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277113) (lf 9445795908718429044778) (lf 3277113) (lf 3277113))) (node (node (lf 126455045701766) (lf 1144026463994478620) (lf 126455045701766) (lf 126455045701766)) (node (lf 100949364644900102929465414) (lf 116008409301012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 8707800028486463782924) (lf 7852679219) (lf 7852679219)) (node (lf 3391869) (lf 9003074060844199149628) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7231862348606289805445) (lf 98966986031156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573461) (lf 100059182383144) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901657) (lf 1044951124644003900) (lf 8120901657) (lf 8120901657)) (node (lf 70926889558125) (lf 9445804903823055896596) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1712269) (lf 927825091356852248) (lf 1712269) (lf 1712269)) (node (lf 1423205656064065564) (lf 1135006070466150452) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1990887) (lf 7010501413119470108680) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 1044926379994841126) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 1134993975837704220) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 936823495659749384) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 6125057699778824273932) (lf 16846282987) (lf 16846282987)) (node (lf 3440975) (lf 9445777898717966041138) (lf 3440975) (lf 3440975))) (node (node (lf 15771984011) (lf 86864505929758) (lf 15771984011) (lf 15771984011)) (node (lf 5436465225) (lf 950373881590972452) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028083) (lf 8707601871202370748430) (lf 139104933028083) (lf 139104933028083)) (node (lf 878301993096364056) (lf 8707908152260916215888) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 79791760605869319544422404) (lf 112161125564492) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93696104730989123407855638) (lf 954873077803057192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 950373883738456132) (lf 1810635) (lf 1810635)) (node (lf 141304224653533) (lf 7674611236765148987428) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840614172431630340) (lf 7822230218754297856024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819292319) (lf 7600977402648716738632) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 7674611221371986198536) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 8560226090190170095654) (lf 3375385) (lf 3375385))) (node (node (lf 999903581552427150) (lf 113254932529180) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15772262603) (lf 950357387305697292) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 6567806579146423091212) (lf 130307833233612) (lf 130307833233612)) (node (lf 3473761) (lf 1153025966801928248) (lf 3473761) (lf 3473761))) (node (node (lf 34637770743823) (lf 954849988058660894) (lf 34637770743823) (lf 34637770743823)) (node (lf 1744981) (lf 1044951123167608870) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 9445579720543152078862) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 100066497314844)))) (node (node (node (node (lf 1335431) (lf 878301993499017246) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 9297978755151535980574) (lf 16308953267) (lf 16308953267)) (node (lf 729111) (lf 1071972721200316458) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 8781415872393642328084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 83565568294936) (lf 13624270987) (lf 13624270987)) (node (lf 11511308765289750364200) (lf 1116991671687872558) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369941) (lf 1153051261945249900) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 7674692301558441803812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671562903) (lf 9150503878454858579992) (lf 10671562903) (lf 10671562903)) (node (lf 117111478853765) (lf 1135023662652194900) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 8781505937789120135176) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 8707709972986590625834) (lf 3309867) (lf 3309867))) (node (node (lf 125355399856260) (lf 1144014369366392860) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 1004396184921784334) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 7231970430594467725324) (lf 7449944145) (lf 7449944145)) (node (lf 3277173) (lf 7674728343549600366652) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630683653) (lf 109964249595944) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 9298086841542593069086) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023575) (lf 116011630624824) (lf 2023575) (lf 2023575)) (node (lf 8389615731) (lf 8781496937186935144468) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671480971) (lf 7379409281792660979736) (lf 10671480971) (lf 10671480971)) (node (lf 16845791403) (lf 7527091336166825705524) (lf 16845791403) (lf 16845791403)) (node (lf 6510321745) (lf 6936615357632695353352) (lf 6510321745) (lf 6510321745)) (node (lf 17249067257) (lf 8781695104366632828964) (lf 17249067257) (lf 17249067257))) (node (node (lf 119307280490633) (lf 9372062965723380514840) (lf 119307280490633) (lf 119307280490633)) (node (lf 1646665) (lf 1004393985495842824) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 6936615359831718608908) (lf 136355080093924) (lf 136355080093924)) (node (lf 3350935) (lf 1044932977064607794) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 1135020364117164060) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 1062965520469164052) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 9445777877827245113356) (lf 16846315699) (lf 16846315699)) (node (lf 3506557) (lf 8781587032269226901566) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2617368583) (lf 1144013272338382900) (lf 2617368583) (lf 2617368583)) (node (lf 134702322458773) (lf 136347495284776) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885001) (lf 1062972120223285308) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419804) (lf 6936723459416915230756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10134659219) (lf 1134990677302902808) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 8781388844198808289288) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 1153012772662345766) (lf 3260681) (lf 3260681))) (node (node (lf 4093878285) (lf 100059182333980) (lf 4093878285) (lf 4093878285)) (node (lf 128107668906181) (lf 1062972116733624328) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 6936714439023520940044) (lf 15772246187) (lf 15772246187)) (node (lf 3391829) (lf 855787287454646328) (lf 3391829) (lf 3391829))) (node (node (lf 7315218469) (lf 918821190502776862) (lf 7315218469) (lf 7315218469)) (node (lf 6510223437) (lf 1062972118612672548) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028069) (lf 9445480641351349747726) (lf 139104933028069) (lf 139104933028069)) (node (lf 954852741401444376) (lf 9445795929609149972560) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 13490004103) (lf 113260637192270) (lf 13490004103) (lf 13490004103)) (node (lf 855784546461073558) (lf 1117004865827602472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827019) (lf 1153037516237963332) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 9445498667844487168036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117110136283283) (lf 7379517368183718068248) (lf 117110136283283) (lf 117110136283283)) (node (lf 2105535) (lf 927851480844189768) (lf 2105535) (lf 2105535)) (node (lf 6778560549) (lf 9445498652451324379144) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 9445777892120896274470) (lf 3522845) (lf 3522845))) (node (node (lf 6509813785) (lf 138546786975772) (lf 6509813785) (lf 6509813785)) (node (lf 8634004080183119200394) (lf 1004407179904008204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999)) (node (lf 3260771) (lf 1153029265336860728) (lf 3260771) (lf 3260771))) (node (node (lf 61026049777679) (lf 1144001175226794014) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974708232082422267924) (lf 1099000915765919782) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 6272631656766815633428) (lf 8523817079) (lf 8523817079)) (lf 113262784528412)))) (node (node (node (node (lf 1597579) (lf 954852741804097566) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 900806793335734302) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 1153044111562899498) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445950812216) (lf 6936777493816350752788) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1155085) (lf 900803493189877784) (lf 1155085) (lf 1155085)) (node (lf 12819341483) (lf 112156629106734) (lf 12819341483) (lf 12819341483)) (node (lf 8389369885) (lf 5460866824533992112136) (lf 8389369885) (lf 8389369885)) (node (lf 70927023841401) (lf 9002857874867945439268) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12282159251) (lf 927825092565123096) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172896167502018) (lf 9372081013107238862932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 8781505956480817807402) (lf 3162419) (lf 3162419))) (node (node (lf 30239724216359) (lf 109957605818396) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 1004417075643023374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8657936465) (lf 8781496932788888633356) (lf 8657936465) (lf 8657936465)) (node (lf 3408249) (lf 8707800054874742849596) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 98966985670702) (lf 11074084997) (lf 11074084997)) (node (lf 64325524299813) (lf 9298113863140357341214) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385289) (lf 129756532932664) (lf 5973385289) (lf 5973385289)) (node (lf 16980599019) (lf 9002866873271107174420) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892837519) (lf 711652310450946072) (lf 13892837519) (lf 13892837519)) (node (lf 1126004373065121946) (lf 900818887963639860) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 942183) (lf 6936642379230459625480) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 9445795905419894161444) (lf 3219847) (lf 3219847))) (node (node (lf 972861642219094152) (lf 810734797835190300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874309) (lf 116007603994632) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080077512) (lf 6124985642184786214924) (lf 136355080077512) (lf 136355080077512)) (node (lf 3227973) (lf 1153019369732112434) (lf 3227973) (lf 3227973))) (node (node (lf 57727112241161) (lf 1135023662652096540) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297806) (lf 950357388916310052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 9445804899425009385484) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408255) (lf 9445795919713545322558) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208417415) (lf 1135007172595253302) (lf 11208417415) (lf 11208417415)) (node (lf 1098981675319459988) (lf 900818886352863272) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761931) (lf 1099000917242314812) (lf 761931) (lf 761931)) (node (lf 114852675792886373586534460) (lf 8560036937906308562980) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013756563) (lf 918817891967942680) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 918834385984782390) (lf 69823216672799) (lf 69823216672799)) (node (lf 1597603) (lf 8560036922513145774088) (lf 1597603) (lf 1597603)) (node (lf 3195149) (lf 8707709970787567370278) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663780156267462668) (lf 116553870016540) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7969930299079227113608) (lf 1004380791624548364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8389501005) (lf 8707601870102859120652) (lf 8389501005) (lf 8389501005)) (node (lf 3359063) (lf 1062952873400696888) (lf 3359063) (lf 3359063))) (node (node (lf 4093943821) (lf 1116979577059868702) (lf 4093943821) (lf 4093943821)) (node (lf 14027448521) (lf 1153037514090479652) (lf 14027448521) (lf 14027448521)) (node (lf 136905641205941) (lf 8781451897892126474254) (lf 136905641205941) (lf 136905641205941)) (node (lf 1135014318682636312) (lf 9445795942803289505896) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 13490135177) (lf 1117009268907638868) (lf 13490135177) (lf 13490135177)) (node (lf 1107989974220062870) (lf 1144027563506122792) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056403) (lf 1153037517043269712) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 8781451909986754379812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117110136283269) (lf 819738701508034584) (lf 117110136283269) (lf 117110136283269)) (node (lf 1614019) (lf 1135017065582428232) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1044909887320424456) (lf 15638241445) (lf 15638241445)) (node (lf 3277089) (lf 6936777505910978658346) (lf 3277089) (lf 3277089))) (node (node (lf 319523) (lf 927840484519739420) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 1044951121422778380) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 9445498654650347634700) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309929) (lf 1062977062656868408) (lf 3309929) (lf 3309929))) (node (node (lf 11142328850567594819598) (lf 7600869293167915466782) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704738771093) (lf 122606955462698) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114800375) (lf 7010501419716539875348) (lf 17114800375) (lf 17114800375)) (lf 13087014940))))))
set_option maxRecDepth 524288 in
private def p32155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53415e46ff82fe099410446f18a0a15b2193c2ff07360c9a186c2fd09e60fc4186419b830a0124128819a8ddb0e641c484888dd31ea438f46cf8d9e1bc2340c483074919e633c84710d011b2e17f83268d1f1a3c2c246c98a2214e2363c5110a6d172e17e830d0b961b0e3a087850f2d064e0c2804503251b0602e81ae8d7f1ea438546bd830a013428581988b931b0438744ed89821b243bd42cf8f0a1bfa123c5490a961222103c5470b0906a6270802503521384012860d024a09fa077c1850a1216cc0cd800d04310016002821b048d02463d58714800b00141a18cef0122344c0c28207032e00240d58273008a32ac13082cf048e15d468c84ed01de094c0ec8d08812300141678091048d081e00284c3030a06b413084ed1982142469280050aea13fc1b0873119fa347c30b84e3059e091c0488d1304e6081a1a1c1850532065c26184c520190b3e12381850302060c6778cf90532065c261820d03590a66004800b035e13340e84247830a06547fa8192812313b466085751a320d0c69283f109e633f40c282cf008a065c27f85051a3e348430b86bd01223424123820799f216bc10385c90e3e1ea43c8409199820fc42798cfd0caa17343c986bf0e5a024414c46bd898600140c29014859f001467e8185059e09841318cf9048e342480f8505032e00240d542cf995613b466080050aea34641a18d2507e213cc67e80ef048e342480f815d0a0a406c16787350d821e542e686110c2e347c2d6c5170a6d03be6608d2507e200dc67c80d5040e1c7c35e86e901dd0d0e0c28509032e0654005804504a632ac68481e503b23484677826b8a9a0742002c185000a3494284826b1a12094c0ca420781aa081a135c26b19de0d0c65585ad000a349428481850016065a2e3c6c30e4116b60c281d10a9a403a1a1c0051a4a0a5e2848269830a09a2135c0051a4a14240c281d9195609a60228196800b33742768cc119fa06142e38cf9000a099c689829d04d2347c27f8575032e3464013804507e232ac17b901884d3171c67c8cfd04ce344c14e8d0904d21944399426999fa06f4286861709ce171c67c82671a260a742768cc1052e14c419b87310b9a1e4435e870b19fa185c27384ed198206f428682970a620cdc39885cd0f321b1c37687970d861d04135826904ce1df42c083431a31160617f804d0a160c8a1a1c4ed19820cdc3988cfd037a139c5a78b4b05fa0c1401b834306720c3420d87610d961d3c3e085810ac634822c0c7830eea1434273817f169e14142b785410a8e15342608d2319de33b42d685951a361a1c2c0836b07611df62768cc106f21df468c82fd006e0c323becd0919fa099c68984ed19821df4690839b195600bc0ae809101e11df62cd873385ee349a398c3ef07e234641b3c2ff009a142c192429799fa185c27382671a26171c67c84ed198206143be86bf0e661e4c2e683ef07e2346417f804d0a160c9c0cd82471a120a5c69081db055a33ba14bcd09073632ac0ae82ce800b33742768cc119fa15d468c82fd09e600dc1f8901d1a3e185c81085cd0c9a001438586bd0e760c341bc855f0ae23482002ccfd037a05fc1b38005052d03be04880ee852f330467e829701221cc407786c70dd940860de87930d7e1cb414b501b89da3304655815d0a0a34641f885bb169a194480d8d26a03b171c67c818509fe065c0ca8045048e342480e901fa01e32aa80ec5751a3213b4660803707e213fc2e38cf9030a06541238197008a32ac684815d203216ec5a6901ba0360764677501b8a9a15b4337820d081e263a80ccd0909e60bf467e8d270ca218542e687970d861d0418681e503b20de46908cef202f15342b7500f83ca34822e3c17f09da330467e80d50b5e0994105871f0d7a1cec3c885751a320bf4279803707e2172418586110c2e0cdc29e8d1e89db061402484ed1a4214140cb44ed809233f40c290130436094412582571a1233e46928655030616bc2768197098613fc68f86170b8e1e4435e870b0e3e403c66e8209202b09840d6500f830606f4132900ea0270124808c1850325403e1b38005041540360d7801303a10ea6212827e87470ea423783a28e7f1b843cd873e9feb0114655800b030a13142828d2103a207746774575830a013428581968ae315c426285749eeb199c2b64d1b8302015c0f581a29a2f12141d04cbb99760d147ba86191f9933d602a850d034533ae04d8488997732ec68286131a0532ee30c86171a6532e620f841d0126025c2444cb5997232d465d81ef19e932d60fc81f1196932e66758cb903e6345a29fc53f13aa14ac5104ced99da07b4691833f1a3533b6677833f19d914fe296852913bd14f629f84c30a790d5e2588ff4869f0d5c1a78438a017154c2c345558aaa0742804c2c1200f192c32484e0a00b052401243678a1a06921b0c36708420d82801c2ff080a141c19350018aa2153c2444fff88b204fa7fec45902813fee3b58ff98f621d5a3a9c7590f461bca366c6cd0ea53fde258832d06da0f6c1de4ff5865a0f027f9c6470d2d162e320867e8b13162c26685888577116c0a041438aae122209cc143084a04e215cc2bb090e0ae27f8c197001607427f7c5670ad213827f6c14b02d511762cb85931f4910461f2841108ba0fd2048ccc1025a33f2046c08d012212227f5c0db0431) (ReplayFast.packedGroup 6 0x430625190c0a05b12cc8164ff388b6439a186c037061933060c48cc08d83061c36040ef849a03ba2aac1890aa933462598ff2833306140cc431f85fe0c7a192c2ff064916e61f585b881c30fb40704195830a06520cbc185032d06ce0c381b2835f061c0d741ad830e06b20d5c1870355103e1f3840e88130f9c204440d87ce10321bbc30306ed0c8617f832086470bfc19143bd89620ef20e8c18903a10efe25883be877712c41dd43c189620f021e1c4b107851a6e259869a8d2712cc349469789661a5a002c00519a108660c582189fd7062c7f542bb82360aea0b7c4b502dd05a625a816882d712d40b5469589661a5234cc4b30d314256175909499db061c6765121822a04ea0b8c4b502e1447e19683df06c944761b683a482db12d40b6511ba136187a88cc6690745445e1f0835ea22b133c29b5113892218d42fb90f4a1830f9c2f190c0a05b18248165111886e04f2887c23b04863a12886c13d028203d484f504d896a4132885c55b074540ee2e2903aa21301fc08b8ffca0770f9424f82cb2075441e3ad87b6a20b13fc29c503b8cb603ac81d5103889e16f48529101a142188287fc0b701760092852c44f093e429287ec36106be13ec28a8536a1f710d41b250f5888e1ab487a50f9851217e430f50f78bee1a7c31a849f059616fc87ac7af0cb543ce3cf861aa1e303f48565083830a420a31fc63f0c7a1382877c3dd073d1d1e23984870cfd1ce63d187468def1ce437b47bb8f7a12b43dd8686a1db409c31150eb8c0643a62ed862ca1cf180c31850e58bb618aa871c2890bf2188a205c4550815101e054802487e70f941f94315880e419c18a856e86970cac1a5505fa0be19e2870c18504b5437e3188515087143762ff862ca1af012408146c584b6435c12e4007800e1d9c362502585e24092205c5e708154036259900ca1b7071c66c50d987ca038c1fa50d78092065a86ac43502751d6e3b9875a99af34ac66b81b919c51d363de874ca1a71904868c2d50bb619ea867c64105aa4152865c4ad0bee432a135c18904d5433616e90baa19715ec2d4868b082f411c3c34271882e105413850c987ca110407585c109320fd2833c3e720cd406e1f3901aa18f0c441d1478b8f1a1e2a862c425086e18b2861c4a50ced40961069024a1830c542035021896a40827f6c4b51fd9102e1f384a3081542f608b84b502d2050409e80b7217942fe252867ca17b03cc84f50bb833e09c285cc7c30e3b1e3438e50b783920b023d7c61f04f309e43d750b5a142187a852c3e501ce429207bc0ff01ee0092859c4a30cfd42c61b684888eaf125c3ab42798f621e7a13bc277086e09e2857c6f50ee61eda3abc6350bee0f9422085bd0ead42563059094a15b046c855c4550279425625986b5212942a623884730579429e1f290a58b7a0fd2806c2f12019428e03f8ffc8eaf0fd43ab875b0f621dcc3cf87bf0f6e186c342858f0cad42867fc879ea13f01ec03a8024a06f12d481b509d8c6a40fa393c7bd0e4d1c863908726a137411c3ce475f8f7a1d7c20d50998c0a182427050978f861d463c68750a12b18ec34a50938bce128c33d5091822e41fa847c4b505e63fb2205c0fd0815423622585290c45414625682e120a1422e22283d90975422628b8538a10f023401250858c0618b2839c2d320e51dde39784c10f0a1dda841c4ff032941fe25a907ea10310bc21b907f85ca3fb283ec07f0a7141ee243867aa0f308fc74147298f461ca283bc55f1fcd41d630085fd09c141ce320867a8c8b12cc1768695090e05aa321c6450c861382838c043020241be00d80aaa0db12cc32382f30d3541ae1f384a1081541a61f3840aa0cf0c3c203506587ba0db41d0506389f215b2830c3e7080d1dc63b98770a0bf129482ec5471a31416e288905989f214e22e9c5d30bbe138282bc20d0571415610682bca0a7116c09e50518af61a22827c4b505d2048c0b5502b88b640aa826c149016e05a2395c7390e5540ce8198756a09740fc824c769208f1ef43dd50458c06048c821c20d04f541060a584b51fda0af408e8123043140fe25685fb05be1a1a81ec7b10f5d40ee3d9903907e91d663ac865b0f461eca3a2c34d0eae1ec43a2502f88b640ba81cc7a30eb140de17781231fd940d63d790338f621efa818c6470bfe12cc35b82e70d2940be08b813ca05b1444349502b823604f2814c5cf0bae138237ec7730df9409e3b887730f49409608d860b04f5408e31a865aa043045c7f6501f8bc24076229862ca03712841878408a03301b4385c70b0f521b4280ac5210a3e10e2807c5530b094036323860b0d2906c60c385210361400e26c84cd00b606ba7fac0430155349e21a835e9a4b13e429b4d2189f614da68cc4f90add344e22b843899fb116c09f4cf981b604022d6c4f90b5909ce0c582730a2e06b2677c5070bd933b628b86c099bb14442c24cc1812a0742655c04b02110e2e244808d071602aa5a7c6bf0e012d2e0558799871a0e742444797837233723cac93f113605dc4c1479381b61e4602181008f070cc4012477d85fa0fc41854401880204223bdc45108711dd627d85388e6b012c2028108836301840d846338096400a315c62b084618ca399c5470ad91cc60a7814d00491b7e3d586de8e5b129433d47218f7a1e7238fc2eb0b091c5626a85848e1f)) (q (ReplayFast.packedGroup 6 0x492611c82371c453d3e79e8e1d048639e27a6cf4d1e7e3d5430b8f4e9e9b49247a686151e6d492630c86131e79491e2828194a48b010c0845243801e004484c5241893a028c0af51cd8a26183a208c683239a10428a6c14b057a0ae48a6816ca47f012c012523d8d2e1a643048642a477123c25d523985da43fa91bc48f07ae12ea91ac049081d470e23991c3081948ce50285f913f148c6024804d081148be26884d70b0d48b62628586a45706cc304851d0d352b162b08563158948a623283aea44f14042f65223a0c2488c8345225a0d2418406d922380960402910c47108e60afa30fc61f21360ed290fc3750049406e228901aa43b11441b2521b8086011c20450ffa41243fa8b0c2bf22c20ae287fd0ff200b48240b7816d0242401290cc04523b5485e0ba889aa42b120c1cf5213829605b2908c425086a0d8a907c335017a0ef2906c177127d482e26a85f0a413051c08e816aa40f163416e857f1c7909be114826ea40b15948fe519fa33e0c22901c9c50d3e271a900c2e502d947fe08e907ea3fb187c13c865ea3f705cc49751f98c8e420434a51f786d606428fac219057947ce3528932a3e3190415e51ef829a08628f6c5b7043144c60909130a3d7119c0af4dc381d6370c0b18e3ea3d317e42fb89968ec71d8c31151038bf2440a880c44122020fd28f3c4d50add479605791b3a36605928f1c5650cb947862df85bd15913f0602487a78a1206623afc57b1f8118862948766867b111c8f0433987ca0ce43aa875d1ff21d7c367879f02660cf431046ef80961b2a208c5fb12010fde84d862286730f9420883f723c604cc37786cf0ebe1e9c19c51e386760d143af879d0c414126345904909754786220844f124d477e28a85130871477624683f4892b0f5424a51bb9252112458a50a1a1420fd283cc4fb23751f1e3e391dd20f23d228eec229045a3a823e3cec30f8e3ed2085c10b0975476e2828198a3b31ac43528ad0a3af123485a51d5992e195464e51d3a20e408a88dc5bf0c6a446c25751d18c3e473e81384baa39b17dc2fc8904a3970af42aa82b8a393002c0e847c7844a3d52395c72b0f8d471e22085bd092e42d28e2c5c10b7e24aa8e1c42502d51eee17182d1041a42a2085c7bb0ed10416085800d020947062de861ea37f085c10685f2898316ec26051bd8af61a2a8ddc4f90cf146e629285aaa36f18d481d51b58a9a1bc28d9c6fb076546c604781d0a35f0c0c24451658b7e459219cc3390c4146b63218692a357109421182e3208546a60a590cea1af0834867825d04b6036486b51a7808a06628d2c54709c1468e35b90dca343083432382bca33f1d0c384519d8a060c8a8cdc0eb1c754666850861aa32f171407582cb1c711d8e3b187a4a32b133c2f6519386e20e9a8c8c2850c3d463e323869aa31b0cb41dd518b823605028c4d04d0f0119de7f7863f0ced461e2328382a30b01fc09c5183890a0e928c0c507064945fe19590caa2fb02f4012517b864a140c1d251798a5e438a8bbc64105aa19fa8bac6b30c7645ce2ff86928b73085c2dc50d5884243528b8c5fb2259142e28586caa2df10dc0a0516d8ea21dba8b5c30507e545a6823874d0c6a15e41da84190765459e18285bb20c14596148861e8e8b1d443e1868a892b0c1c24a874507e542d685a83f4a2c7011c19151618b6e3faa8afc49701d217141fa515d89060e9a8adc06506c545462fb9150a2b30bcc8aa5157802a04028aac6470d291bee3a886faa2a718fc24450d98b7643628a8c5790769453e23283b4a297113c8a5514d8c9633028a5c29121ed452631a85f70769451e00d8100a28b154c0e846cd8d9a1eda1dcd00107720dda8a1c32d077945061b883a0a27f0104190513d8a0215b289dc36f091144e621a83bc8f0b04943c25119a0ce0c3c88c51378c6a195a333c667091144d60b7816d086e121c34d513382563402892c48d0b824492898c11d004944be2fb912d8c6a12ba895c14b02d144a605680d28beb0db41dd45ef8bea131c2f75127891a1ab42de912589763fec1fa44c18ab619e2003c0070981443e3058694a21b13f419150f5811e02aa866c63b0d25432e1b583ae9eeb083413b4cf588ca19723dec36d07791ec62bd82dd0d151eae31a90508f53180c31747a3865a0d723d0c03d008210223cdc31920c11e36024840c8f0b047c012478188aa443218ac3e706291de62a3856e8ee7124487a47678d4a432a2e5c4f30b951d962fd90cc8eaf1a943ab46898482443a343c5491ee90a660df8cf48417062414c42098306082a0e6c1830411068e0bf81a2834f05fc0d341a182fe06820c0c18103990c2617e830886170bf418543f787ca0fda1d8c4ab07610fd61f283f487f30f941fc44bb895212ea257c4ad0d0d059625781648d0b12b434443b5895a1a121d9c4ab07690ebe25583ae832312ac1d9417d82fa06423b1c7730ec51bd63b986f48dab1e6c36a473d8f561cf2381c7ab0e051c663c6871888371e8c20d47618f461e82392c7a30e491d2e3d8874a88d31ef4234471b8f7a1c6a39bc7370f011d0e39b87428dcf1d9c37346d98ece1b62397c7850e5d1bae3c286ea8dc71ea437144c18ef21302234c76508d1106e3b0841a8ec71d8c20d51238a1a06960bf81a4a11712a4845506788a2128483350e7822e05aa345c4ad0d15) (ReplayFast.packedGroup 6 0xaf42668b33049603340d693269667023c0e884cd14fa41545eb81ad257a2cdc5994b2f825a04c45974bd7811e074426684c5035a4af41348bb896cf07946334a7d96ce29f42a681d100260b8c0d54b6794fa0d0c5a2808f05c64c6a53ec4b1096a4c9453e80952562330406084c50012065c5a24a7da64a0bdc235847908ee10c420f8a7d168a153415681d104b2096c00593230a02050485180fd0ade034419283a0968b2f5c5ba8b6703c22e1253ec46b08f210bc218841f265219f45a2813d0282092c12b930d04fa18b462f92fb17e22e945fc8c47191606f453e4bf1a49e47540cf8bf50b362fc28eac4b325c22a3a5a2c46b08f219f497c92b923aa4b8c62f81bb0a124c245a25329831214142a68ff0a64b031417b842f083e4c943188b37019a4c9e218841f02822ccc95c532588d6023c13584790cfa074426b84d5098a0624156842d0862107c36285eb2436065c12c80cd00c603da991c5010a9a07442b6801b2126040a990c4d503a14c7e047826aa63b062c0c482c08ab31564270429982fe0a6298dc1ad263313340e84be7801e02aa5a0cc65183e076c64b4b33966603345f38bc5036e2d025dcd31917722f4c0da8bf0977306f40e18bb8a6332f9c61e81b917894c5e27f8196a62b011492c5313898a065a59bc4ff04d12cce0668b33038206d459b5311983e07545c7530f8a2e06b2986c4ff261300fc0cb4bd797ae078c0ef8c5696a72d4c9848bc4a6171c1c36c8068a6132d040e28c3ca60f13342b74bd7979207945eb530382ae05545b152f9a5f212d49818a45260b05e4461530382e605d44985301948a4bfe0b98930a5fb145c0d952fb896a2ba450b817513292fde25a8bf711314be625a92f79156253c0bb89c496672ccc0dd8bb8954715e455152f58a3a06b2927c4b3156a2ab43538ab095672acc3588aae97cb07e49274b93972607dc0f68b9697272e4c0f98be4a5e701740d552f18afa26e2977c57913d94bb60f9858918d1493e25a924ea5d7058c4fb52cb913205dc49e505588f611e482a4b5396a6071c0e08bd296a72d4c0e18b329883311432a8c4097ef4b2c49e4b5797ea19545fb4b4596ae2d12974c05b035d47568ea8c34a5cf016c0d54b5796ae194c5ae52e580b6324e28b81ae98bf324c62f8c650c9e315a8eacc410ca6311a649d1d50ca6194464952e397d62fe43298bf494fb12c425a8a5914fa02bc4f052df896212cc52992df14b54b8697086a30d3e2a12970ca8b0d4e2a1a96fc4b10966294c2be8a7e94a715ec2bc8a52a5bb055c62d52db80a601a2535d2db13c60b6c53552db85c20b744e952d9a5b22e5c0fc8c18a5b307c40f78ba2969f2d3c96652bd8862107c95e52d7835e006427052d580aa068a969c05b25a314740d752cf80aa0692966c05703ee068a965c17712e54b2625884b30b114b1e09880688347143c0d152c5896212cc2a9851d0b194b0e543817513c14af609e92b9a5864af495c8960a58712d4961893aa57b05cc95e52c3896a4b064ee8179115d4afe44b92bd82ea234a95dc96112764ae60bb8896a56f147436052b588b618c268ac233046e3a7a667cccf0386070468a4ccf9d46071c667473f80660c2439f80a4a567018402e83bca563153466052af8a8e14741db8586a55b0d542c04e1da55a387411e8e78a55b089c1128dfaa1d31ae487452ab8afe1a121d8c32b079a0ec2954c57d254f0f440c852a58bee1a941da4e7d8b66086213ac275046e088473e42759d1a08ac79c40dd81ba09d410c4aef87ae2bba951c3cb079e2bc2577c3d107b22bba950c45309461764830529f860e0f547e2512f8d3e44ba8a9c4a522a54a761ac84fd00820c92314c4f90a0218a294dc445079a12ea049c0d90126009294cc445252f124425d529580ba48aa949c12305d205ba948c3d10af24a3c1da8415083212ec8b683aea51f1f0c3e287510ee20ebc20984baa51b115403d80fb02754a2e22283d902154a262d786fe8647010427e835906454a1e2a685050add4a16295852914e14a0e02280aaa50314a43f94ecd833e0b74766527f82f222d293ec951249705e446251fba496290c8fd89c2a497492c4a6927b82f2230293cc28315cd187e2fb861ea4ef221442e883b108e49d62958289033e3b3a67fccdf1d16397c0dd8cd299bf33fc0da81c119bd33fe67f81b71d9d49ce3c5876ea4e3128c25286caa4df140c2838678a4db14ac4ac4a5f8a52297a935c55323613bfe25285690cf9399e01e80809adf0ef42c34d539aa6399c77f81df1add399e0e981d51b05354e7338e7b03b2354a927c1631ce727c44588179127935ee6bd8e9703aa36626bdc1d903a6356a6bbcf131aee077c7374d7382c614fa6abcd7b1ce635cc0eb8d569ce707749274d7b9b3a3a6c0ea8f169abf357c0ec81df1ce5357e6bd81d31abd49a676e8e5f03a63b22933c0c5019e0ef2932c00b0036040a931c009002a040a930cf2b03a63ae292fc01f002202aa92ed25d24be3c740ec8da6a4bf076c0f28d74a4bb3e4478881dd1b29496e442852910d1490e2829243032d49662828196957721a41e7887894bb2aec2958a5c9dcf067c2958ee6a4af14240ca5255a0f214da929c6b524a30b4c17d524f83c639aa926c17513f1473e8e78622a49705d40bb88a8a493006c0844f4f9e9e4924740823b1bf1))) (q (q (ReplayFast.packedGroup 6 0x1fe43fd80248fdf1fc43f7802480e714a4936407180e20004039461d8c3a105431250978bee15e4345909723ed4bb640a881700494bae414882b00494b8e08c807902754b861ef9142a5af14ac29488caa58b061c96b52918d524a4224ac43f092945a63509168a24b111c8924ff183123fc2951c3d125454a2611192888f6317ec3d8411d823a05a268ac23b1a2947e617991f8a3770cf48dd51a185e246823d5c6a10f553cee16b8f3a96ef12345bb465f8a0e197a95ec5111a494a0e0479282a57300fc80851a985de46a28afc44322bd16de2da84d5099e161c2db869a8eaf12b43ab4fc184ae3f02860c451218149a6320925b85aa424a92cc57924521a12927c5f7095d487e1e083bf066a487a8ead08b07b21dee3b7878b0b550ee61f3877a875f0f3419583ae812f122404b83b88f5f17dc3d79022a347097c12c85b30bd5449e0a584b50c821294244504d822e0504826909e9eb30dac1d84f459ebe361c1c08f589e771ae42ed86789103220479d8235047e3a3279dcf5f1f5e08e474d4ef59ebe088c7d74e7f8ac2158c43948819f0e3af41188fae90ab14ac7ee484d910221342de88549af713442648536910317042df88808eb317143ac4d77887a125c2de86ad0eb31d641fa4d2b8f7e40f432b4cd78f7e40f48114beb99ae2fac0e381c51d1d337e26484d7157615b2634c5ff0d6e4ad25cbc3e1172d319e17f84db09921154204906101fa17b262fc45b234531367a78e2d043e381a620c431028130662c283c2982b121c33e4c1185a6303617182fa97ff15f42bc884897d734ac77a81b71d6d2aee5cd8beb0022135c00f84d10992006429b819703a206bc55d82d317f22ffc2118425181a05d43f488012502337c9348cd303763a2a606c4d1003206bc264853709ae136c26f883b24ee191492d8cdf04fe0bdc75c4bff97361324268853717f200640d78141023649dc0ba87f10fd22004940828919be3a2a5fcc2ff06022fde22c836297eb48447fe4abb89ae007c0e884c90022065c5cd83030602033403f80d1018e0ef41698bf515762fc25fac1750fee0f445f8cd7b1aed2fae17f801100464a8435c8b9b08b62fac21b90e90c62042409c84d1099241f25f5cb9b0d72116c17f92a10022008c26884c9027a0504084907d21c92e6e5cd8be582ee05d43e4486d831a355c0f08d5e85630ac424448638c8219f21e9c86d07920f4c431486d90da0f344304b9785fe0c04448c07f08b20d7a322c69d09c22e4c5cb86af0d52224432284e117ca201c5f5817510652fae16b82e505f52f96818925305da209c5e5c175100122465cb84e1172622425dec45308112e8e22d83e90602180c08d843891231aa4357869d112219164478893100a17fc0ba817910561f7c08b864491232df435482ff0022008c4488807254204240ba8179106640bc3f04b9789c22e5c42882d11726221434e9031111a1a8444485db0cf215bc25290d2972f13845c988850022086c0cc8b96973f2e7c5d18e8f044a3d825d1c21f043a3a725cbc69d20622234350888905a60bec446821b0046006417188470b0a06cc42e82190af62e5c5cfce7f1e7608c47a24b9b8fb605cc3ff4b97911a211c2c2857b172e08741128e8e972f3d841328ee097271ac4352888d0d5622245bec2e724a50dd605c837507792dde21e84ba8cbf101419246598cb2118432f4b758ac2169a5b6c447224d2d7e04a9144864f011c28183269683307c0e98c6494fb07545ba462988f611e453e862916770b6415f4b338012002c060462994fa10c420f86291666300c5cb8c07018e031406582f7167605045b68c0d183e2ffc09881570972229a599c62916660bdc5a080c5174a031425884b3019e2e7c2c4859917452d065a081d91736319406592c9189a166462d4b41896212cc5af8b8f01962df42c4859917112cce6248b9d018a07645bb4629815a29f4216842f083e2d0459992c9179607cc5c98c1f18062f9460a8beb177a077c5b68bf10c6243a431485170ada15c429c900307360e5c1af4bf18b5a16546084beb983e2ffc2178431096a107c2828b91032e18c460880490c3204f48fd4be594fa2f2c0f98591183d2cce53e82f71666301a5a0cb4114fa11ec23c8bd985ee0afa5a0ca7d17b2319460f8b4103b2074c5c7931517c12f6623c84b308d62f6433d85db15672acc35486a515552f665ec84b3155a1aa455a4bd989661a843578aae9797306462d81d903a6076c5c48bd9262a323a5c8c51709fe2d5e0cb8009035d2cce25884b325d92cbe0f98c6894fb29f4597854d03a2002c047925916662f2c62481df16ed2cce597854d03a2002c92c808f25622ccc5ab8b9103be2d7a5abcb2f259215340e8808f001649645998b6703f22d5a5b3cb8903be2f625abc4b3096a4bac0b184b1096a4bba599d2c9256212c425a8b9b18b62ccc5ab816325dd2d5e25984b525d52cce0fc81f518b64b145f54b2f965e29f417d4b2f94fa2ccc5b38a7d08f211ec15e8bf1257a2ccc20f8431027a2fd40c484b1085e12cc25a846b168a0d0c126867f25f22fe42c486bb0c5e13fc9868ff1032e2cbc0e7800901822d5c5cd8be518b52d5e9818b5717ee067c44e4bf9988230d25b3cb7716ce31225faca7d20a92fc65998a7d168a11ec23c8bd784960af2599ca7d08f611e404781d120aa) (ReplayFast.packedGroup 6 0x17b2a1fcdfb045e3a423d1c3db0f4539467288f8d046e3b0aa1ec0d9020150ee1f383eb0be550e608b912aa86f17e414490baa86b182c34d54338766064420c914ea863045c0b74eeb85ba067c775542f868a0c22a16ce271c5a08fc6fd542b85a6116c316862b0c0241e4a14c437214614e285ec4a30bb241ca826d0bd028e41322abc55703a14c6e13d860d25c74ba40a0512f8922111c2fb86ab225e042c69587c10b3a4e928eec11b0c064c6a3cdc5dd08a61e6a2dcc43d23b903860a680e08ad7181c2dc4389871215aa93bc45925c504760a3811c889b35ec93b4339889a0ce2945c6a92515475e22091d6a0834efc8205427a75a0e82a10c4532841509612694238b6617caa10c6b90bb24212a0fc51d201d5076a0482bca83714cc197835ca83314b48ea541785924ffaa0ac5c5273d2d9e5b38c5aa8273f049af867ea82314042f9540f86060bfc1d3540d8cae08d432e540b8c6a1972a04c3ed07d60862863c3e1218d4966345841924b12b5e35486af15ad501e35486af127150161438764a8071aa449b4b278d5e1aa459354018d72434a9ffc5610cb94ff6229906aa7ef10f49fb53fb87be482a9fcc37101392a662e08a98a35f0fa48d753f78b7647729fac5290b454fce73b8ebf03ba358a9f8c49120454fbe1f585f081c3085407053ed86da0efa3a0c6eb0e8142c625890b0a7d70c6c20453e986da0f6c8c653e78c160bac34c4a6585260a2c5324eef831e3ae268fcd1f1d5e06dc77753e58a5247529f1cff922d546668cc83f49a4f349c85150878856046484353e1866610e29efc2c724814f76297828f0c451d162bc874521954f6e025835ea693123c9a453d9831e3a4a850c447091a17048509378a7af45b425d53d5822a03cc09d53d38a7a3d729e8c0e707e94f3e007802102014f3604680aaa797140c365465f8096197a9e4c307131945be211916ea78f15ec4b953c59fde19fa995c0f32655438e29590e2809f116407d804ea78749cc2d453c1918e02bc46753bf8316062415c50b38bce42ca9dec56123f94eee9078730a7730a3c87b53b7850a47f29dac11b214543b625d852b0bf20a2487650bb82260b6c85d53b38a06140483051918b7e46429d8c04302054ebe8a282b8a75b140c2b647bd87ba1ef29d5c285051e299a9d4c4cd0ad94e9e0898164a74b1d8430d5033a25e40cc85353a38ac23eba9bac56126ea422a9d0c4d90ad94e7e16493888eb3125c3ac539d831e3a129cdc3e1061e0e829ccc7b70ee2422a9cbc6bb05f54e5602c8024a38311048e0539380f604e28bcc44b22f14e46015817ca71f26fc4d1830713594cae0a6932aa2f745ec1d040f981f204e2989c045011e4c4c0e843198bd20c64207538d86da0f741d25375a6ea1daa9c5c43502814e262b08658809f0c5c3d0921b2462013a8bfc1d105850f1e1e3917ea14f125c8534077861e11443c1807706bd4e1e3d9876126f129b6295852914d94e1624891d1888e4742677c40919de41a29c1c78b0f690d26294844b0ec20d2420c908ca6f30a3c9bc4a6f8a5229ba198c11906614dde9bb8488a7034dec8f08ace85e3182c178918e863f140c18f537f833e2ab29bec32d07be4bba9bdc21b23c2170458b53798a5618729bbc64719d60afc1bbc55706ed3e5e7cb83811b312a4e2df85bd15251e0e1808782a6eb40f432c4acb8b7e2b2a8b3c2e10ecd189636f86d286931d8439c862522ce0d223acc0e90eb1406614c80552031468e12f850123454dce2de865aa6e3182434d536f9fd60b027e2c3cb015e3f1237dc3cb015e059437d8fc4a32b130c8ca536d9ec608f47484e1d9c3a3a1479a822b1c4d4dae26484db0bd94da626484d10a692b2e2de8aca9833134418084d7060630629b3c4cb09a614da9b2c289157142d622090b48a170134285502da05a49529b1c4c5099a14da9b0c049033116ae2b185aa86b70d6c29e535f8092476a1fbc5f707ee493a9aec4cb09b215ba1fbc52b07ed37ce0d581ad00be40521dcc0c51f7e058c6f9433186620ee28f3c4c723cd44ce17082df1535330e661913294df14ac5374a5f8a56297a886c35322194d6e06d82bca14f1104853456b8a06152c2b55359898a13542f64e4599864c340968e449a5718d4695510f85d6443a9abc4c509aa17aa9aacf7f1d1a07146804cc3825a04c46615345a68a23c414788d2a6a7141c02386ca84eb09d47158e03043e3882695cd2b225d4d4620f8488a69f1404281840ea69b131c26a856aa26744cc715534b9c5e04ac682534986d60f242bf9347a51e1a2a91dc3c9247545f605c917ca23717dc88d534585220a4c53052058b7e48129a1c2e719a14d063d69047213935de0968d76a67f063c75043a988460ea299ec2e705f54cee1739154a6730bb405f816ca66f18d408546ef8a061bba905c32d06e946462fc919099d712cc3238ceb057d3f56262920a862b19fc22883149f8b15f48fb4e419faa39041f88fc4a30f11848c353358b7e157c32c427984f2195a999c08f004937766f58dcf03a63772998c30107d210e2890c45501ea4482997cd25265b13e4983532b84220382993c41d085604ea070c11501c14c9620e842b027944462119110a6470464031531b8316061c13e52fb9f1a38bc1f88f76a5f30cc40314bf980fe35ec5fc52ef86ca0d7c27e86caa4db)) (q (ReplayFast.packedGroup 6 0x25ca2dac28d273908a67b28ea1036a3b920adc9730c26056c2958a5482b752d410985bb05ea0bdc1148a9b0bf225cc2da815502b60b341639101155a2a549348aa48b6b3d943298f5c84530bac557811b296a184417b90a30a7a1a947c242138b6a084c11482f505ca21144f845b585ee3a7c3158aab04260bd4282902d0b6a09ca816c679155a40b47b28f8d0caa3e22816c679155a1a7ca164845908a1b140cb824b007e40b29b6d4b712e540b64b98139296d3a7e10984ff04520bd4422930d0d8a092c4b981390c272394172817313e1084e30985b50c260bd417b82130c562aac139c2730c3218547d442739f6a185c7d542138c2608a417a825b05ee09cc1098ea11dca06d452a421384520bd412d82730c26084c17b8a551d3e06d48168ee29d3f08a417a825b04e6184c10982f71d3e40b630a8aab20622abc52a942b108a1a84556936d0cf241e4816542b838206ec72b536da85606d466d936d1dc150ae6668e9d26db03442cc8650a05b14442a386448ca33b6c0da8e968c9f1a8455646138ca20bd417b8f631eca184c7ae822904b609cc7658e850426097c06d864f0ca62aaa327c64f1ec6184c7ae84f9205a211c422936d1fde180480e944314aa040c0db803d19f54db64b98a9f0ade028c2a38d871ec2033c2cc8f5aa05b2ab42b686ab0d4215242a38aab22e62aba327c64f1ec5194e30886a50d5640b2328c22905ea096c17b865326da1944556942b15561a94a16c2e7155d50ae17b942a8c271494309862b15554db674981d3055a3c3a329c22905ea096c3298e90a05b2ab45578f4d8c7640b2329c1d3055a3c32114c2f5152a08a4a5e86531e9a1a26a16868926d93d36a568aab29862a52329d4ad15562a54a6182f5152a52b455582f7248e194a114d4ad15562a5417a82f7045252ec47282910ca6420c9af94b31e9a3d8c1178e26a9772a54a5d865329870a3c52a54bba6be4ae409c46538cf22ab432985bf1f0d08a654a82f51e7a52ec1148235298308fc73c54bf84523cf2a5dca9505ea3cd4a5f54ad85ee18ac54a82f52966420ca5d94bf295a52f479acf35044608e473d4f359d0a08b479a54ad85ea52b471354bf85ea2a54a5d8e391e7a52f610994aea97734543448f628b6b0bdca5a8aab0b6a2ab4a15c97305ca50aca5cc9f1296f05cc47254b585c62a6c1448a548b6b0b344b942138b6a084c54a94b3858e25ca2dac5b5155616cc26794b305c6084c54d8285152952ce55582f505ee3d947b186131eba3494327c6791ebe193c55645b58b6616d417b862d08ae18ac26784c70a7152c622b85388ca716fc7b186531f1952be1718feaa95b52b4472902b15360a0452a54ad851a295262fd2b509f6317aa55c74d208e432c20c83b4a9531aa42fb9026a94f180c13d54a5823609ea9ffc49f059a4ffaa51c2c9051e3d8aa50c34304b5527e171949d85a20beaa4dc6b921c9526681582bb007a04228f2c4c30a2e17cc31750bb850242ea776c32b23c9024e049816e98d731ac6f98eeca92f0bd417c8f6ea55715fc1b5928f255550c689d84e080b30164a1850438c06410aa4ac061035d524ea1987688c7f19ec315862d0a2618faa48c6b9291f3d24750821f1ec901e608c80791ff952367d88ea12917075c78d54898bbe3d1e27c862a9d0318d435083b49c474d3c2079069073611448b1455987d20fac23e847f0ab1173627985cc9abf13f41924b4f86f60d0418446c38736405a2e6c3f10efa1b0c2e64241836206cc02f8438847b2d3c0be4227844e08f46af823f044a388a113cf47044e3a7c1178e7a844f089c1208e809e8f37e46fe82291c0d357e11e8e1f045a38e211ec243047a08ac7a34d579aae357c0f281db1aa1521e27a8243006a05f238bc0b50dce1c5aa42c4eb02f908261328208a90706d40be548188b21e0c012807906bd5186542946111aa05e44b145b981c616e2a30d4612122277aa3fc2ed24a54966823874d0af250cc0b19258a28301fc22c84a1061e406c1f0804f06be03d43c180a72281172e2d785ca9c4b389411b822b1e7d3896717821f1c4903b606a80eca8fb51f4a3f8e09044e3a0aa3fc23d044a3892a3ecea11c7608ac7a4547b9a220d147cd5479849e3faaa3bc73d0ac60c22a3ac373078549de0048015021249da3a2c3cb0e89425e1e59096a8e71aac57454718af250caa37c48d091e124c4d4546b8d6251aaa36c9e10abe275aa35c6af151551a635686a71399519e0ba89d2a8cb4bb40ba87eea70b1ab49c2461d9056204c40b8827050a18728e7c49d093e2c22311c447239d187622384910d5a12ec3b687610c4618742df9232a8c351844b154638af63baa9c2c5bf270951860ba8a8484131afc37492cf097e0822a2fc441088e2b2202cc05902d5409e22385292116409c30d409388b601660a0813d00b200f4049545d89fe0662a2dc19f14c119d61f683e70211199e33a8666a8b3129c24454578d361aeaa2ac25726c1514e0299451805201b2a27c4e905325136184873d0e194a56179814b0c8e12cc9bb522b8296191c8368b5f057d2f5e1288bd682e348ac94a812102e13cf6a268e811e8e08c479e544da89a3a7c10f8f62a89b08741128e90a8671d348239432a8970ba417d5449833e07faa23c54d0a920afaa22c51d228a004c0d7544388b618b2a20c5f3177a) (q (ReplayFast.packedGroup 6 0x3a043e2877102f2422c3e58b971031548e41987e50faa0bfc00884d7004613444158e9125421ae425294010b06204c084857901d6393a43cc2ff0022008c22984a120c221e4a7ec4a117791f7e26d84df0992135c26886448fa31f5418184d707d2134489388010b1a1f4484894fd02f21f7c35187e0a9fb201435188068fa340dc18183e9224e53f43e8909102f21f3a3e8c30307d2449c81b94fd0fa24244a9147d18fa242447dbc1790f991f462fd8c8705ba15fc1d7817921221f4417283d107c23edaa7ecc870022008c00f8019100a0f4440387ef0fd642442fd863505ba53f43e44bcb8fe611245cb87c8900317fc917906c8fbb2f2c4138801110a05e484887dc97972f2c442520182964802a92c6a32865548e0bc87e0aa4316f443e551588a2128c17f801100461024a329060906f14a42958836a557222443992ab1125542e3529514878f48dc8b683c6a9830e9c067839ea8cb179c08050f39d7e36f40ea8f2e983f075c60f4c678942319a32dc65b207a43ca6abc1b31aad50fe55d88229e9f05dc3f2422b84563d3c111822d287d379655d88889bbf2e6c4114dd582f21f926abcddf1bca09946ea486d90da355a8d7cf3d235e530479a51af9e7a08d479a4e9185fe0044011801f0032208495092ea990f3a443ff849f093246ba435c0110046007c00c946490cb0bfc43292a110d52e8e26884c902362e8c851883b0a7221a42968c869d23124474854fb85fe004426b84d109924a8435c856f1e76542c888813920fa4ad2748c493091a3a428d7c2ff11124a8443e4e9185fe0044011801f003249b4950880490f3178408047f78c821fda40ec5e118991fde25a814b235d1f563fb887902ea05e440e90910fa9313622a94fa84573d3c626822104563a42a8fc4d1003206baa8ec2eb05f54cc630184b502464cc2a8dc47f08f210e2a8cc6c104fd545e6aa8d7103ae363a60ac473182954563588a88aa27128c830551185a615c2a87c50109c15436123906290ff0124128901089cf08e443f420989ce0d1410450fb9ffa116487d54258a1250929fbc049032d446e07193f6a1c31a7c88d50ab81fa42aa362d0e10d89542e0118108aa1305fc28784eca7b30a049ec4cbfaa12389c0988cbeaa1304b40958cfaaa0f04ac6885505a3960744a81c4d5043153fe29594feaa030a2431154ff87a2188a6a3c15702aa351a928c2e524a153f6224810aa54b0f442bc845ea4530b749a4460786560f3c2bc92292549085e303821704f553ee07e840ca75f526410a94a6a3af17042fc828523ad468616882e705e24684106814f275d533e07e94cea0df010c8378102a9f3039c3ab510785a2441aa74d4e9227e04e2a7bc4230d2548c691887a69bc73b3c6f181eb1e11050e0a182c2a9df125ca7754798b6651e2129c25324ad501608894048e5b18f439691e6a9eb0b5ca2554f38d3a304291fc07f214601e409c8115247d53c617a9252a85f00b4a174eed879e3bb2a77c43f07e953b6a158cdaa9d70f841d254e980960c8234cc1ad25ea147c34c54e7835a4bd430490cca9cb06b497981ab09a2002480254e3a48e495c33c5235a4ae48d480854e18a8e44f2a6fc6d500d144361c9910c8717011c1c5516389fa458aa6ec08903e60eb438bc7170301536e22a90608efb0d140168563289d082601b877c81ab035410454d980aa14340df81a481e30fc4078547780de51dc36954d7808246723a0c4d50be503c63a080f0a9ab094c3d354d38aea103291ac04d2469524e301845b1fe61dd431651e38c1609fa22fd49316ed0ec63538447079a117c1d8874d0ea21da43e184bb08c2493a22fc4470bee119422f810a84e31ca4138514f893e0b348f143afa53615fc3b4874d208e453c1d750dd88ae4372a68c5ff22a9507625294010c82449c16982e528394f4624c93d0a99f17849fe40f781ee41a2a66c4a30911532e15c82bf029a39f2a64d4470add4aae24783c92555531e17b8f1a80ef5314242847307c2406c9cd914101b250f4053807701ed5316242847307c20c4c05483a081870db47fb832d0742030c1af54c388ae0d92a2ac3b70b11510628494550572488412685b30d7a51021a8c43906a20502a5ec18b030e09daa5dc96712a60b8416e893b206e255aa5bc6a90d422a1aa17c4e9285d52d60a5864705e60afaa59c42d084210d421391df06a214e2a56d4ad1cba06fc68f54ad831a071468f5371835a4bd49b854a189420c3c1cf542d9f663c6c0f68ee4a16b170485a54238c06116c7f9862d09f6508a9d4c11501e6414a9c8c5c1052242d2883c20d05c63dd4a5082b895e7441c5795357831606241615269a20e2812579caf3140d214e4268852a20f441c52485c51479441e2df85c1147d44061a2873e95e716f45004a6d94da51842968af2a10f0e0439f504589864ea2447d357227921fe27a939090a721fc42985c5111d2a662de85bf14012a4e5498a99155140b608a90869d3f15ec2be8a3885df0bbc82245138a26477c1a7832508a614f2689c5390a6e180c689445d9d3e11747ce858f1f3d3a7e7d08fa70b3a3eb2422c0c502d1184e22984a30c7d084e88390a682b70bd4109815b15560b8c4228aad15360b9c55782d90c25211652a8a9b0bb6175c54a819512e6194e140818f058e3a12309c6350d4245c43df903d27fe) (ReplayFast.packedGroup 6 0x6a218ac4a306290b5616a90d6909311048cc484388964f72420c6b127c920ee2279164906f053c67548238d3e34aa40cc6a5212d201e355933490031a8c9f847f789424e6a128c251009204022d4c5a924e62dda3f9c6010a2e4ad22b5c6490ad51f8612994d28fb73f7c75f81c51a5d1f560238327073648748ce47d3831e332c74581bf1ca91f3e4bb8aad02f223a23e6c4a127d51f2e79c826d1ed11dbe35b85368e9f09b473c4741896a1224215816a8d9f13143a0468b8312002c00f8095200919162fd928a8b1b350c6a582231a81137e20684a68957180c35d445f9b623f5c0f18eb2889b29844aa8179119110664c389830d4626221e6c12d05290ebe4aa819f12f50d2e263911486730b9405f9212839b042401281190f0103261a581cd08be03241e687d509ae13442c686110d7613442648bff17f214dc1d740c988be0ce4064834b0c22134400c817508322144812844c88330ce4064817502c21f5426b801f09a2006410d80c10b0e211c17880af0afa10621e6c1cd06961a741e6922f2685117e5cd80c8879b0f3435686a711250f36444869f11190f26a908888875f20dc7f043398ffe073440283390fea1f54064834b05fe111c35683c924761dbc3c58b9b075e428c03f92111cfe46e21d7c6ad0fea111c91d87690e9a0ebc26f433981922e6c0e688050ffe0d2c06486110faa004426d8023003e132400c8c670bd649b42de8b970fe60f3419c83af815e1faa19cc61125024da47e980cb1be1073655d80c882671c8c0e640c981921a2c3ed87ff075e04cc22f887d01ce004401181030faa135c26882e528fe223481b885d240e211a099c0c90ffe1a2c3ed83af06961f5425588890c8a21f407385bd214a1d74367844f05fe0c0481b907f10ba109408685f90516440c19c81330a4a456c434464586961a2c1d786110c8911360d9844c87a73fa41e98fca8d1742441d746078e9e1f0430340c9875e424406443b5a0c2095c204432b8496093420740c985ca484c056908101920ed41a586110c8a1a2c19587cd109a1f2c3ea84d709a245642c68bff1fd11f3617282d105f60324172834b0c22484c0568645065642043e5c34b0c22135c26886bb0b0e463a195c3b50faa0c0c1f4912728fe51bc5ff832a8d17136c26485eb0fee19ac9284645829641fc21282e505fe135c00f845f0c3a0b4432240c986960b94909907f084a03243088d7a81930bfc180835d01920d8a322c68b0f96191420447cb85a2093c8e5468b85a20bfc26b801f20c219160e892208c3b0bfc008802302024dac20644df8fe63d643fa445f89461fda1e9c3f11c9d0cae1a5844706560f4c9eb44158ed212ea1d9c41520d90cae3ea83d323ee0ecc1958860882b10dc84743b586961a9c356869d076a494444943b58d3a47e21d7c3af0f96375441143af875e1f5441183d106962e4c1da8415106615e422387e509264f0c25d4415876a111c0088023003e006480692ed0bf21f9424984bb0eda1d845be8414875f0ebc3f244159056111c30882ff0c3a186c2dd85bd189a20821d7c34b0c220ebc35d87d510460f4426b8b93088e124c25d876d0ec213442c380110046007c00c82f125da438c40543af8faa208c1e884d706962e4c223849309761da4823874d09a205e43e58b7d1066160c2bc860710322e5c1d743b58a56202a1d7c81b0fca135c264856f24be158c0518db886970d2c3ee83af206222321d7c34b075e208c5cd834b075e208c3ff8145076a18d434187d509ae134420a869d0b0615e422f885d02260b7c3e887c50dfa0594057884688bf0d2c5d187dc882b0ed41a583af082a208a20cc4db0046134400c885d0432355a20ac6830faa135c26d84df09a213242c18cdf0c8a15e42b08fe4876b0d2c1d78de510450ebe1a587dd0faa135c268801902960b94818904f111a2174423858d036615fc775883a86971f741a58807075e1a2c0a587d506d6135c26d84df09a21324400864521220b940b687e1109202b422492a922da48da1d7c7dd0696201c34587d50fbe0f24247836b076a0ebc2fd8579268d0ebe1d7903710810ed616c83af0792123c90990210f9a02b422484bb28e21da21d7c3c9091e15fc1da8635082a4d241d782d905ba484c056943308be1da4432923b08ae112499890210f9d10561e4848f082a106425d916d21951a2e3ea8e91206e2164400884310ea15fc16e85fb10e6321c34587c30f8a1d443b884bb082611241d987d3015a50e2439c69d0d4649444394e9187a21f52643c48b08c212443fb92aa900f0d2c3ee8c87100e05d43fa48078fba0d2c8188c871d2205d44034e918faa1fbc55d81751009321e3ea82ff0022135c26d802309be1344264881b0c8a40c42c188330fde15e44158e91254253ec35c87cb0fca040c0738e4e97cb01fc1b14bcb8d720bea1dac48f06d64a3ca5583b50ed2105425d47ef891e0dac31a929086970d2c3ee47d18af217ec1da434b8fde0d2c08d860305c6547c13f434b97ca1f443ef8c870fde1f543f28bcb172e0aec40c8065101611141e6929b0eda1ce4296834a979705e43e547efa0621f7c3ea80110046007c00c8c872a46549c1e888070fde0b7c2fd95290c6a042c2228bcaaa532aec402552782ea548e64390310fbe1f443ea80110046007c00c87e510664bb42fd95230af2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2627d86308e0f067c76546eb8dd63b72382c0e9114d1c060f581f31dc11bfea1385708dd7071472b46e9820a466a12ac2551a2a31ea347c429085609ea336ca5b05be273a27ac673227912fe8d1866904bd0fa61f48c82897b2edc64883f118e50fa66488617187d0f3632a8c88863f151c28086690ad900be018802f174d01061f38427083a4f2c18f804106c909561be8c86827f050414a4107885610740a0405b8282041a000c05b167200045dd842b083a09547e08bad04a60a5c6008b6b02ba2ff409f812f079a225a12ac05b18360fa40008bbb0092306c59c8427085210742ba819718122ff427f8c0f0c5e0d8c30b81c704a90fa65fe805b175a10ac20e813f00b62ce4097800117760f9c2ba8c0907e223441e6c1bb038e2f8c5c88c0e80b72ff40008bbb08fe10a4236841d00b63f0460d9309261a21fc2618505181e18bc600867f1826185c32a8a8b037a4ba45f1405b975a2ff40008bbb007e0f9c214841d26124c342ba8509181e302460d862f07e2185c54181bd00b62f8a14ac3e707da040a013c511004d00060008bfc833b13f41af405b87d20fb40c3805b004a120423e80cd018e02720bec34517f1009e1f583e909f24692000c02700022f8c0c383eb07d20a5460b851d25a62ce401581c1033a151c27084e309f214040be8c0f18361c1430b872f02620a6a0cec19d1baa30021aac5470b0d0a5614a819d090211fc5ec4295852a15dc0008be308fa109c215841d06aa33b49728b9507862ce40a081c102624f021aac3cd18390a56213847d0aee0a541e180cb07750a5614a84f5167207041aa8295097a15dc23f8429097d13d614a84bd0aee00045f1847f08524ba428b8c0f03860d5425fc2f70d3512f62bb800117c611fc214841d183a1a4c25e92e90a2e303c31881c30c322a3225ec57708fe10a43498b3903820d5653f857d14b50a562bb800117c611f42138295180a0bdc60e8355078633b41e6c595181d0d5614a8c0505ca0a5460286831d3e0bdc60e83218d52056a14ac19d090211fc59d419d85a2067212ac34514e506760ce8bad025a0674992800117c6095459c805b004e23240e18c93181d09560ce8bad004e10ac20e8065038204bc09f88c8833b0f9c082842b083a0fb408480ed807a0502013c21b046208dc11c8c01175a306c045802716d5022e0218674804f009c01ac67319d5009e0f18c12800300040138231043e300414e8bfa804f06d41f380270e0e1b6401a84f709e213d42758c091826306c6078327253a2dac59c803100aa01b40348337025e197c5d64035804e1c1c36c8035181200e40768b6b04aa09945fd818b052a022c0ce429581da2dac0668027006a302401c8b9500ae1c1c36c8b39036a4b1a12ac0ed16d6009c382872f036a0f9c1f683cd052a2eb409393b081db000401387010dd200d4604803906421c1437581df18020d5460d829d17f609545d6812d02a603b212ac03d04aa19d21aacc01053a4a245fd4321804e00d460480390e0e1b640cec1b5097a2ce201ac03516d606740ef8c00834311f41f3846d0641067638386d9006a2dac0d0800107ce067425f8b39253a0d5489f8c0f064a0e4426184c51826166c60e858f0d1e305a25fc031036a12f602a92c6833b00d45b58031036a06740d0c04100962ce45d680551aad067660587090e6e1c1c36c847d07ce11b40ce8c0f0a1a068419b8321a2f60c820d0c5310b4216742cb8617183a304c60b8c1b0cda53820cec3e7253a357c59c833700aa01b201ac7090e6e1c1c36c81b507ce011c0ce8c0b006a303c94e8d5f16720cdc0158055026201ba0cec04707ce44341c98c0f26a60c842868c1b066e185c298403587ce0c9c2ce8c12804f009ca41802b00622ce40668b6a804f0f9c013400187ce0004013c4f709e213d42758c091826306c607832716d6077c60086730ae221a44478391182e189c60585991839000600087110e5e1c3438184290856067413f84bf180a099c0da83e707da520c0138035175a0a540938102800310a4215819d04fe12fc6028267036a0f9c0d086e90e02000489181a5181e12f4a4180390056302494e8b38800306d41f3800100aa520ca428b3909ee303c94e8c08897f086c10f940917f506866028267036a12fc0d092cf03ea2ce40638b94897f379460084bf1be21bfc5fd4df1885210ac0ce827f07d60fb416882189bcb120423f82c5057d022e01d83e907da022c9ca4dd583c2074c6094db1976204bc5a14d7b883a4d426abc1b7005608dc097930b2905350625083a49a570f543104d15870231ba675c5012875337e26184c50b09321e1bf8c728d2310cc34883ba901f203c6d58fc706fe3f22407c80f1fae0df46de480f86f60e046d846898d12203c68a8dfd047238e260ccc191e6a3cf262fce1b19ee04bc7874c19a97e46ba423c4fb0be1203e3448d15046208d470342b185660ac23f5c0db020517362e6880f108e05d43f545cd908e032405f82e502de1fac08b8fb6806f00dc2e64bff85e648aa5fcc02d289d2e8e31a912e97371ac48134b978d6242825c9c02925b52d3e35291509127046c8f1487589de2d3a439c5ff18bd139e0e084e690d3151c831486588864f42430c69f2291217624991ce90b31ae485e484d983203221bbc09b06ed155e04d85568f3712843cd41a9a97a) (ReplayFast.packedGroup 6 0x1e52780c3e729993bf6452894902ee26ea77ace9f147605cc4934e9f82f222f60ba88bc9d2349f40ba8e249cff52e44b9475381d643243a993de9cf31aa44c14e5193a205d45304e4f802a00240844e2982e624ca712c1771159384606490fe9bf701249c94df188aa35d26f2d01110fe4e4a6eac6a9246d370e5008175159127f64fe8175158532f665e812b025a339a65eccbd0262384a6bac4a30d7a48c4a894d5f8946103a6accd591c263c341178efc9ab3356470c82211e01356611d82231c21355e918906099bb151c66e4b4b801a037c5a54b6b9c4a2dac7044d158c0609fa675c28d1d2531f60728c7c99af002c9244bbf84462efa121ce51048608e411d8e08848738bc1218e92992b1aa44b94c899eda38a41218e86990f13fc0cd4c7d851a37ea63dc509234d31e686294a698ef17e45cd4c75a0620b9c29b86c70c12463a638c6b729a12fbe28b92e917dd224e175889298df53dc6f94c39a356046c7ba820d26352fbe08d82bb1ffa14f25f6c0fd02712f960a582be979f054c6d44bcdaa1651825c3c9650d42259a38ac4cf0e292dee31a8cd7249d2d9615c91ed057d2d6e52a89dd05c22a22546c28528c123264e888c902e625522ffc5ff0d2929ae3578a8e949f293c54286a928d6494c5464a4faa16494ca3586ab150d19b6535866d149d2d66250845320c1024e08b809321cd2d5614290f696a303ac1fa4b4786ea257257ad46712ad232e25091928edf116488f419d8a7a116403f90a322de10d434d85110ede13140ce83df0b0d228e171902505a24e5a437c36d21dd187e2fb844723a2118430f45a39d02105c2d148378c8e0b0a3f5c21f04463b0a385c43308462f92365c1050fd6096a189c1d10aae053c2444295886e108c06881408493092414a8e6d03ba356214ac1e303ae35d2124cda71d4a075478e413faa2e07740f18e68817302347fa4095906e0742020c2e5293900be27780330611009e21c80c5017200bc013857516c9009e04a813f018a031c59480cb001e012c5b0812b0492009c5c1804116f616745bf404189e233b45b480551aae2dc2013c0270081092606280c71652012c5b0812b08da003c0658b7b08fa0e94189802716fe0d1c0e288ca804f4ac4000802b19da009c5b48b8700aa06dc0f680690e164b5209fc0c5018e2ca401580cb08fa11b40d08af5066e0d941d28ced25622da40008055036e01b436886d30e060a545b09487171604fc0e98b72827f00d45b8821b049203545b74095818e0502017c0b90872031c04a802f009604fa017c0c70aea546c09d846d018a032c23e83a525620004063802f19da0d943658b5910de07545e78b470256228a437cc790256054c45383d9113d00be23680c5019611f41d292b10002031c01786cb83aa2cc2017c46d018a032c23e83a52562000428180c710de151c01781a106ca14442c285110ede1b2c34a402f805e4ac4000808706f2003c189802716a201545aa8b5983aa2e9a5aac12b02a6229c44f80a507b21b84a5694de96a32eac5f68bef0256054c451c347113d21be2fa886f03aa2d445d3812b114e0f444514b5183aa2d1a5a6c3d7114d2d2644c857d1145025621c809501712d1e0a98ba695eb0f9c97781a090df07545e7409587ce142c065848108fa025495893cb0a060004004800b0ef20eec060816b0d970bd412ac1d503b22f1a04ac0cb018a0f9c285951b04aa0f9c28580950d96167c5ea81d5000216645af8c8c8d9732540f18bde812b0f9c285848108fa11b417b82f90e8221b45af809519820eec26280c100121b2a12acbcf03c631ea05cc0c5018e032c21c847d08da0d7c1d08c87017231bc5a6886f18f20d145a3825518f629b42b0859b15ea1ae463f4b47a562000459a86c117da263463e81d50ef214145e74b3589864c1a4c6c1bf03da14d2437c0cb018e031423e846d07420d7c4c6886f04a926360658ced17da031c5a68141187204c40dd88cc90df4ac400081d5179e4cb488240b98872321c06280cb08fa11b41d080c706be02e45a4886f18ee0be46258141186e055c098889f07aa2282437c4b910de09549588571000207540ec8bcd18960b5c923486f94ea21bc578852d0b3e16646388c73004e31d205cc0c706fa322405c833f16a233b44c68b5b097221bc2cf859916aa009c5ac498d966a0bdc17c8b47168609fc59f815704ce263205cc0c7019611f45788aef097202e41dd8b5b228a0be400081d9168532261a08af115de02fc50d81751331321e06280cb08fa11b41d080c706be2dec5948b790682321c5c1837b0b3a167c2b08b7f171a2bd435c853c990f2dec23e8571190e2bbc25c83bb171a1de435a8cde990f15c49518af707762df460eccdf0ef1306e25283a48a6b00a480c434f89fa0d3c21c853508a60c9260bc4a12239304e27f8536981f12941d04c0b88ae0d7a604c505033530168dd833d087a110c4974bd997b222f2600c17314252ff6a4b8eab043e3d2a5fdcef51e852eee2df91fa833b067429e4bad97762eb25fcc00922ad2f8e2e28dc297b305d44934bbb82e605d44784bad916605e45014b9582ea20425b5ce9304423a0a375c6eb19b52cee00591468e431c84a1b4b3982ee2502545c30f0f452a0e0bb894894ff05dc4a74709884a1c248624a7382e62912447c17511851cde4c38175159d)) (q (ReplayFast.packedGroup 6 0x424451d9169094a2df4a008b19162a17dc5528c391e7a46f4572916d8f821ca4a1b8a80a2d3424451d8b17154a30e45729081162a40c48b4508185b62c5c84091699632455e31a91519c7a4272840c2d105ce0b348b64c3985c630e271cc37903fa249c4dd9169206e0b945729081020a2b2407291931c7240c48a88b19162e0b2c71882dd154938e681b837903fa38e42529156a327249c81b8ae515920a0c16282d3162e127c2b0833d162a40c458c8635282e1eb482387b115490cf619e85f9270247f2840c37903fa45a483f8425206e2b9484089bb23262c5481890e916322c5c2fd8635154a0b7471e91bca3270de40fe916920fe10ac81b8ae505ca052c4938611051601048c88b190d76129432090b1161e15e4552858905ba3daa8c8c2d117ff0b940a5816d21022ffa8b4c37903fa45a271ccb1713762b241658e38a2db3d5c1448a809c732c544dd8927020a17bc9c08ac901ca38e28b4c9271f8e26ea553d17d1fed2a4e5498aa6a28f1abc49550d18d522902773c4a50c76434240fc6a9228d07fe354892c83fb207c48981ff03f923be08d93ae83ff07fc77388a3937a23bc848894912e24ed44ce83d922d226fc451929913021db42df876126f2257a8b4d09513820b843104ee7917a07fe4c781ff137a25c4848894905b645a44e08b7d05ce191c8b682d105f6257c9b8819d1dcd45b64df89bd130217bc14285bf1ed945a60ff89bd0d62111c4b8915b0f8244a63b090e312bd1fee29287f987c243ea0ffc9712122252416d87f90ff640c44e086a90af6456c3e087c30f8a1ca438e877122d226fc248908b133a01fc1f090a3086a302c4af923f033e029c89481fea2d340c44e085fb094a50044c090bb12bd45961758c70a2b71aa43d84b4f8af627ba541c4ff0a1218ba494c3c30191207e48981fd1252207c0ba8a831146424451f8b4f147a424454c8a0109264ed450e908b0ed6456681e939e9507424451e82e3212a2a0c5209159187228028acc5f7092644be9da8a1d0a520f644ed828f0c45370e17083d90c4124a640f88bd85c6208608d9043275d207e84888bd103e05d4520909113de191c1738a3d1422208416882fb13b64dc40ce9274904342445be8a3f142228f42fc84471252124c5008a99050a0b2c9de481f925242440ba8a11212227bc848881f21da28fa40fd091094a28f424989ef088e17ec410881f05ba15ec82483c507b20f4450e8a3108b2030c9fd923e917b424481888bd1b8624a48488175142228fc4f790ed8c6a1ec471ec7bf207a4ffa6e1c929094a424416986b921a62f3e6e1817514220b1c4ed82811ec924a68488929150605d45a7ca3f0d5a28f2541c6a916fa1ac458e4929a12240c435488bd82ea290220ac281273907f60fe8415117923be34e86a7201a270245ed0371df91f5e35c8c108e3715fc430446187a250ca20ac1fd206e3a7a0fec41503fa1182203c0a7080d07f63eb912f05a211240bb8179129226fc4c782e52426124419c80ad12e226c44af819f0afa0f4425d87690e3654940fe89c1039252d23ebd12f114a124c47e87d71d3e0b9419c94e511a224741e887512062301487689288ea3238c48e857d125a16247754461882a44bc2308751130226fc248898f08923bf40a582e502da0ce405689b107a212ec3b4876d22d21d844e091910fb340c44de475182f2118608284151226229447787d9125623f43eb8461125a40c42f789290b7e0a147168e9f02a63644054923888c31a0c3ec87d71d3e0b9487f83390152238c2c482dd0af62f3c71e4415922645648978b7d117a2a0c3208913094a5004602841505ca052c0b68741015a0da41b68179137a26c42bc83d122b650cc3a887690f8612ec2308b4ea2b715e4953441585ca19040a584a528023014452849302da1d04056836d123a15e41e894330829456625288bd22af0b4c32082e502960afc15e91ff02da39f4958867ea2a30b4c1728641094a1ae48a890729507456c4d448bd917a3a7c54148bd917a2292897d12f22ae456434e91f9125a456e0bc89c0a2b31a8c4df81791255455e897869d24a145462e79040a25f1aa489751498d5e1ac458d51478d5e2c7a897ce9120622c1635891fa944f2df474849a996fa24b2489c9a9160a05d451390911225448e3bc91748edf01fc3b7491382f2244a88fd11f22463a640f28d5ca24707840f18d9aa23f36cc75a81df1f4940fe17490fe962703ec9c94657a74a181a137c6350bf6044c16f903f0f7e1f0481e87290cae1974a06826e95472a8c589857d15692a8e2bd8aa2a23b03ec0e6511583723b2a886cd451c6a077470a51039a223a840e28faaa1ef368c7d890ef83ba3c6a873c043007a034a76ac1dd1a01340e68181bf1da9435e907836d204d04fe09f8f0b2a2e075474650cb9e1a491285ec64120e6429623982c0a14317e43114f3f87ce486c9e647eb8fd63cfc74182391ea9425e0ba89e28fd71fac749822d1f191e9e8ed87a70cf141b60b98960a04f002400980aaa0331cc41604ffd8c820b027f0c46f08e602727e9c30106060eec064421184221c3a431c2d310c53f2e0bc817712753f1e0b98a3a8c7b128c31e85d50cf53ede2a294dc9c4741c47114f5985c225a27a5c2e112653cf655282e116312f9e00e8be69e6b35ec8304f0d803600340554795975a) (ReplayFast.packedGroup 6 0x96a48ecaeb1512067c557443f887e46da1b4c369077d244e30194a491fb229413e4677894a19da477c11900ea0502471c4a520c922f686c8258914b10e4451d01529291dd631687750c61207e8e983f4903313e484447ef8c06046ca11827a8f131714590434d8a5a0d323c3c0bf1c211d4606392128e53144491686c685e70bcc0a582c28e37305498e426f899e09ba321c64322e5168e76e859b1dbd126e2398168891f516c55c43f781a20e8a137c4d50b0d07f605f87bc812f129c04b419d87ae169a0c8c5a70f0e1e243a6903d19ea0642088d4c50e6102ee05d8111033a42444a4419d83fa044405d819d13760b4c5be89c10d5209bc35c8819131e23444c094e327b2257a137c111033a26ec5be89c10d5207f448983d7091e26f422384bb0ed2411c137871b131d09be08889bb01760444451419d822226fc0ce9031138218d435080bb08b607f4489855f093626ec3f789b1117a263c16f826f0bf6260494580f90b4626720cec111137e26f4355897107ee263c0ce89c1213a1f04394943712bd067608883f7131e02ec4de89bf03fa244c2af82e70c8e207c4af819d0ae214ac1448f7e87ef02ec08889bd137e07f4489855f276a30e44ce89810bde14a42df853d0ae23f72088c3f7017642440888b7d0ea2434452081fd114a0b4c48988e3142223bc51e86b9179d23be84884471baa1da4823915b13dd238e05d83f7212204445be875121a229040fe88a51402244c24e82e311de28f42fb912e914b4244489849d02ea30e45088b7d212229042fd891307ae434446889ef169e28f416e844720911f6622c85a380fe4df2088c3f7022202ec84881fd122612742d187d90ea228fc5008a110abe0b2c4529031148218d42fd865d0f5a411c5a78e80914b280451f8a3d15e6111c2fc93b68fb307f448980bb07ee168c0889091093a0b8c9da88ef0fb2191ca1a87510aee28fc50e8a3d0abe0f5c845927327e91d460ba83f68b470444848849d187205d451f8a1113de157c1eb875114821fbc31a8b4f0bf60b74518928b0b4628743b3c5250edd1d468188a3d0bf2276c329c52b2a010fde3a880bb07ee2b944528ac916fa2c641698aa50ece2c5435c94e30ca62a023b3d0910ece28ea452c0bb16fa2c640fe88a511a3116c35c8f3b21d2439459a94892851229605d909114762a9458a8767a11a45b43d843f78ea20b4c1718bcb017642443a88a3b16fa07f44898b1516324ed453783f7154a3cf43b3487d8abe09ba3a8cb17022202ec3a8903110fa424451d8b1922ae2b9243ec751103322f405d475181761d440fe88190bde244c58b8b1515ca2b248f0855f05960a147c395111ec5207e32382e712261a5417d843722de0344a8890a3019a53a4088880e903342440888a3b162a2b948408aa48ea31d443ecc6bb017630e471e82e3212207f448982fb2a221f649da8819103e28fc58d8afb05c234aa40fc5ef0abe3efc7f382e1153249a240cc5ef15522a4c83b47d98bde38f458f8b1d159641da3a8c0bb204a04448cd8b1481f301ec07c43f787ae0f5457c433d85c2113c14983f683ff134c26c8586817702ec4dd833d16fa270435481fe867b02ec4dd89bf03fe1a8c35687d9138107fe05d88a5137611240fe8913246e1da482381ff131e0cf44de903113821c6e3d88970867b263c0fe8913089248dc894876c83ff40dc77e80bb81760cf4493914716fa07fa19ec0bb0d3a044492881791f8d044608891492062207a088d19d162d02ee05d81111352249c0fe8913067a40dc38d88fc867b2f64088c179017604440fe891316fa2c6417292510d72484c81b8339154a2c540568ae5161e0b7440c41119d3e3f1a05dc1fd094e3bd405d892712560b940a584b51226484c0b58339085624743f7892d0c8e025c1d940bb817605e458b40bb8176041443e8ef503fa244c0bc82e5093a2b245728aa501ca0b2c141855f067a2c548c990311c620b7458c40bb90fa3bd40fe84a7022202ea38dc5fb11c648a419c891c817723f416882e5029607f4909816b017602fc21581ab252a1d44468411182f221f44938b1715ca2a94088903116320b742fd912d0f821ca4a028a8082232a94493887d15ca044458b82d11dea0b940a581fd094e2c54145921302d610ac05f8a81161e4a5458c87650e561c6a43ed0371de921ee237863f890619ea0fec37903fa38e434e91a310f621f44dd908d162a116c8ce8b17094a1904169886320e6434c77f8567159241d481482c7150206540c78e8517922f1c14090df02362b9216bc2d7094a176c79d85690c7d468e71c869d06f207f44dd892723462c5c0b992511475468e1bc81fd1c7246768468b1520621a8458c51698c5617f42f94e3d9c7a2c6c3528b1ea11b1aac58b8b7d0d4a2c6271ec6ab0d422c7271cce3906f207f44dd887d10f645a45648e3d094a2df432082d316322a942bd908d162a116c35c886320e63bfc1638567205241d47d985110c6142365be909114763cf45528b19028a17dc8de87c10f8a1d8437e919d15ca044c1428165211a02b40578af91fee2c3a8cecb7d212228ec79e82d305c60b1c7ab828f150138f61bc81fd137638e48488a3b162e2a948ce8b1520622c6431a8e3d0f5546761bc81fd137638e48b4919ba7022c5c564939f0f661d849bc8a80a3330f8403f90faa2d3))) (q (q (ReplayFast.packedGroup 6 0x1eb48238efe82b30dac0ac82d308220b8c81b843b276a14f421f80bb0de6290c57e8aab150a0b842968f8e8de703ac24c85f70b824a14424443f85a60b8c08d93bf206e190422a8df1251a462c03a80c7109a1cc415f85571e0231245e4818f16b510ee1b5892f0bee10ec05d9345153110ee0ac864105a6128c21f8159125e0b4c4699345273910462089091087637c405d875314861bcc5734753a12217dc8648af90eaa284c8238a9b226646f221dc43b15ce424452186f3955634ac542443ba1220b4c21d93ab2266378221dca1313ba0a149ce44118c820b4c49788ff08222be405d84a3087610fe35e941324ae357a21dc92f11fe0a141698e85031e234a0acc15908760b8c9cb443b82b240dc1b58883110e051421f8de5087510fe9da885d0de602ec075843f103e1d4c58446f3a76a42b407186f316422c1c31a87b9a48242bc8a746f38bee287c92086f30dee1d843dc8fc51085287e5848af117b229d221dc36b02b2220c07082f9087510fe590843f15f910ee05d80eb093217bc9da82430fd60854084807b0096462c21d91b716422bfc2fb937b19762122070c2e3297a046c22a80e118ce0e0c3c084a12316053c1b880c701a2027467a81cf0dfd221e9da8a451486287c22593b913b9220e0ac903706d624bc49888bf161e208e17088e482b30dac69390911f8e208c05d8159110e220c9cb845517963cf423884731c221aec6d14e118d7a469c63d9283098e4dbc2064bcb85ee3d947508da30472087c7868fb51cfa3d22441c88706d6349c8488fc71106208c05d815918ce4e5c1c182f71b45221e1b58d2721223f1c41180bb08aa1f841b58d2721223f1c4118e110175220e42d88831796221a411c49901d6208c2fd8af905be2c8458c8adfa06a45c2411cae9103e2b9a0acc36b1a4e42447e380a315be12848328f3d272e0b646f082f71d4205640c781e304722a1c4118a8495bf2c2456f8bcb160d41961b58d2721223f1c2508f3d1c23115417a82f9226629047558f6f1c2206d45424fc786d63f1c5224d27925e24c447f8d27161d410617c8e92a05b491409c50259b0e0be46c95023a122280a7e3ca4314262c3c16e89f09f8b16fc58b4f3d88aa1af491894da9ddf128c7774eff91ca3bf616e91709ddf0b4c32082e523fe41fc82084250baa488a693c2dd11c9305e1ee836d277642c2257c7550eba411c37b91eb095d2fee1238fb09617432c7264b018ac2158c48c488d8b8a471449a4749916646dc46146f58ade152c8c6449d81b649121dcce9d1b3e075478c436b9dfa24cc568836b07721ae41698a8929c64cfa1fcc79b0c250ee61b5845b15a20514592849f077202ec07585c5282a1edc37a875b27be0fe4a778b0b060a2c0403f83e11a4d0ee6592849f06d6127458580a30aca15c43a482f91b7a0bd41dc474996161594051845b15a236743a486bd234e31ec2638a83081a2fec3018fea8e932c2c2b28e9b031e2a2224ec88d11160e0c59285611116450458089b10f362234557849d16220f3c057857d0321127625083e709620f741b6920f182e1cc41234383814e1e0408a8119080d0dae5688b2306d602ec2e090c91ff21e7c77f436b9e7a11542518d751dde2c2c24e80a305a62c2c2b18b2315a23f1c9da804f15d60a146c380ab27f62c441e5836b07061d243a68fc5155d3bbe22a8d7515a2222c8a08fc705f22c8c5808529151214f47774fc796462c042948a890a7a063c74c4f638a7a447a79ecad116462c942df939f0f661d8477fd37915113bf6523909112653bd67e08ea09dcf0be46ce4e9fa44a488c08f94a69c7b1eb471cd0470f55210e57f8843150d38465878f6f051e2a1a6f0cf57186b0bdc7b24707986a2ab45748a871be61c1a695c5fb0f621cac85d4cf5874a034c1b8909e98d703ec3984bd988964ee25e7ca3f06bd2f2e16f8b0e96f70a4493c4b4f86da528258fc0e701752c76146828314cd2a462bd857915212c6e1ed85889633171458bc49f20452c562c48fb2961f16fc57d46e98dd202ea57dc49f16f52be61428a9895e717dc8de909b21c52b9606480bf10992b2e25283a6953f002c54f4aa98c6a4ffa230c57908c12a961c08fb091ef23dc18388f8903f11042de881e953f0dc48bd4a99893203ac85a4a11942249a2549cfd3243d1c6e320871a95031ae477347e190fe1f8206ac22101a90bce32382f2805f0e040174709886e1c2243ac02d10e921ce35b8872936311544d8435188b20d42537c4cf23c9144e2618512948331b463546138bb2184a51fc2ff247d28f60a5941c947710c481643c7888a0f1a06ac1bb01a928c60c394e48e5b1cb433c4a1d80ca52b2061c3df018528463088af28eb3110c3ac4a0181d24e424f7ce3302a6366a4edc3310e6103fe07f87cc81c303d407049c1896218349f043c1a2fa0f024dfc117231124a61808303125126f67b08f0303e637824ddd16f0c5d199e3338570903b1cc44ce432388b6178407e94cf103a04e48888322936303ec3e649a9857247bc15f40f788a6178407b4323864618ba4cec3e70f3612848039430931f180483a900722752606858864b200e41d49f04971862e10324afca9f15be067c53a4949877a03223e5c7cb1da11e3635e878c833b157c0ce492d8c06407a495c3e12835249e8338538848f091c2b648bd917a) (ReplayFast.packedGroup 6 0x3e6a2dac0d11f450286688899f1b4626ac1ea8fa307c60eac2da80a10ac63ec4330856f0ef215047d980cb1bde014c80b8f1b03e61c5a330d26f09f21982095c12b1c7521760e18f648f4f34447509103036e13e48448ee48ec7191c9bb4707a56237ba1dbc3b720151986a3d8faa8cbb3e6c5528da28caf17742bc857b12dd186e9518af707aa2c0a303c5891f6614be303857b0a5d181e588857d155d177697889788b9707546d145b58ae2210c7d844af913215ec456433b9eca3a8411481c125a634420a3c9c50abe26aa094c4c709aa15b2070c499214e1d7481c86f70f66057c23393728077038409381590896193401d8c6518c6051c19d810516762fe49e783ef09462144094907100860de420387a7287a036c7508f4910c60e6c3cc8f9b0cca00e42e58fb4867700ec0ac80e11c760cec0669506867738ec0a98da2828f00ec225815901c2049c0728e3b167604a40218147020104a66d1812926be3a840ea865c828f1e9c06d948e82533ec433c81e31de900ee225815901c2049c2da8ad10d722b3401d81291592041407393451c4d04a633486630cde051c42e86b9159a04a456180a3268a4092094c6690d722b348338128828f19a433786b9159a41a42288129957e14a49a293d280771ae456685f7024e00ec564810501ce38d42b18ac3094a04a404f80a9028e16ec2c5414781ce1264427885110ca05cc2578a0305b243fa094c753221a1af42ab83a680771ae45668127094600ec094858b024e41c435c83ff080a051c55f80cf019a43f2094d013268a1774812403b89461ae456685f7089e12b432b86071586158c71a803b1abe41a42288abf22c614a47d2403b98ae314c25183e7089e198479f93cd08a20fec01d8abf1f323434294833b025e04a43b146078d722b3422786570946406c55f858b028f1ae4566852909460f9c2fb844f109e21442dd86610c361d843038ac707ba435c8588407028e05cc50146578cae1c1c561465789462b342fb901b157e14a47b186bd1abe21bc2dd8657158d1c1e05185631b3916d6225815901c216d4383485d9c46010c1cd838d287a35eca894823820250f49ad47e186de07422dac127020a404c09381731dde16d2383c0e102b2039441182f71c4e38c41468b5a8cb7361c2eece8503c63d7a225c1590cb6112c5678ad1152a15ec2b08fb31f62337c399444b82b2196c070812701ca38ec2258b3b020a318c6328707020250f480880db1d421f1c0c785dd08062a1c2b08bfa8897038409381590cb6039471d8b3b0e0e1f842254707808601246d18ea103c607547d8865d84d63c6a32dc0e10cba038438380bb088605cc32d815901c203943838127020a208e42e8e268e0f03840ac812707ce1aec229882302e621e42b890710e0e291451488838ac21ee2383c571206e2c7438385611ebd21e6070817310461aec22981590f364d8443c85b58b6a277243cc4a1024e0bdc81b9209244651e48a6485da06e2c72411c6bb01c203940ac8173104615c471a88438ac2158c584482388a6049c43c94fd0f9a1af46fe8e27031e087c70f89dd0316207e17290fe8fc3049c8ff81008f73028c6ce478d87460e8424282468ea737f471a81e31a89056616980e102b219760938ad1159e18d49ff87ad208e1d4c32e8ab88ea71ec454a465da06e2eb221fc4a124450566169815901c210fc05d844302e640dc32dca47236e291221fc0e102b20be40b99037148e10fc22987e113ba063c675443ba766091a128c6350eb1056616980e102b209441418c0084a3056412880e105f20394717865b02e610ea32dcc871f8218aa0acc0e1163a0564070452f8af22a82128c0e104a2112e1b5843f824e05cc8fd914b14890dae0b98a4684a303845bd815981ca049c17c907f086a1094172921323fe38bc12881010ea2032c749804b1a0a0d7c7be818f1eee0d0453840e182b223c41b590911406038421f82e302364ed455f8a9505c229842968f8f0a7a2fbc68a443f81c20564478909114060dac55c843f14c2112c566845b0d72319463194e31be608a2225c2df05123782070c15911e24244169843f05c6046c9da80e10c061d4a070c15911e24244169843f276a2afc566844b06d617dc5678635093e280c0a28a610a5e196c9c090ad01c2038c3dc8ac2887f0dac0ac8acf0c6a280c8a88ab8882b4ae480880490271104692b878d202105661b581590822424422d865d082a180c171811b0576208413f92b9019a0f9c42c92e3114a400c261856d1689105622d841524ae4ae484189ba882b1054899843f0d7252447b28ea1047208dc7da94791c7510fe40f82f71eae10fc74a481f9eca3a8421fc18f087d1056509841513b919760ac841106d6197430182e302364ed43a9c27f05f21bce3f994928cbb0b4c22d90911bca10ec17c82f5226629047558f6f036a10fe11c8a6705022a1c9a08b168877284c4ee818f05024102208c15906d610fc20888ff05c640dc45f843b0176041407588231c6110ee20888ff206e22fc171860308a6234c0c7843b1506065221dc8231d29104621d80bb0dd2126435c8411126110ee42c843a887f05641b582d3126218d421f88ff206e22fc32e80bb16321eb4823905111c919762299037117e0b8c46987e1031e0be44118eaa887f0b4c21dc931093e10462b086350cba)) (q (ReplayFast.packedGroup 6 0x68c58883939a224b4c2c041a38cc2068c75083790daa3b9454c926b1e360de41c98f9b02fa07ac0628dee8dab019428e81af0aea01447cd947b285e00b4275c7430db601b211ec181047a368c7d884eb1d4213fc87785b58aa63fc2275c181162e08f67d88b371d42068e935948a830306047d5823d034625bc0018379262a15d41e1cda31f3651ec04385b4830308f40d1896f1a223ecc59b8da3010e0f0c78d854509d63b94a1680910e1a0dcc96a409181220602275c1a3047a14140cb80491c7625bc6888b371b4600a4043800306f233b48448def066e014c7b280a5025e1b5437043c3834608f4282819700222cdc6d1908312de34440018379256213c48da8def1dca1294869853d066e3d940dd80a0834708f47d980031d42068c7d583c31bde4ac43d343c39d42068c7d583c31dca06e411e8fb300060de4966870d0dbe1cf42758da3010e00c405244eb89d60de41cb839b1f463e6c01c86f487873ecc0d18fab1d4208f400183c30f4f3c6c0ea8da3072e051a1e1c1a31f563a8411e8fb3256237bc98f85571b461c0c9748521078603447d183ad10ba2572381cfab00060de4688910301420d1ca3d83911f45068e750823d1f66000c1bc87031dca1e9c78d942d03aa368c1cb839b1f463e6c33084f7007206dc02a8341289a068a3d3c003047a3a843818ee51f660de42a692b120c637bc3d38da3010e00c405286e10b9208a496647a78006129411e92b11bde3ecc6318c65072e0e347d193ed224e0ac41d68f9502c6251a381c4f91f660de467690891bde0cdc9f480c909e23c6c0ea81f30112368c1cb839b1f463e6c1d6803909ee0c2439d86e30ad619860668d108ad7014c05a44f18b5a145c0c384f90a9a418c962930f205215aa11ecfb309e208f22c0c4e71dc913c67d884f1261a2a92278cfb11d42078c0668da2847b3ecc7d8823d09e23c6c0ee8da3166e2a92278cd111f622a941a18ee500060de459b8da30aea00a41d180cb1bde021405286e10b920dcc966423d9a223ecc7d88ea10b023b945528fb3036e3ec40eb8f1b03c6368c01584f1000603146f781f7047a086c0478c6318ca3d9411c821f046e3ed47a48e3b09f616cc7f582b5056e06242ab81d10b9a12242669153094246fa2c0cfb11d423ecc5528fb103ae3c6c0f18da3011e074426b84cd098a06246318c65261e082c0d7878500c2344a273c1bd1ec90d5e1588f948167164c7d140a180520214a2986250149000e00180a112de000c05080cd1b46021c75080b31f460d5c7d581d51e36181c7cd8503202d0d5e75080030142033444340b381a202860018d1101420d5c6d184e71f4602cc432812a89cf000c05083571b4614143bc8fb31a2215c49438b351e3600dc7d584e7066e26345ab8ee48a17142c84986bc89cf028400185050ae22cd401b8fab0ade152c9438f1b06ae368c3bc8fb31a22318c632858107c651ec065898d07863b9421084330482491c03990eb134100de32691052106304c0cb8575066e086c30885db00923e6c7da80371c750d5e28287791f662cdc0678fab028f165c7d140a180063a840508da3028e21d47d5414789ce3e8c0508da30006021c3038a291f3502862738fa3000603140a380a11f560d842818779154102866f78fa30006028482e8fb306ae0eb41eb89a6828f139c7d18d110142051c1eb899889cf34447508003019e368c330833703aa287c78d850109f24ac47da91031bde514c369870309ce3d92330c003019e368c75087a703aa15c478d90170cc22562443cda310eb13e44dd471783aa3c6a059c5811f360df41a0899880073ec457b8da301663e8c0018b0f110e04aa001cfb101663e8c5208d1116322c3c19b80b31f462bdc6d18fb1000604ae2ba8f9a800713fc01484ef0e2e21d40018743032e1b6c024812b00d52c667d88af71b4602cc7d1837f01420f644cc40b395ee368c7d880b316323a849568f9b07024c2428486790ac226b258ccaf7162f368c0f18fb08167344458b80b306a72c447d540b395ee368c0658def010a3ec4059833706a63e6c27790868167032c6f78b0f15ee368c7d8858107c63e6c1d5838101652c5e57b8da3019637bc0428b0f1a2200a47d88b171f560e2c7cd8581066e514c36986df0ac6029258bcaf71b463ec44ad83811f360d4c2c04b11838e3d92587caf70e0f368c3838fb095ef3ec40678fa315ee2c0e59b8a4095ef3a840eb8f1b011e4514578c5931f652a962c78faa9543165c7d946d58daa01aa54cc59d1f4529062ce8faa9453140c50fcea11377075480b8f1a92df1414984488783ba4c249868f1b098a3eac6608def10f302143034865810e0c1419b8fa306c21c5c84184f30ae24cbc2ed8fb48e2f0df439f470783c63a8237ac33f06111b7628891048c0f0cfc1be85b589d21cfa1c5c4e5070244021b9c1bb1ec9021e04380850e0e3c6a059c0851a22014c01480a1014a1b8436e86d50dc602cc0bb8b931eca07040dd8ea117223b920a3c34706823eac8b18f9a814302840678fa3019a03144d58c6318ca0f541e5899f13664b842378483090a0dcc0a38d1907160d820a3cfb10cfa051a050c0a10b6a0f7c0658def136625cc30380af23f2252a2dac9ab1b463e8c1bf8fb106fa3e6c28180a1079626cc3bc86f48143368c4d580a10b6a0dfc1be8fb129ae) (q (ReplayFast.packedGroup 6 0x16462c880d10ca24c344dd4591847a1644818859b85ce293a2c8c5a30166175c3a9859b0b2213fc58685b503ba26622d1c23d016621b45148b7d143e1e9c36a437ba6124c34520423d847a0dec535891b01a228a43a98591161a166c58d86dc8b371d4c2cd8b19163a168a48dc23d01a20dec535891b0ea52c367708f610376343a57bc13916f5246e42185630ac21aa458647539dbe34340dd8f5e8d8f32544bc437b86f619e4a71824d0bb6142460a8ffd0b6a3fc46298b108baf359c6c381bb19510dee059886d047a032c068884d0daa062433c8a2905f6542ca3085db0bb2175c1568b9306f61b1c2c48553201e451419c90750a22335c58c92b50ea60884464437b95ee056a11ec91b164602cc624857507460dec11e89bb0dea13fc98690830d92065c2da8c0b0092443421990d5203e2c7c5934c53899a304a48dc6790166314c2ba85091f820e8c1bd9309027232fc48d86a91229314e0598c4990da1bd4550c5570b12403c5af8aa09803065480884c523912fee0e381bf1d951a06238868097f311c48ae4bd988e6460a581c0c714512906284862a93333b1c78181bb19d1181e33c85db29c502ce303926b13323ec47d980cf01652666303926b019e1bd238bc4a510c5181e06786071f623c6c7d181d716063a82303c0cd019e03143038b371375181e30387170c4a12e44cc8a4114a91a4e34982fa9797017c6894a6ba96e29ac54447a7a6862d7c3d34bb1a01a4bd25c9cf431b06078c73d47a785ce1e9c40c4b7b997e2c9a59dd26b26852c9ea0389310d4224ca591cb3b164e2c8c3508b2096771a9435886ab16492c465888b3a96af36c46194b3b9f4a16447d34b1d8376342a58ccf5f0b363d72588c5950b363eb2587d3e718dd153e2a882eb8a3a4adc97a81af05d6182c03086950906153c6b746518ca2167c74d8edf036a3d7a328c6511eb52bde3548a5a943f29543578a58933326642cf8a1e8aa314442c4858519be15448a186c895633c0c7af81d71d0926664cc8d0895572bdc55586af15612bde35886ab15592a8628d83bc95333b6c78981ed1f4129062cf81eb1e2d28a651494ed1d9528a651481b728563a12514cccd036a33ea50fce9b1dbe06dc68649bb93763e7c2cd8f9c9377167c2d08fa48deb1bd47d085911f3d1bd62cc859f1f591b8637086f51eba06d474c49a79d0a06dc76549999d2e06dc76d498d8012130c0d747a783ea1e9a3c2c7851f4924b67ce8e97038a342211bc21f046e387a37ac6f50dc118963128f9e90eb21d4443ce99199a071c742487590ea07040e18d0a90eb3d740e28cfa90d33e9c78a81f31bd12196147939c90bb3c4474a81d71f211bd60de81b91d090df60d681ab098600240cb437b86f63e7c1be8d9c8dd71bd437548199bd634dc0f18dca8f4f3a547c881e31b291b7e0d581ad00264c62363c6c70dbe078c7d681f71bd51b5636a8ede8c0f181c76f47859d32075c78a46f58dea06e40df8ccc8e2f37ac381cdcb03ae376a380cce91a1e07cc65b46f59d32342c0db8edc8dc33b7472b81c31d950df61be8f988dbf3a740fb8dca8dab359c0f18e568d8f367c0fb8d3686ff3e7c74b81e31b310dee7cb837f06f6365a349c4b902b519863308ee11d8e07cc6e946618cc21c040f68dec8cc33c640fb8dda8c4b3c4c0eb8e968c0f395c0eb8ec68bbf25944bb819f13290e2e042838a8b93144480740818026002c04045818ba2407228cc5110a3218c229dcb372022065c2ef862a8a4713fc36343c3802607421ccc51109fe14ea1c9c78504f90e3e214847f0d250e1621084230a4646b219dc0e9017508f64d689ab0d4626ba0c0c1811386272c35189c8830351a490140a59dc63b641f88e0c814340a483a86310842148a01bcc5d18960fc45d84003830202842a3823d12de1414688856d006e3eac00181bf032e3b9400492d080070604050823d0a0a151c2b680371f5625bc688800306f24c546d1808700521b54772805506760e447d18347014a1894036433b80060de40c080a1047a25bc28285470ada00dc7d59315078500de2888036847b060419d8ea1047a34441c28fa3071e3c6c06685ca871f02840c0800318c6319498f826b0612368c04184a5073221a47cd86071f550e1605081810006318c6328397072a368c38b83098a8e0c4c320864719be15b211ecea10142000c032823d1dca0e147d1838f1e36172c02a802b06f20e6c7cd84f7068213ac184438f814206040018c6318ca0624958931f04d6155c6f78da3003e026438184f90a22454c434438580ca3a840508003072e368c38b80a100060e5c6d183950302151c6318c65256209ac1898def01321904a868702847b01940c080a10a8e000c28e83550b0a0db411e92b306af40340d9423d8142060428e835500060e5c95783db1b4637bc40c87028143060411e8fab01420e4c050823d06a502867d8823d1f56028468880d1153102867d8823d1f562a6411e8fab01423b94286800303023ec40d18da300520de46318c650b0237bc042838b014a3e6c3708385071e172414c8d1b03ea0d5c78d45818302000c7d8823d1f56068c6d18b5f21dd028600181811f6208f47d581a31b4616041bc92b725ea0d0c6f78f1b01120e2c0508f9b066e1af41b3892d0a5251822c0cea1000606047d8823d1f56068c0f18da28347) (ReplayFast.packedGroup 6 0x368c39e81d5014650bc0958ea080d3017468881bf0a1a01540598def00d23e8c1a3802b0da21afc68d8f1b263e034a034c05d18ca318c05980cf1b46021c03481f503d63e5478d830905ce0e5460e406980ba34440df805501660a6429a8713066e51ec3738391016a0eac1f1406180ba000c05984f900c24ac478d80c51b460754750819700921642030c0b309f201747728d111bde01847d980691f460dcc1d681f700aa017405992d50e261b64373802b016a0d0404480871f363c6c3618da280d301741b9802980ba02cc00180cf1b4600a404381f700aa4b5438986d90dce1b540344061816613e482d80611fee1de2030c51106a900ae02e80b328a201b46d1802b262a3a8202ec061018e09541dc80a100c201740598517164641141ab4517a56233b431594e10a2d09561dc8061014233b495b855104aa028403086c10a3e148495b92f3016633b402e86310c5619943388cb9019640dc06085f51669145e06287a68773028403080b305d71b0426685050ada491c1be86c10a0a065c00593150aea017459a88e329ea030212ac8751799018605980a104aa0bac06780cd06b2018498f9315077218fc3714061830e145c27c8c930a7216b40308c0b064e0e6c309857087731c1c496425591e202840598255071f0e3c25993e7161e15440d68471090e130c123425591e2028405982550b5a2c8c5e68ab30772304436f43b990d226f40e381c30e02166c1dc8dcb03e639aa12ac8f11252028405986f50c36246c12a864f14d615b44de84cd200606bc380800900c2017c0e081c7032e2f1c5e48d131d31186e0c3854d09e209ac2ab80990c350956050894911e202cc37a891b04aa0ee44cc85d70ea526665e48a7d180525265c890e529c5246e47880a1261e0df43d345518aa24332478c0a10f7b02cc175c51d0a8e161497a8355212a0bac1ee85708e3f147438f92f48c7f21a4383863e8c371bd431590750ada19c430d86308f4f0ee43a9c5950d251bae37a86428dc33f8484f40a1a67a0282363d34f0ad9186e3328d7a8a9f476456a86a9159914ce577861a814314cc05980a10a8e153c37092b128aa03143638bf10b421a4a370c0b30142151c2c4858506661ef459a46c78a0a1d4c2b646919e2a075474c454f816633740504533816602845e68b23257a151c2c4858506662cd41ee836d077a499c06388e30aea1baa1acc30106062522050d3430141056e2a6854e81430d640ad80b3014246d43708a6a8143056c05992b112520d642a68189265202843708bcc870f1bd42b640a18dea0284315435982b602cc1ac84f90a9a3fc21c2c6a115a10d661c280b309f2056c2a68d190ada129406680d10aae41cc1d0929d06b2176429e4385870a02cc27c815b0a9a06249588d190ada24a425285cf09c214cc348838714520bec37186c705622fa45cc81f718b11b1e96f8c5a8d2302cc0ad854d0ada46c42ab826b10b2303c00583248a9f190418943858166056c2a692b11a320e1406983e10a790e16059931f02b7153c059896f070a02cc2a7869102b602cc2a78505032e012457b46619a1606ec7ae463f8b2a3e820adc3850a9e02cc3a980b30a9e4c541c285052106065c2ba85db0092431467e863f01960bec33086c702b518fe84185db0c7e2cd48828457181610cc8744753a1ca491a31fc4a50c7e303a348c50509660e3c8ba917308e2121c12343bb9a8a365c1f88da0870b02cc2a78505030a25bc1c280cb1fa6065c92380090016012407c8691247a0bb406083bb0a960db42b7469195662a6465f84b90b4747cc49743858166153c4b78505030a24a433093150aea2aac2d18ab3219a0e14219924306c6034c2b3947507c50eee1dd8691066646b2327c7530d52193a3a9caaf0d5e2ad2383c5a10b323e9a12ac00104aa2dca2e7c5cf0e591bd62808f468a9f153c3718661018a032c1dc859917e11b8e52a8a1f0d621aa452b917514b51a4e74c8d9b03aa3c522a7c54f0d251b1e35486c702f223aa349ca29019a03443498bf08b4713e46928ab3099a3d342b6454f960619820d1c6b1280502ce05981a30b46153c7d88fb3154a02cc0d1854f18ca318c36ed30f0786175a36ac1730161068e36a854f1e363ec46328c6301661b747d9851d0ca206bc0d18faa8dbb3194631858f0ca23eaa36ac54f2919068e0ee8da30346409a328c4ff0c0f4c3c2ebc517192601845e545a38a3a2ec4807454f8166153c60686de8787130c26283c3035d15660e38f5e8a9f02cc2a7886d0ab214740d7800925ea065ca8e8cde8ab31564588459ba612130c97445598a9e21b405981870a2e13fc2ac8c93261e0024030805f28ba18a4689454f819e1bd405980cf0a9e26ea2a8c60b29cd153e67680cf0a9d139e566828b11e10ede28883b684e71b8c368417d82fa3e6a11ed03114d502ce059823d00063ec46d184e704e6078c75085750c0e028c818856114b229e454783a30af60f7458a427389ce08f405985511b46000ca3081531c7601247e081971eca13fc139459380aa51422a8c23d01661c1a273c0b3047a368c7728fb10006139c1b98d110b3603447d181530b2638ec7d98fc101a2031c31586dd21ba1542273c23d1dca3ec41b98d110b36139c1ad852315e23e8a2cdc23d0451139e2738faa8b23054c71d423d847a40c42c8859b0479)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1644168820d05723dd4475c3430416040c12c48e9a066055410948e7940e0a6450b48e1878e49ea46ec3c724fd236e3588a488b731d6c2dc813891b322cc14c88b491af05e445948cf878e4c12463c52b05123e1245ec0031f5601fc29f48a39eca0a24457488d85ae2342434d3b5144920464fd8299141518fe1e2881125160f444fd89ff00fe0cb49fd8bce8727116c47791dd2932180c815801b001a008c06d83930c7e06ba403d3b513d11e1e1e3817902ea22ea260cb9b09822102268c4d109ae16147e945a98b521ec23a5c3670cbe096a374c18b030a096a232d08b07b214b49e144618d5e1ac4576443b822e05bc07c8786878f424403e43b782aa3b2a1a8c53d069647341a84317801200540e6427382aa055c6a641719962364c0e38db6828f1abc3588ad2816f0b1c37440b5887609fa03ec179016e0bb4638947f00fa1abc358893480fb40dc23280b5016e0bb4638920928fe191c25a8493028e052c1d9908f0672484c9ab8577084a10ac21a80c90e9a02b491c809702e209cc18b807d24220d7c28883b70b0e540c179427384e60f1c14285f9270a0c6448743c7921a0f1c48b42739246248448485bf18ed05c6481890111f623e41658272828f40dc23280b5016e0bb4638920928fe191c25a834102960ecc8478171084a10ac0a380bb020a17bc23080eb0e9638b44038e3f04ce383a0a3c4a12002051c911480787a223ea230c0bb08c23fec5bb474d87ae0f444884465816a02dc1768c7111e6111ca3f88f509261abc19c921311da236c05683d109761da43b5874d207a4aa423293fe8fc30b1c02e4461892602ec602874b16a102de81b80b7016a052c16982e523fe2d9434587bc86330f642948622816f02d424987e102960b9481b833923fe05b405680b70f7a0b140bc8589164e201c230875f063224e23afc2dd0ebd11865938460863315840f58319124911863e788eb11c21584a0584610f59201e481890511ba23ec2b0857b03211f8605a903702960b948ff9213016e0be43ded50516c91ace239907a83d707ac8ad467b8c761acc8ba867b20be18aa3d7c5e71abe15d412f47a78206097a195c57506551e36166805c816b464405a475386e21f8229dc0450a751d2e1f7888c8d8b0b443624237846208da0acc2d102b11c4e3508aa88bc7115c495431d8bc60c722fec40b1be116062fe85808e0f0b44859470185a2415a373c2d120a90976168825c84bf0b4412f425b85a2096a12cc2d104b100d6168803481170b4404546e385a24ae236ac2d1032518a61688628896312c44c041cd839a0402366c429131d0b5e35c82d68d8721cc89146a380362d2a332c2d11179192e1688de48287192c0a1465397de4c3a25fc2d1097d18fe3008a6e8c3f0b4c85e459b8d4e187a05ac59b24a202d22cdc179016a46a42cd89050d7224dc2fc869d09260ce449283d10ca623622cdc0b52352166a30dc2dd15e5166e30d869d0af612d4168833905ca052c32092130b120afc05692f30aae3c0405d859b254a3bac467461b8d72239c34e88eb0bee124c463852b23522374144862307a20ce447046078bc202ea2fac2d128950676357819c8b5342e4a2440ff888e2bca05ad03705a202d419c82e50b12484c51880cb01fe0b34551817911d2235c775893881ff05e407f88eb11b224940cf83d11db503fe2d488e128c6233a02ec69d00b902d657282d120fe010419c82e5084a1a742c493bf242643fc05680cb01fe03142b885f501460f5c05a45f595c22b7457182cd0b5315e41e88fa081ff03fc05d81790b37241495288fa863b0c746af4059822e01622c8c11b208515fe16e8ade8ad702fc0fe8435225515466bf81e31ced1516509817311fd14d62b085a48a4305e449c406d8c6a1a8c6bb806c8a3f1b248b94517969a2282278c11523bd110635783b888770f9c22988a4882f02b4a2443b996ee49cc5ba43ab87a215f42d443918bc2114c3d4438f86e6223c455437382f229fa1abc17902ee12ec1ec894286a71594051849f09761dac3a5903d230e453a175c0fd05d50d1e2288970868302fc0fe843502dd0c662be819187a20642175c4a106310a662fc8af884e7201c36691f684ab091c7c442138d3e2bea107c3250f1901a607182130cb100a6014806883d740d4a05417d87ce10ea0a3d1950b0d04ae20b8b74816b158c6d740b385be0a1487040a1841e23f2048cca71daa339a044c975139615fc4da4087886a228a036c4970b7a11043d740298052075c0ea8db880d33cb46be81e31ce900a675d81dd1ac1000e014805d18ca318c05980611e36000c1758ea1018a172a001c05d0166318c632802900c23c6c001805d1a220d4c014805d18ca318c05984f90c0d01862a683c3202e15b4015c4a502b5000e02e8d11005237bc0308fb3125200ac7d581f3028e017401480611f66000c05980cf1b46028c1c78a5b14a20f74529402b80a6017405984f921120cdc2788f1b011207cc0348fa3075a00ac139856a80d3022419b805d019e368ca2986d303e6151404840618f7a00a602e8ee51a2202cc0308fab00d23ecc0148def25623c6ca16806d018a368a036c05d0006075475080a30aea05f2014c1bf00aa017496680290e263e8c36c8347005501a602e8d11037e015400180b300d24ac478d80cb1f460d1c01580c50da6) (ReplayFast.packedGroup 6 0x1aa43588a4a88cf1ac446043b785c61fba04fc4a5278901a6034809f076e0fce16987e0876f027c1e383b70d0640c42c843b7813e0e4e1e3832d82ea02de35786a9149901a604f8069078e05d405b415f95ae40c40a340b7816e1aa481883b6816f1aa4504409f82ea027c03480bb078e124c05b815f072603ac1f98b7d065a170414c912514320f441ec85f7141e20443b38848865b0f1c2498a15087a2df452585fb104a27cc2bd82dd20920f141e883d9146a28849fd832d00fe11645e743f381760e4c0758069013e02dc21e83c7092628441fa90390f664e7c4738a48872702ec034809f016e0f1c502839316fa28244e883c713f210f4871879d208e1ec44f24393878e48cc50280bb02be124c50888e71736204403f82cd0ac219642dc87b682bf0f1c0bc88d923f502de04f806901760f1c24980b7276a057c5be82d31822105429e853f03f603ac1638e991c663d7410f8cd704723d047d482151faa19a4922830583a221b20fdc9fb141227944e8857b08c9057e05b93b5013e01a405d843d078e124c2f78a1102be03ac1fa8ff920721dac3d981fb236e175c80682f11126147417c91971c9e06ba0fdd08b1445057e1e38493140e27ec1669374816f01a404f80b7017603ac1e3817923f62e5c45740b7878e2eb204fd03100d202ec1e3809f05a61ae40af80b708b60bec47785cf05b206ac20a81fb01d60b1c35c8e3b1fd652420fdca0913f227944e8857b0f62067c11487c31cca1c740e981fa816f01a41828069013e1ae416980b6860b0f1c46b415f8fae027e8188069017610f41e3849307261734182882f1412293407582cb0b8a40ec1fa84670eba3fe481c86f70ed61ecc0af84bb246e422c2e98659013e0f145178a25147e442a182c45b078e124c3118a07142e03ac4fa85fb087a15ec16e87b120921efc1e283d107b23fe451b8a2307e601fc19683051815188e21e83c7092646dc31a89f913ca17ec2bd82dd0c7e41221c9d03100d202ec1c985cc8baf2824a0a8a4c8b9b10f41e381790e923a422e1c5bd11d10d4610682e31eea1c041a1866480d30b5c1a88069078e16460ba83b687830f1c58243b78d621abc46d8b7d149501a61a882d702ea0edc99580f905a2164405d843d078e124c2e683c10bf201a42e18b7d105e20cc4f190e3051214ac3d2862306321dc41e28a250ba628fca4045c38bf220a44fa8a4d13c220ac0cf82e70c8e0a2429593710c460c641d58ecf078a288c51b8c7509fa482ca4040698bf20f1c24985bd1736170c2de89d5230a0b342b080688b8717e416882890a56471c0718155230a4f4a1e0ca19102a205c4f389d30b860b9c2bb857d231e283c2198295078117361e38493149628544f989df05ce191c5be819f26e2292416685611dbe506482285711a4a466451043b78b2202ec16883c711ba23841db8a27119d0ede2fc83c702f2231445888af05ce191c144819f26e20edc8e3459198720f1c8d0924a86a31aa40ba835084230b441084417807e00f412f435185ae0d4420b80bb078e124c2c8932b0b9a10f407c85d70bf618dc40480f9087a1a0c33689cf101615ec82483d107ae0f644ec89d7154e275231bc5fb0d0610f487182890a561e743cf83190c46411c7fc83c507a20f5c3d8880d09a227b44f58aa713d1175e2fd8827104a27cc2bd82dd20920f441eb83d9146a28ac5538a208b9b03e450a89e70af6274c2e1c817102a14ac1d58465141e282c8be8ff70fb1164605d82d706a2105c21e83c723f60f1c0bc88b511620b7457988ae8a4f0fb460b4417987205d41e3838f05c63dd43418701283e083434786e701760f1c16a85bb02f2179446085f7116215ec1e382d1092622bc2eb852b1f4e055442443518d060b5c05d864d0d76527c0ba86830c9a1aec16883c7082e4cac9cb862905b2149c3e8841d084a0d4416688bc8a4f28542de8ba2882f0f1c20b86830c9a1aec16883c702f247ec16688a2882f2854a7c88b485af05d416b431188b6223216bd031078e0b5c35783110b86116c35485cc862340c41e386a91d210b5e81880bb087a0f1c2498591082e116c18885270b860b5c2e6c833111a29322e1c8290bb61ba216bc5fb08b623bc9d480f90b8615ec16e9049078a0f441eb83d909a2009416b807f27f645bc8748a3685af288c16b8a1a8b87116c4fa85cd1119149e22d8a17102a205c446431188b623bc9d480f905a2049c8188611043610f41e3849311861f44418882f105a20cc01283110ba61dac81e82cd0ac24ffc61a86590c6e18e42e1870b144a50648ea829b0a4e1dda385c07f05ee000a2e9d08b097628941e893fb14710c4607c83c7206220cc22d88ef105e1cc416889f70c9a124c4f181ab033e0b342b08edf283241140948571288e28942e984e120c60c44385862e8fa323bc07c90ed0fa123b63df903d0e2520360c581850cc91f461e3880d0b9a009431a83c70926273c38985610f5a506482389e90fa24fec4f648c381f20f1c2498a1913ce4bb42bd8af508ca0ee450583d127f6283a20bc4170b2202ec21e83c7092605e481888c5118622d445885fb280215ec16e84a520920f5c45c44178b2202ec21e9031078e05e474888b50c6a22c42fd8179078e124c2bd82dd0f62412494587c307a20f5c45b871d0f0e22e47fb8417115d16461719043023e)) (q (ReplayFast.packedGroup 6 0x63c44d45d38a8e1b1a2d5c6bd1aad161e2b884a10c3a04a482292272766489491184e1200e05342a682c287b7080410b864d175a47ec3478749270e4e7a18fd067232a4d6418f83db0b0d091625093b2842f080432683e708aa43c42e986bb023604f407a93b50a7a1054946918b048a12441718217297a031c06880cd09a21e042d585cd0bda01cc2df8fbb13123d6449f45ed8922258c4d085612831173629e85a71d863e340e18fe28b571aec8ca9359244e17b4283858508be232c5498aee8b4f259c4b194a912b1091632690f108aa0804248830f0d764ed420a853d02ea14fc0fd8eb91f0a087c11c824488d33b0c7f381e31b810c3e22a83e70ba5080681b9165061e05d4100839122ca0c3c8b284530922158423485bb0c7e1edc3da87710f1605e484588b1118a22dc2bd85a70a6a06741e8852511722a2c45d4201a2ca0c3c0ba839122ca0c3c22982e3122608048b286030922158412285bb0c5e14948ea880710d21c4c2bd8978848b0b34248863f0f6e1ecc3b88725211609149da89fa848b046c09e80e3048a063c9da89d488d30b8c8b284530c0618bc2e6852509423a4438987b50f1605e445c83d70b550da682386351d0211a42bb8368861f0e44248830f0f4624fc4a885610592502c3db877121164ed44a147a3861e0e4424885610f4616ec49782c9273e1eac3db877121162492497c98912d238f44a747a3861e15841c884530c06124431785250f460b243d591d5124b4ed44d247ab8922502c3d687b7208e1dc43d5908b276a25b23d1c98912d21eac2bd87c30f1614d2187c39108a612444ba85bb101224fc4a88895127a4e7c224857b0f6e1ed43b8878b125e0d5c29a882f07a2149418787a3128d20262b089250592202471249758722114c30184910c5e14944ba893f12a224f42b082c90af6502c4bcd3830a6925d61c88561124a0b2474888098922502c3d690470f562022493c79b124d11964aa846512f9253e4c48561226d1c864b2894f139226544bb8721134525c698089c492930a34140889c85130a244bd828f13250a2614082891309230e46181a292731ae44c248c382e61bda07fc0ff02ee230a49bd1d70c8a449249ac4a129b524be2249296925b0f5c4ad492b87b2256248fc30f0bc51ce649f915f11291a160a293a68c8b0f644c540a187da047c050434d8c6a45c4342857b1535042e03280bb05ae51bc21e891f12562ddc3b68739021625944d1938f0699042e05d8b770ed2411c21e86450c6a042c2fd87ab12d524ae1e28aef09a20dd484f491f902a24a2395ca1313e21cac4ee48a9923e02bc47246458176125c45486350c8916a64b289cd132a16a44bb4929934a50644b3464580d225043228942922f05dc48b488f911e24c2492c1771135215e9bc8896846f215c354884e8467387411b8233043a37e2491c9670d522582490ce791311246e4a886a91295119e23388be8def147437b491193120f1c568490f913a0f1c47f490992660f1c4564905891a28023f9c7f303590f6e1ed8b4e889f113c14890e092073b5c67281c11cc9228e6818f82828f051c451490192020a3c1408a14920327e41448a0491af235c566828115cd23f64c38069159d23ee8b4863091eb097c06d825a8e1f269c67d446188c21c3a473c8e7114d23ce47981bb03823bdc6098e6491e7339469681b518263362478c2db05022a5a474c1b519b1236e75c8f85038234b2423c84711b61aa44e6461b85260a344c242718512067c3d882dd0c3609c43e045a985ba15ec2d4483b908e20ea473c6af11552386172939691bb1a8457548db8d5e211a46cc2c502b1235e1479364919f4b4c9688e4f0271230e49e89410c362542460c6470e620afa45ecde71bae06d46e848af88424e2a454ca4700d22542416c8d3125e068c41648a587ae4282451cacf111b1aac566487d82ea22d2390c72122f120ee41d8960909325e40cf8996908f271435089c68e1f1c3c573483b938e27144c889730e56229a2cdc83b23f620bc74881770b3615ec739483b915222b428b84af0b3520ce1a588469063229c35488ac905f05dc1eb8944905b24cc30d88fe90570ef41df8333201d20a67a588be8b47483444d41a38346168a413c967127625944aa8957170e21f44ad48259a6634741f88cc4902f42648aa4815935e157c4e64811898e08621fac44307e903fe44e889911520b7407f480d8bee20ea13cc5f70c6a1a7c13c480b80ba00ea13cc5bd04f24702404c17711311f464a0872ba80a0b7439591708f4b0b8416f896a8eef1ddc4a742cb94c20b2c225477782ee22aa3b3ca8500d2258a3aec3d912d90a665308a67053225823a4c749258224ea3a4d2bf1f9641b238ec72121c51c3e23094728d4b1a944e586a913851a9635886a5138d1c2e38589c90d5e270a385c6b10d562712059c0b3088e05dc38540b3938e264445389c5089e02ca385c8ad113a02cc45546f794861a94523468f97760e3a332d2250e1e488a328ca5f14c614b456040b58c0602d231fc2cd271118de12f863704b918e65328a768c6f092ca694623873e4c7c1d0460b85c60b4417d91a10d750e46171820d04ee1b9c1f385e10722194412d45d7851e3e121a4c3d90691174e259811b1126182c45245cd88a63a7a2dcc2d105c6433c3dd87010dce12040ad8c148a3b) (ReplayFast.packedGroup 6 0x1cdc50383c7159d03260088013062d008e7498c3503a63c3a00fc0110bb61ba418880110bb6008c12f86b91e76526c27c90d3094a0b443598b350cf6337443d8359003e1ba430980690d96498c20b81b325963a442bd86a90e9234c477d81bb1f15008e00885db0d723ceca4d84f921a612942b7854d0c3e0b44359867b19ba21ec1ac801f0c821ba430980bb00d24314986850b049633f49658e910af61aa41e9401f947a0b94a64401180222df42684019858e00ea008c0e10c1a00446338018802300443ef84d7099215cc92f88890ffe21c4166856501463b9c6de40198022032418081fd1bbd00460088023003e00640cc8805078e05d497541998416078c22387df03321fc417f83030fea48dc3b6876121c61fa2181c0e109ae132418142ff81c21834064830124be319c0fe8f4f0f91066607080c905fe135c264819924be12842b6886e8333038426b84c903320c0e25085e683330f1c166820b0022135c26485730606066416881751106206a181c3c7059a12440f184470fbe0c14168817510d6206c40985f9050a48120f1c60d0fb90386070856109ae132431f856d0fbe00440f1830305f2186a181c0c906060c0493341e381920c0c180926709b61834264863f0bd6135c00f8dbd1fce214c1688fb103b2074479740e181c218fc40240e18c7e1834034888511121aac31f806911120b343068885079202ec26d84c90bd60044011864d05a204244288199219203ac81c8e0701c21ecc0f186588c9b18fc0348889059a183444283c909b613242f584d70ada4e8a31fc6650c7e1932332c63f15761f9231fc01f09ae0b4c320863e8c9b01a4a1f463f83a218761728be48c37065c182460da062134626880cb1099179e2b6940e860b135c00f83048bcb3d5c74381d31e090a4614885bf0ee5175e3e3911b28f9173617287bc8957046c44984ab04fd08fe743823f1ed917160da8edc8b870b7c2e1459b89224cda28ed48d0a3a3afc0ed8e768a3b074c0f08f2e8977046c22a83e713821834267840b09463cf4169909506b2462c85680cd097609f4a57827e8977162480a852f16cd07ce9e6831310d907b60f68e5303e637120f6c1f703da371a232c0a706e2306a226cbe1191607145ae4005943a347c3cb800488230f1c01d43c19962358c0e28db687274c445f04359824a082c84a87d70d4a0f1c0ba851c85ab076c6e3428f851e34d40f28dce851f07840ef8d3a84a3082c84a8125051e508481b806904a10a3e1e086a484a3246c0bb8830842335446b881c31af1082e092869d039a40341c941cd824a1a748068846824b09440448b7d2062468409293b5061e01a447e89c912ca063c147841506b10496044825116fa40dc1c7408985c617140448125187246ac3808f750f760c7c16a85e50416065a092c08905c617141699257248e162c60092208113171432082e3011230e410687011eea084412c825b0bce082c08140898b8a0224608411f889a14f432888da811317342e282d3206e022408f8069020a1d242d191fb0a56063c344828f10663a2a08fc0890b9a1714169903705c607342d184a307ce4efc320874923f6063c14783590a562f14a8a84511d16199469085bb23be166c092811f07c2101c88c43598a7a01cc74541cd8b8a0b4c04485cd206e2eb4163874910ca47ea044d3b5011201a405d848d039a08564b489890af611920e6c089017601a42e282d305c64ed408d85cd277e40dc25d835922de04e413d827f19ae0854a8f820b03990d6608d93bf0c8201d403d80c701a20d6439882bd042a042409e86890cd6104225dc6410572488415f8215090a12ec066902c8977123421e811b10da156c33489290d12038c727810900f6012c8b7827f035e2cd41d088e3078a12ec8928769129a49644da40898b8a0b4c17185cd276a046c9df8641206e0f9c22a84a3251a23bc8c580c701a203341ac8731057e155c550882b0912175c5b3853d0bba022496f8a9100e60a3c61e45ed98a2055c5c045d7892614f45b392df02ea07ec29f818f17a517363eb85c584a240dc1c78c39276a094481b846b0d7617140ba89cd1392268c6e189768b8b14f450389e1149214fc2eb446b987210549da811b05c6180c15d8821016a09fc06880cd08d611dc80186f30dfe0be45a24587820a1a22208c557056a35ea128c6af014340dc0504201997a330c0ed8cbe81430284208864d040240c48d085ef00d202ec10b82510b4647eca518748882308040509031234201a405d821704a20b142b086590f6e1ecc3ad87610e72168c8fd817710ad0f6e32388cf2869094605088930402468446782f081430d5c10080bb0c9a01a41ed80a10c16193435d85ef042e3ed416485a28143180c100835705c6094410691ab0e023dd437380a111d5094605d80690b463a441648251101222521edc2d107b617142d143db85a20b1474888010f6e1d6c4048738876b411427c907c86af4ed410080bb0c9a01a41718c39104217bc10b84910c9a1aec20a85cc842f16f42e28984840340dc10b82010c9a182a18fc5750769085e1ed821709221d242b09419063e11444a18177113d0c7e10b820123f6111c3a4852b09221584a0c82e3297a0f6c32684110b0e17b435d82f10aee16943c78771246e4a5c1ab831f105e22821abc357113d17b675f8f890c36))) (q (q (ReplayFast.packedGroup 6 0x57c019407185a2051a019c32d05a20b4c56281e32a220b4c16886bd05f21b8c8418f891f923f7c6de8d2f006613a40e38131068a01c436986d70e7a1cbc185829b07de184430b85ef1fcd0cb636a81e2860b25ec1e3924c86030b44138ce5112a9078e182823705a2544417c832d066209c40f1933b23f203348b7830083c7544411b82d1060a0cb4198827105a62b1417c82f5204e0d6406280cf019a06ac9098fd703c60f5c4fe427185a20b4c56282c504e2112c4c1427185f20bd47df82d129a2191c88786951572108c21b860504e2139c7f5813c866308dc0af432d85f208dc16882d3158a5444196815f21e50cb617c82f5046e0b441698ac52a22057c7df8dbd065a0a8c1ac827112f6028c55b432d85a22b0c051898282bf0b4c168815e860b08dc16882d3158a544417c8f8902bf0c0c0af8acf20622232181c2d101f50c065d685a2847b158c2b08ae0846f0b4c17a8301046e08f4527423786060c04169823710860c1434190310b221c2a182c32d108d08de0c7830306020be416995111d1a0a041468237108e0cb4182423785a6403411b430585a62c8c593846b11ba2ba2181c30105f20bd4169951123f240844238a6b078e063c4218b27051a3a32180c0110606544419882f905ea0b4400780cd0ea20344063830108be063c0448749201a4cec302801700fe01ec21991111fd614cc39883bd0aae20da181d51106620be417a82d3060603149098305031e3afc7498dd110860a040b18359141a157c50b433185f20bd47df8bfd1d56075c1518f2086070be416882c50602063c181830523f21044a5d43058e9245bc99d80898cda02245ad430385f20bd412482a317f90c0617c82d317be4fcc5f0855705460aac154848916d61fac20184a6846f40c423042259c3207546a54215816e05dca0341fb8ac628b20d4c62b0dea52c484241999e1e3e240ee8d92804300f49ed401d831e3afa007c1fb05f207ec1698199002207ec26e84d9030a0084007801d0996062c17a81a9044a217c2b682150ac23d4c7c4821f1d7d08960fd82f5030a062c11b8bfd099613642b682710ac207ec17a8225107909c67a982631f1108de0fd82f5044a20f43578838844b06140c3818b031e0a04743874f1ca9085642d86af10bd07ee0c4818b057208540cc82f703f60b241638802842b4efc0cc8189030a062c17b81fb042a008c118821d1d05085617b871b05ee06240c2818b03f61f8410a8d53043a089473481d91aa908569ae8185030e0e5c3f387fd031e0d6425c82e70d52212472e41fb830a062c02e8ea11e92087c61a41f385ee14720ccc7ed109e0f1c5ca40fb95ae0e1456740dd898648b205ec4712429019619a80bd2645013e0088b7d0c820194027835905a6066407d93bf057e26a40a7814d0e2a427c06e8017027231ac03440fb85a6013c1ac8065033242445be82f7082a005c0f980fb106a212c41f8237033e240a0f9c07f019a03445f884b9096e07ec0ba821481f7004420a8b7d0c820d64169813903c601a431e80fb1fd640620f1c95503c624844814017802e01d40648138833300440c381ab25ce004c18b813880cb013c032807f00ea01ec06680d10331078e1d789688333004432083590dbe155c0c482d316fa1cc455080dd00d22164780853d0ca217b2032c011009e0d640c486df00ca45145be80dd00d2448488e813881bb25ec4aa8969131224841d7857b04e224e477d406585a601943208c010aae023c04c8b451e02335c09c40658aae09ac04c86410272335c22a8c411e01013e027845b0d720b4c06e87d7152a123c3f994e314c201940a0916f16fa045495a8ad110b249142bd813b19ba1464807886c8277338c76981c11cc50196027845b0d720b4c06e82fb0b9e52bc53088ef00ca01fc03d80cd01a22afc296801101c60b4c42788591592335c3988ffd092a09ac2ab8c1b15850376008804f0d720b4c54a82fb05b2116c477884f205e414c09c93932222280c0868435022a1c2403f80d1004a4ad43648abf06ea45d44c18ac70a5e0514776404fa0462b340cc8abf16fa153c427804f2282517c9da8ab9159a298438e8a94809f2b340cc8abf276a2ae403f898316fa2b4416f82d31016153c2fc8ac30ac6028c02784a301ba04ec09c90cb05ee369a09dcdbd02aa2c2a06ec473158601fc22c82d30cde479c33880dd0ade49bc83c83630ede0ca43a28ac681bb1534a23861f01ba52bc09d404f83322afc9da807f16fa0b4c320854f03c6013c8f381f30ade153417b89a883e713e42818bf4809f066455f807f05a6190433f804f09f6141c5fa404f909e0b4c0cc8abf13062df4561856301464ed42a781e3009e190433f8fd524ee17c41808ac30ac6472400883eb099e2b4442787d90e622b1c1bb85830af2323c244404f8c8201fc22c93b51aea013c860912105fe19fc2ea8301060607cc21890a283e70f9c0f943038022133430781cf015600945c2833086030bdca6542ff80222cd48f3856f0c1e08642a6900908f6276a0f1c64115720b4c566867d14c24cbc46341998022078c2528337109e2df43208199158e0f741b6920f05fe101c054852685ff238c17f804b272506661e7819885ff004432084a5182e0f740d088e28417077c73841e395860f545be8199959a14a456890911406459c54a40e1930e) (ReplayFast.packedGroup 6 0x4a4a0880350062153483182f90c560aa417a92b102da0b440648ec31f863e346fa8fe302c6070c4e840c985ea0be4050c0f105a202ec10b88fc80630b44046812928220bd417c8035058a156c01880c901e202ec47e8983091a028410b83050dea0cd44c481eb12d1032676181d51b8100c601a82f9072604a4168808d28220bd46bf8e771e6600c406480f101d6049c08240f185a20b14034844b2702534456640eb806a0be41c98d7f1cee00c4064812905a20234a088f3302520b44046941105f2411405d88fd1136085c37a862b28520c22064c03502520b44046941105f23ccc6bf8f0f000200cc1bc8e1b02a604b4064813901e23c8c1c480eb070903c6078830c81d71214239939301a201fc8bd40c985a2226a046c2f505f200d4822812900660b441f384a1011a03249a785d32036047c2b686870d2e1af42a683930dda03ac6778147086e1dd20a3c2a505ea529c82982f916d60b440a58bad0b4620ea075c2d10d7a0be41c980330636406c1f384210846109422983fb069e090c32882a081930044604808d0066128417c803505a2003c075850307fa012c2b6854d072605f406c80c9029e0092075c08d0066128417a904502520b4400780c901d6051c0d780cb074211dc241848502fa0b0c1d48fea854336dc75c81d51e5503b61f390450252140491383ff01da091a075cc09011a00cc25082f505f200d4822812905a2003c0649213035e03ac91384f507fe152c3fb83a10eea034414a83770e9103ae168800f019200cc25082f505f241845ac9067126a0ea47338feb01d5051e2a682a90556155c89e8f34811b031498f808c823f1284a7e9227081d0236019839b071a0e5c25082f9208a02342a394e120c2108421183bd2676160a046c2d1243200cc1cd84a105f200d4094808d244e419c20789350086040406d80cd01d71fac08f408d802200cc1cb93ed073612841f382f505f200d4822812905a2003c37a845316b22ef4343921b200a023423d8c9918da32045d282c302c60eb4a3c8a37014228ca01ad045025200cc168869d028e1bd419a856d0a8e15242a680eb006a504415083af05ea031404683b70c9d023600880430942003c40e808d062d0ede96c8c07165e2e721d7c03302520b44075941109421a740a386f50ada152c150840507420cd422985ab0a9a151c1819045001e29ac0c787f701a20324065864f20b206bc0f68bea82cf484c3a081671fd90c2e3508a4485431a740a386f5066a211c09482d101d650442298033094216ac181904520361a745358775031e31f48888b2681db10bc3ba40eb8d3a051c37a83350c9e1a740a3862b0dea0cd418182d101d603b4841822a81db1a740a386f50ada15342a483350606411407641a99af610a431640ed98124314315803305a20c2421183af0542053407640eb80221a740a38225208a04a401982d1001e0a94075899d1fd60edc08240eb802200cc0a393fd03521a7411286f50ada152c2a48547066a0c0c168800f053a0a9442380bb01d60f24185839d0d9a35ec31643c9a10618aa185c30b03e237fc64482391c7d0c2e6a481d51c0906a6008869d028e089437a856d0a9a152419a8303208a04a401982d1001e211c185899d017603ac1d781a91fd608647098e19001a08e48ed8df6875f0bd4161430ba18a18ac01982d105420a940a68d5918120c2421180ed81da012c493810886134074a218104844b107c217862c828f0c241d783c9164612cc1688129244e01c434e803326764d0c806864705ce1c2c21184370852151c2b6850301da3fac152840d0f3202ec03480eb028e0892184c07107922c8c25982d10252489c34e803326764d0c151842904560c24250830a875f2c8c82283d30d3a4cec9a18429075d0f4e1e48b2305a204a491380710d3a4cec9a1900d0c8e0b9c3858423086e151c2b6850301da3fac20680bb00d203ac0a38e0681db0b44161822b08e60534830810901da04121e4cb230d3a14142b6854726850ebe2598033228a0c2499d900b072a10cc1ba43858a061a1c376866683df07bc73481f503f23954a228e8e810f033c06683610aea033c0668bc3178a021c74580cf1d1203341b084210faa16747464087810e0d921bbc90306ee06ec47443779a0a06dc7494335802241142b684d90a8e190a153c2f705ea0a9a198ce7503be35f2153c2a7065b0cb40e985ca865b3a840ec8d6283f707ec7508d6303ca3afa0fdcb1703c207ea153c2f705ea35fc73b81df298d07ee0ef8dbc83c73ac40ef8dae833315840fd40978ac20dca019c1e305a2300416881e3012e0b4c0198415160100ce169809710860d6411e82a705f20b440f190830c561b8c0199511024e05e4141870b269641c40cc42a784a6078a04bc1e304a6025a0cdc011001e0b9ca689359102d025e19680332a22025c14e829a812f0b4c196819b0d3a00cc16881e30d7a544414d86e321060a9c1528139198618ac59388e7096640348aa934323f250242118467081a02ec034809717c624c2196c87f03c50c2e66b914485370a6c1858f39045e3e1a185c29b047608847a8419b8066078ca8882f91f12066c726823b04a63f9a0cdc2d305a20b147e0819b190e3f9c2638fdf0c56088c30b8f531fd640341ac844b138502de0b980b68537392c71082231c55051e9bd87888067)) (q (ReplayFast.packedGroup 6 0x24c2a5950f10f5024e2b8896f01a2001417d80c700fe0334049850101420ab412d8c19009d028600280d105f6031c03f80cd17e214cc1df82e719bd024e3bc9017014101c606880c700f601fc066800506f601c437a80930ade1de480b854b01430efc2998bf081270044002807f00f6034403886f508b6033404983b520fa129426983f922f62a7c23e847709e2427a049c00500fe01ec068807108b6031c066862b0c6210dc888865f01264a8485584a11a2e03b2049c62b1fe6116c318911128f210bc21486f500f601fc049846f090a155c7fe820e81270044315807f08b618c4888865f0dea303c1d0856d11f613642a693a90dc101c61bd80c701a203340fd886d00ba155c818882b009614cc15283a5002a1284179404b83c607840f28d5a802b034406682a5074a128494e400580220b4401982f9001e10540028029019a034403f807b018e005422d804b05420a940d0929d09fa1284a59907d074a33d43008477022a10e2025c2f905a210540028029002a116c03f80330c5618c4888865f054a19cc018402986ee194c46d8029038607146824029a1b63a4a00ac2a10022031c06880cd000a0b4420a800f05f200cc17a8015213e33d42328fe1094217bc15184690fd6028200ac011006603440668681054a0b4420a8005001e0bd403d90ff018e01fc17c801b022a1e048c08325218611a426184c514224ba40e888bd02c60922002c01105a2105400782f900660bd41508029000a0334068807f00f6031c152868117b20054025801b0f0246041928093218613148888b2303a2036c41b404b802201ec168800f213e33d42328fe1094201c42f782a3021208aa00ac011086e045404984a119e9001601482a105a2105417c803305ea45bc09c8005002a045408c813500220b440078483090e1a045fc80cb00960094155809c802b0b4417a803305f210541508029000a04e48b7814108aa005409a8cab17f104d634a82d31645005601490a30a7a0b4417a803305f210541508005027245bc00a801b2412036c13d81ab04ee1a542a781350fa509de2aa8647026a04fa049c68107461a548c08276800b004409c916f001e033c1c19245002e127408a827b214606ac29e80050972235c2cf935480530044168800f0066116c4778029019a101c08a814080530a8416982f900660bd4168802908e211cc250846b01260e8c14a807f00f64a74179d1810c550a5622d916f02720504a2181150e69024e22d80d107c20a5409c8775288651e466b84cd22fd00a615082f9006600a4241868117f253ac06882950272197ca214029802200cc17c82a105e64e34169845b11de0bd4168800f012610542ff864f060616240c7830d074a155c1b88249005203040fc81f11b8d0c3647782d1082a03440658141231610ac21881ab062607b401442f388b613341b794eb074a0a543ba42a5819a0fda150c2d3006109de8618b2284c71944163824380e614b44d042419a4a4cbc29e832f07360e5c448403b859a01a401d4135979a1a9409a86f6846305d400c4153886a109488b403984621a2410d8c191fd600e43968128822f0a243e940398d120404021800b043630647f584d50d3a00e40e882a680731a2410d8101084a012c60c8feb007a08c40949513020a045c35a86b90d3a133c0718437086210ac1208d252422054c01c828900d2235a01cc0bb0436518401c829882a7054c3e9808884631a24080821b1832010c4368feb00164c820a9c1531ead07ae1448901026b05d446b401984360062080c21b0d12306406d8135020106ce0f081e51aa906a68a2886c826b1a2410d8c191fd6036c0f58135084a0424a898935269904d600881eb0462086c007868918323fac32481a901b60464012809b09421094a89848b110204d408b8437108606cc11fc69d288608d699d8b228367004410d800f0d12306406d80251fd619240d9808f03e60afa0d9c0110d12086c60c8feb099e06cc440800f01b6009443682ad047a06640ba8235102a0b7c0a988271a0e50ac7ab423590da06640ba82ad18e216dc9fd85610e4108c6008821b001e1a2460c80db0232335c01241eb8022086c00786891832036c08c80251fd619240d481eb0802026e00884310856122451d809b10d907ae344821b18323fac32481a9086210ac3768689043630648f38fea8353004400782af0e6204644114153847e08d41188ea8828f051c5e18c43045a30820a3c147177e2f6a0a3c21f047230b208fcc4717c2087c61840f188b618ba075c1c119e10326904903704320bca046d3990e2500e605d8069126d00d67998e1b07e23c8a018c2d1248e04a4168808d28220bd417c8035058a00c43f5824301c63fac1ac900d0176041422589c70fde27143ab89c2806304a4168808d28220be401a803306f200c41ce8397073603247618f8d1f9a3f6c07880391fc613e4075403989ee00e40e1833f233e5212075c12905a20234a08803505f23e3464d8c9d05ea3f0c2b682470a8e0a947f48f550b2e098c7f185ad04ee03aa078c12905a20234a08803505f203247c68c9b193a0bd47e18033073a1bd412382a51eaa31e413180eb860a2ae2064c033071a0e74168808d0252504417a82f9006a03c405086f5218a1a1c064898302ce05342d1924520a5032611286f50352091a018c2d1011a) (q (ReplayFast.packedGroup 6 0x90c0df81c5110e3a1c5e18e55030e10ec0438d55036607649aa80611cd1021e06280871ae63722121cccb19f6074c0ef81e119ce329c98f9354848308a407080b105ee02543148071000a333c0e381c3037a2cc46668cc7030e10ec1208cd500c233240ec8ca1018a033c65990fb1ae509060028071199a076c6648c390dbd08a60708071012a2fb42ba8bf50341038604a80f900e200140708cff032e13142828127042e06ec7bf8f5d03ca076c6c691b11e11085e6948d0b03ca076c65691b119e1049e76e8ef303ca076c6b491b11d91038605882f700e2025409c916f0c5200140708125024e06b436f92f303564bd426184cd023601442b7856d094a078c10881eb819e06340e980eb1e1106367388dcd1d6e3edc75740eb83a603aa093cc39012904967ae81251d31046e08d8eb503a63ca208dc1e103b639c2070c24b294a0df2058c09501f201c40028029032e130c28284ff01623eac7ef8f8503b623cc1a18f2a8163025403880290aea03e40cb84ff17ea2fb40d04095816202540388005082a00a417b80e1110e063c08d8f5d024b0704685411b882a049c32840b1812a00440388005000604e48b782f70326003c00b80b10706101c24e811504f6428c0d5853d0342083a058c011000a01c400180170272003c17b804321fe064c8658455231606ac0f5870e812b046c06780b100e243ec05882630129046e058809500e20014092811b05ee098c093c071027200149da8bf521f6428c88483e10c6600e40278a5d0ae22b142959355140a23c466741258aea404c86a8bf704c5046e22683c1065a07ec0ef8cd917be39dc0df80611cc902c60388005210614f49b180b101c20cb40fd932f20c60f8402780d3031e4ac473b40e18a7a4ed49b1834b210601c400282f70272428c7f5842b086203844368cc10aae074406992e1029e42a415e83e10ec6190435d40e1a106001483186690072013a058c53d276a4d8c1a5908300e2001412091b103e604e47f582b8812b01c40028095016203840c98eb881c306340f09261263e3f7a058c071082a02c40e981e101c207049aa931f1e110386694931f19e102c6008800f05ee01c409c804321fe10548b780c51d163a8c6e681631202046c8c5827b08aa127204ac41516a6447c10881d903be39c46698bd11d1601840dd8e5e810b017438582c70f1a0382038c005019a034403f807b018e01c404a80b1010a25bc17b869d024e04f410b812525cd085e0bd821703be06e210bc217037a371472c8163212214fa10bcd5502ae090a093c6b9208a4ba40bd8127037235540fac1bd1a9d06e60e181b91ac905ee0bd81c3222905ee72b81bd1d09049e0ab81d903be049c72e8dc51ca621e42a693ad1cb5049e00881bd1d123a1c7348dc90312058c0fa90ff0eba27c2042c96f05ee021410b40b1812a01c403f853d0d720ed2042c96f024e0844114820f02ae077c7518e5f1b9a07d402b8163010a02c40bd82cf0dc908a697392e9208a129425d8a9f22f609ac23b81e30d2108466cd8d5d1b1a2dfc5c081d3036a08440308d68842f15c459a86b90cde34949748bb9041e078c6ae8d8d036a35a2107cf5d0b8a3a620f1c1d903be39c45e8815a821737a40b18f8e812b01c417b869d00f601fc06880cd000a025443685570096042c152868117b2306c1d280150916128488f8325098a131c1e181d109560af400d821903421adc66f859d0342078c16b86450eba24a40cf82dd1dd1078e296899f08ba14b41668afe8343090c034813d8a5a14ac57e410b8022001406680d1012a012c436855703122d1403882f7018e01ec03f80750a6620ac1df83bd0d6a40c4a22868d084210d421384ab0a7a1cc4244813d223e0af4a3c859d1102194485584a68097012c1bf4095802201c417b869d018e01ec03f80d1019a00140c2857526124ae498690ff054a130c2848c4d25d2025422d86b90d6e2a0c9d487a919be10cc54985330342078c4218199102a1e9408541e39f9e3bc40de8f7883430b5c050c8431f3e055c6d7409580224c2428485752572313406684c5054a01c417b807b030a4c34063807f00ea034400280a10e62068435d84a70c8e02545eb93248343155c05d857524a619044158bd7026b14cc72080ed0ac629b2076cf9d03ca36b2050c0a1244245da050c6bb012700444604071818e01ec03f807501a2033400282fb00e2024c076857526124ae415285090c52313433c84a7026a028429e880f14da3cac6db81d91f5504d600881890aae1cc417382b310562c8c244853318fd03b629e81fb223e01742d0804a812701fc038853d01a2001417d807b019a25bc04981350342411497481e3227a1bfc25080bb01da09ac17382ad00362c8c60c825b0452194407081091fc6351c10b40ed8126001406682fb00e225bc0d081e30ada03b415341e38a9a028415341a1802204d4049896f00fe01c429e80d1000a0bec03d8075019a1294607917b0342102c31e800f009e3fbc0c784bb03562ee40ad82a700ba1f8413182891d1504d6049896f00e2034400282fb00fe0334237847d08ee12142ab836d06e20a9c5f884b901da091c43d813510ce0f3c43b41358022001417d80cd054e01c484f81150f024cac002804f0be21f842d8933b0d4903b62b480a185ce2c8a049c011000a4d748f38571166a) (ReplayFast.packedGroup 6 0xf9c22a88ef00e62c4c39880650ae20914250807525be091a032cb1300e61154477806480eb004425089b108aa23bc1c1873100ca00c40be92c925ba2e22032c2f5007100a6535896512c2259c4ab895322b615ec24886350bf61f0c945878b12b2067429a807f0ff6256a00bc2e7005200cc2b88647277e02849b8801701f200e408c807911de01d481380650842108c09c83e30a66018c8c7804b16be00ae12582b8802f00a401993bf0ae2105400b802b001601ec9c9916f00860362014c2e70052028618791a107b6224a014c2e701420be49df864726e2036c07c80290072046447780750842108c031918f019603145af8bd9057d00a606d80f905ce191c9b880a105f24efc82280ed012646d401440ed91de01d4032842306aa463a014c011208a40c4692855b01b64cac07c82e701420be49df9091000a1cc40498025080e511c958856d227a0bac3b3802900fe034454f848b01da01a4420895881db258454389dd059a4a1408540db81420be432382e7082a005c06d8129135209ac00d814f23e9036e17393bf0056002c03d80a922de03660d4918e8143001481882e7149e424480682fb26760b443258031086e45bc302911121460a947f5865f0fd60c0204dc96700d22a22039c18b030a003c07e825880730044015803900e6033409c88af01c603cc050802480e7004401c802b00e6038c0798025013622bc050c005014201a45438a550ac20b3400182f708763e444ee82db1872299a050c0bb000a25944a98961013a11045b6857b0ece40c44b3409d878a0f445a3409b802201cc002807f026e0344063904d01360dc4152801517b202741b3874b0096447c61c82ad014225641ec8960814301a44ee8a8714aa299c2ce82cd05b63e4204dc0d100fe02ec002913f013601a403080d10141026e4b2895b12b2157c94f40738176001409c9111230a034404d8367032e4c34152850901e21d9c06c8069012a01cc0768e4081b301844218e40813704e40689185000a097c0259181054a02540304071859a3e42030ca7107aa29d201cc01100562fb422a80fd215601fc06880cd0c6e10d408a87310bd20094984837504b2012c43682b70a66128404d402b8022001420a802b019a04e401c845501ea462c0128731011e45841738a6b03e500e60668139082a0014084849d022a0364422814108b617bc60c827080571054002886d0aae00e409c911101a2012c030807100560256034892c80e301fc15280152302447c07886890ca1018620a886d0aae35040304039802210544368557000a01c404a8455137e1fdc25083a7074a197c0688141231600e4138409599ae042406c80db23960bdc1738a6b03f501c633a841510da155c5a2806119ae04242aa80d928b101860088005137e00ac1ac8af500c2259449d895312aa0b24248856105b6209c1738f9080c339440ba82c728da1ee44eb402b908629d4543896114c20b243dc40298a9a041c09c92b104d6034c1ca8cd70c52096c15b8312800b0014038802b08b60aec477814122de04e40d58115010e28a404a802900c2063c08b90e9009d045e0088a2903be074c0da840703720844831854d194a07046b84061802200a4038802b08b623bc09c82bb0356050408a916f010e00145148095022e06d4203806103b2061c2a6913d20c603c20dac4cb2741061e6648e53037639a208bc011005201c4015845b11de04e415d81ab028204548b78087000a28a404a8431020e1ae42e790e9094a3fac007804f02b6101c6a98061043a0764734402980e200ac22d88ef02720aec0d58141022a45bc04380051452025421a85710d862cd48f386b911a2013c7f58709218a1dd417d8029031e1f843bc90170c66302c5cf80cb07be07b419085dc812b02c404a8043010a03860f28e8d1cc206ec66a40b183c202c468081b519c102c60e081b71da1025600880b101c206ec74681b303b6025473440e1802239840f281db00c2025472940b1802233540f281db00c2332404ac1892665021e54193f6810b01840f08caf0382363a030cca11a9e06ec6aa402b80e201848b7802b0d3a08d2015c08500e22fb407c808700c21a740028003012a19e40158717027218cc058402b80c2021403880050d3a53cc083813901e62fb407c8629010e14f49b3930f24aa116403c802b0a2a0382058cbf50342447c87a811a812b0184042807129e604e45f68087012a1bbc59a932f17ea06b40584095810a01c40838629094a056c04a40b1834233fa04ac01100e2021409c80610d3a12940029073049e3ff404a853d26ce01e40884095894a159c030808500e2001434e82fb29e6000c5f68629010e1fe40d08cff03c61c7c0d592f3042201440f54085810e018434e8071000a021402787e10d4a40347a694e7022d021603080050109021e6fd80610d3a01c400281970a0a14248b78679047d01860388005012a18a407c8bed027203cc030853d26ce194c22c90a300f210ac21a80e1262e00ae043802b285633340da8cda80574d8c05881c10376353c0f281d91cc200ac72940b1a6c602c40ef81e503b233540158cc8816332840da8ca2810f1c3c0d980b1010e329a070c011019e101c97740b18366021c6aa81b71ac9021e9b181df03b23a34734802ba65e00ac831406181620bdc04a862900e2001407082290482))))) (q (q (q (ReplayFast.packedGroup 6 0x27e03082d10c2223844e2800526010046008809e81c7004437540db8022305a06cc01101ed030e008899c8167004425840a18022044204ec011080d026e008903e80ef004403b4095802244c2046c0110c2501fe008873080f7004487f4075802240a2036c0111fdd019600884e0804b0044012406180c200f43088065138a2b3c591801880cb001434f8029114e260c22782dd12e5018601e800500c21a7c01488a7130600f403085bf0d3e20348ac879e80c300144e2893115d240dc539405980b2013c03282e50022001401e83c704a2018400786a70bee0d0487f806d130e22ac4db890520fe484c05d842512ee02b4250831b0f420b741d88153134501b6002803d078e0944030806d113616fc14282c9222501b601e8635241200141e3825100c217dc308828b272e0b14036877320fe02ec2dd8425087d01862fb889d132a01844bd406580b2184416888e080b3013c032808d000a00f4128807f00f6223c0ba82cd00d20b44308807500b2084a03ac0050d4e16ec8338075116d0236002804f007a1a9c0328251113a22ac44a909d0f821d8404685bb0b7a02ec833889f22f2225a046c6a7000a094444e8895213a1f043b0844721f2225a03fc07f0166225203fc447111e2d5443e407ba42e22ca03cd0f327e6075c2a84073865a3c6c6bf81df1ced01960278065000a1e54008804f00e6124401e86a70bee18440bb8079051605e43f186bb0ac20c6413c89430176419c03b83e7094217a4623825480f300141288179128101ce002838e80cb00f4002838f0bee018631a8060807b00f459289cd000a148201ec065138e1844591807300222364166888b000a24cc35d8003007a05cc40f8a4680e701944e382cd0c222c8c46c800512661aec71d812d1ec90196002806512123a42032c17702f200141288951132e0a2c172800504a247a435684910682259ca7f89b880c30b24148404f8c22001459186bb006615c4027891916023ec416688a080b30b649cb404f8c221aec591804f108615840bb8199078e26b2027c04f161205e44d6404f8ae200cc7d882cd1f120a4c4ad403ba5ae243429688d48073411c8b8854480532364166880a802f00644e14005800a005c01c802912c22df4008800510722f3418883f3009d00a600280170072258401480bb14aa00ec0308a7100ca1d9c02c8a67212a40dc5448b5b0c4101660088017000a00a401c89610176295401d806100ca1d9c41c82610532016407c82d905b643fc4ee40658022001441c86b90622013c00c863b18d221cc28f405994e229543b3862100b10186002883908b201fc9da9109214604e44578a6713ba038c0308a7b27f60f7c5e74061828a0b6c0868499015e15f437d91b30d0a29d420986f927c6054a01dc011000a00e400b8a551072258401483c50076116403f93b52212428c03c90fb0272041c457835f14ce2774218811509fa0084977857524e228fc16d8109080e4fec23282d1062229ec0ad92bd0afa0a9c7538f1f03a63e4a01dc3c5000a29c403083cf14f60db4907803b00b32df4544403b8022129400288390d06006402780f92656101c8bd4039802200a405d8017000a01a48488359087a12343f3893b12ae00e402783110ece1ac42fc803b0d6a259c16f89530af60164824845912550166008802900d24244002893b06b2255c00b803b0d6a259c16f87e70072013c18887670bf21ac408980bb091a10f425483e50f6215ec3e09049083602541e883d9065212944ae8959013a28fc061403b802200a4034800506b2255c00b87e70072013c18887670bf21ac407c82d30176123421e84c112a6256422c807f230a01e445793d501c600949fd809d12ba2ddc1d5876b0a4a3fe48b58bf48073005c1698039043610540148017000a0bec5be806912a60b6410d835912ae02ec246843d1246259c2fd87b10af619043df90491ff202541e885d7094a25741579409216100e60148069000a0d644ab80bb091a005c34e86b90d6a1d9c8eb85c101c646142d340298022005c00285fd081601cc589804f137e00a45be803906b22bd40088017000a00ec17c840b009e01cc4df802916fa17f4589803906b221645e68493058e128c118946113c617dc142831913aa190403f90a32282430409c9121147604044eb873505fe3d1201dc011002e0014205804f00e626fc0148b7d0bfa2c4c01c835910b22f34163803b1eca2a3457a403b85a6005a01cc011058e0f9c00c880b0d3a08dc5e685d90b021e6c9508225218a18ac28986768053005c5be8073000a005c4b0835912ae102c02784a308aa248c4b3885912c6111c142895322b61f043e283490ee225646ea914112b5005e0088005002e0194014845500e62c4c53588ef00b200e48a0803b12b225944b38961127611141ec863506ae4a5c825895680770044014845500ca01cc02c8017000a29ac961803b11b20b2c1919396807700440028017005201cc589845511de019402c92c3007600e60198571007100ee0028a6b00e6450484b803b00eb127c046403b82ea2752014c065002e00a4034800514d6026c54388390e2600ec3d68c390876411c336834c8053005c0028965170e259c4b083572122255c49d82df0051019617182d9002e0014535802900ca026c0348a8711da0d32032c011000a005c16c82e30052) (ReplayFast.packedGroup 6 0x1e52090c143062504769848002822f1414399407d85ba17ec1e8859a809b049c928804d022e049c0b08129000a01f48da8589039a211c32b8fe50ac21f3c4e6899505ca1d7a026c1170b1200140938161009a0474252812900fa211c32b8f31018e031406585751b7e0e8c0ec8031000504760268119818a032c2ba8017014b0e8c1d0850506de15b2026c117030a001409381612526047408c804d084a048404a809d009200fc3e680d3078a005c1be812900fa162405d88470cae0ee42ef8efa809b045c2c48005024e05840b4816f08e6121409683e102660124022804d007e0e9c17a8003002e04a4822807d20b2211c32b801f014a36fa099c169090a11cc2ba81970a0a5302096c48508e604b42ba93090a0a0e7a096c48508e6034c98a8575073d049e093811787ba02fc1b681fd241e20ac08e8119022e10d424d4127824e195c2ba80170d76061409381610252073417b807b009253f405d803f0d3a41fc9098153015a048c1dc85a882530de401c8058824f05841e380170079048e09189b3079e267a091c3d907a2266a08cc0a702924fe208bc185004a027402683a0822b114c2f0863682270b8c380411180ba3d9201ec379007200f2064c2d102b20b9c909856b07662d7c13780c8821b0314909410b8c722332080c6a5058e153a07fc705130503e635c85ac81ef14ac8fd40d791a6299c1458a84814b07647878e1b18be3cac0e3815d112d007e6888cf703b232c200bc0d705a6029400f908309fe3cec00b80f701de4d8c2c58ff12441005e1728016803f005c00f82e501ef005c169914c803f005c05280d70aea061416980ef0cf21d1c35c801f02d605b403d8425086a031406580c7017e0124206835f074604d405d401f85a603bc17b8678802f029406b837d05a6005c95c930d2612131428486790d6a337c07b824b0f5e3cec07e82d3019a034400291fb01ea007c295845d024e351c0cf899081ef029416980172612142433c874705ee47c200bc0fd014a035c1be80170aea0b4c07b90130092092c7e08f3b032e19e426184c509c613fc35a858501f103f6002874881f30bdc00291fb0a56049c10b81bb1ece3dfc7b888a31e6e3e042ae82fd0b5e09b4a84813281ef029406b837d002e15d416981390f2a1d2479d87af180a47ec07a80f72626155c5be801f159603e200fc01f017503e609c882d198632fc149856303ca257c6b240f78272005c3ca87af01ea029479d874901ae0df42ba82d301ee09a459b84c50a1219e406780c50d6a0bdc1b08cdf034232d409381bb1bc503de07b92530d6a03e207bc1390f5e03d405d8c050e920b4c07b8cbf105a007e034801e814b035c1be857505a6141492393152652065c98480490f5e04e405d80fd24a60bec35c8669180a03fc3a480f501ee029465f819f105a01a444e40ff85a603ca07ec2f701f31ebc05d813905a6000c17380410e9203d407bc0f702ae05546a18d3f0376327a07bc139003e2644453819f050e32f40ec8d64803f007c7488b05087a03fc8fd40f59cfe01a496540f38c821872078c6610149035e81b80d701db0b8c38083431ee9035e00b84150f29005e0c282d30436538c9239083032a404480992570d3a1ad435c84c3098e003418e80bb01ae086432083590022005c00c89ab0b8225842b1885481af086c808800b032a131492b90130326491c169857503a20a6c6ac81db03ba0eea059c94905020a3445a817511fd02be054807a813f0b4c33c409ba06e052c2e640658aa60192030c05900c2271c0028e2880c30164002809b25fe38e43d6806081370164170800513862714423863520a21efc3e2903d0dfa026c453810f0ffa260c1648759273e505c05d85bb0916118c1f384530f362d64835922302ca0c6c06b943d015e02cc4d9409b800a229c4e288470c6a41443df8ff901360e4405d8443092e0d4204dc005107501860b987131261016601e8059000a40dc41d4059929600f601e80590616291a02cc2e50c9e018402c869d0682162417d857b000a2c9c181903715d20b741418f6a80c31a8402cc005164e2c943c68303206e0ce457585890a5e0a0c1728a31123a3b4a01ec8d9007a2c9452382cd05ca0d0403085890a5e28c448e8ee0807b2364002803d126222fc47280610e2615fc487403d91b200f454389dd14aa0184389857f14cd00f600c88d9007a0a1c02c82cd01361cac54d87130ac215ec3da878b05ca0ce451885a50b1206f4770409b80520b3446c806113e21c4c2b0857b0f6a1c643c582e30e0216940e481c303cd018617481232526413c9cb80cb018a2f6430190452a3101665908acf148a0bbc574403d807a2914556903705ca28c47668ae8807b00a416688d9007a1cac38987ad208e0d3416c83410b1214bc7b0403d9eca30d435d94bd0c0600f404d81232526413c054827f0d82032c8228bd8807b27c42b0857b220e3d7ca708f6080730014308804f007a016403082d1013e1a7c07686bb007222fc4a589dd059a0a4c7b24039807a027c31a869f000a00e44538973067a258201cc61101da00f404f8061000a182c166869f02e623fc46982df0b8600e410980bb0f3a16ec8bc9067121503b601e809f00c21a7c16885f7095a184400286bb0bea20ec24f82cd0006318438980d1018e03343d68da3208e054443083690a5d)) (q (ReplayFast.packedGroup 6 0x36a40ea8ea6814307046c3407b9d4a369c0ef8f9080e3155c345855502cd019e2ce859703d501360d9911f0386071c650887503ca335201fcf5f03ba361a015c005002e15d406c82f705f21a74014803f017e00ac45588970ac21244a0c889f07c2019c15283a3166e0d82015c2f905ee036401f80bf06b200a4002869d005601c44ab828b12c61adc02692ba80e30d64149828713261adc0268b3880570d641be80bf002e15d4015897712d6254c2b08491283225b41f0815f00ce0a943e5824b1985019e1f08575262a045c4b78505014a4fa40a980d3032e11cc0b58b328057005c01586f10a961524033922102ce03f2033c96f0a0a065c00480170de215242a58117017e0614910944702ce04640508cb500ce05dc4a1402b8aea0a94100802b202500fe0148005002e036417b82f9007e25844538973138a01c42b0939713860a4c295807b1efe13fc63a407b8de24d8c0eb403f80520be401f8bff009900fe0148005002e036417b82f901fa39fc03893010ac20b3401f40718c2208c201fc0f7007e4c540f986f126c627ba01fcf171f223e940f885231f5900a6002801701b20bdc17c869d0ae200fc01486b700e22c0407e91fb01ee01ec07889151262229c05182cd1b3a2cdc7d240f186b2111c05f889d0e3a225205fc0692442064415c407b9cfe237c3e78899088e0f5c1a94071802e0014038835901fa0dcc0bb91fb02f203dc248894512820a4c4524071802e15c4002884301fa47ec07b82931ebe3c2c7bf81d9166e363a014c0170ae200149cb807100f6210c05f801900520dac077c173148a044c39540bf92e6252c4e393c705c249747de8cdf04d101ee00b835900f64aec3bb8e91259605dc3e84071802e15c4580807106b201ec45588ad0a2e227444c84af02563bf203dc06908a648840ce407191ca24c4453882900e100fe00b82f905ee0364a2082f905ee061403d803f0092036400b857104020014580857501de02ec05f907f086a15d40c2807b009203bc05d8005002e2c0401f857101e20ce41f185331c8103c61af80cb242502fe212816f02d602fc06584871c8214cc1b0822908ae1ca2077d1c3081d036617b82f90aae03c42ba8017180203b40dc80d901de0adc0e78fed02ce109426f41cf81b20ad415b8c0101da03bc17c82f7037200149898629002e15d407892870aae0d0c07e8097043a103422984510a7a03dc0e78ef303fa3dfa10ec0bb094e12f424441fd837a099c7d28d471c8a22720e7cf691f7206f477440d985f20bdc0dc800526263004076801701e24a1c1a1914d04ba42a42848ff12612065c2da84d5039e002406c85eb0d6e189c07e80f5012e087466181fd02ae22742578eeb1159025e58080971085036600b8185033a0364211918f272d06e60028017009206e40cb90a9098a074404c9265057a06743238453272d06e6024824b19f103c62ab834305ee0be40028575002e4c4c9948c01054a0e8c1d38bf901da0f141ee80cb08e61284854921317ae02ec07781b90016065c27f80f083730be42ab83a7094202ec1d183e101960f741e282a5000a074426284cd0a7203c607e80f5043e03c45fd81b8843f03f400282f7026a087410f856101ee14ac1c782318d6e018209ac15703ca330c45388ab16921102070c55701c204d2116cfed0d160252114c42308ae515a112c16f090a44e20fac123058e07d41e783d9158d07d655f83d1157906e66858cfb037a336a0bdc17b0372077c0ec81ed037a394a0dcc1c1037207d210fc1e51b1a35a46d28db51a72099c32a8163142d08766d98d8f037a35aa10dcc3f037a2fca0b2c42b084e0fb40b2420b809606cc105911f06b60212105c1bd038639842c78e62833f067c42e41879bba1c0c0f0820a8163056451480b10426061c0dd81db1cc1085e312821703b6078473742179e4a074c75842139992076c66a420b85aa37720fecfa50ab234320f9c50527ed075e7848f5d03b2074c6c693151d1506ce0d9865a836f1a4c0db81d903ad07b67348d7103be3c0a0f5cdb91f5a077c75d41e79d7a36ec0ef8fae83c731545c181df17a9075e0e98d5c839b15c42a5887b0a0215ba0e4c11b0f0906ce0d98d8f03be3a320e0cd7103a63552042c085145106de1058d7883430a3c40c400da02206540068810833f067c0ed81d31d49067e73681e11e390386135800b23b5021604280b101c100a64c18029159d067618f85aa83330b141194191865648d2032c18900c9062e374800e82fb0fb4351417588e242920b2c0630049057e35e8193248e0e8a0accab102b239a40f08f0a82b3074c0ed8e8c828b11fc23e8145079a313a0a8ccff02f6054405881bf038e39520a8c0b119fe332c0de8cc6829f30ac1108bb682932ca45958488828b32146418488828700e48fd40658a220192064c4470c2a185c3bd923680ef247c064807701850506106825882430aa40904137826e08e410f8c2e826f2f741118bc0825b31141168bc48193174483340ad9e123dfc0ee8d8c80fb01f416882c502be0014019898301921e5203ec2d1058a04b41e3814b05a60b940b68987015a02fc248897f00fa0ecc0af85770ac2064203ec12d078e0b44848814b05ca05b44b480bf12fe226c2249037060a0b4c4c38911083201f209ac6bd074d04ce1688253079104b61688127800a) (ReplayFast.packedGroup 6 0x6c10c90730946335c11382e5024d00ae00880210a9a15bc280928700660bec156825a804300ac01985710042004400b8072805715c400b803300ba012c59a85710042013c3bc802b00a201342cc81b717e200cc34e8b3526ba15c4002853720b202341ef802301e90146019805d005645d42ca8537036d013e01080330ae213e40db8b7d009b0084019805d0b2a3074015404b806603cc2b8402b866207640e98d60804715f432b87870a5d008606693150ae200843eb8021166a001481380c51a4a06bc949802a80434c7c0108b350ae200148138d25035e008ca3f802b81ee03f2011c0330022033c0019027166a06bc0e680211a4a03140028c1d077e008c5e68101008203da011c2fb06ee008c07e80d702160f1c1eb86571fb1008659a8571000a2f9c0198f0d204e1ae437a808d039a1de4193906f01c6033c06283bf035e00841bb925101f9008635c8003004200ac491865702763dec0dd8d22805701a40aa852f1c85008635c853308ae0d7c219862d21d239f40cc892100d22b1c1e58ac280334dfc5744015800a013c58389171455004e002814280231a7417c82f70056001403d80110c221ae40098015004221b40cf80cd019e03140c3816300321d2402580b08033291c4a588bf003203bc5d6404b86b24c3c0d892f50392530c025402180221ae42b89045036a0be417b802b00f618440098015000a0ae401080cd019e031405380a9073602fc2c4804d20b2418c6058549085a05f43c1404d824a0d84025c74910ea14b40648a9d1cfe0b349654021a08a1d2401081b701424ba40bd4021a08a15c482c90630c4e419ca2380d9029a53143d3401582c212d400a8571036a41141a08059015e0d541e38657014a488483f814b0ea252ec215950d01410056086886c8027004401582f705f2062400992090d1641fc116809b04d607448a29213084a10d426284cd019603140258067223e189c29c802104bd004e00886b9000a00ac17c80130ae209ac2a6856d227a1e6c932825f01b1004e00886b900f600ac17c8013000a1d2400a94451542034404240158e922d1400a809703c607ac028804d0dba0212028c557018e0344415804b0cae14bc0bc874c802b155c028801501a2020488f4051809a02141e18ced21120f84069401380221ae4002802b05ee0be4066808f2362131426684d5002614e4313805100e202a4365805e80e33fd402fc68904be1e52028c92701563fd41a34013800a03f40a88b530dbe06bc02f80b5208617cc06c401180f6001401582f705f24e5c00980cd019e031402881890aae190493591b1263e20ac90984c5099a13549b18071204e1294311801101fa11740a886df06b214bc0419263028217c2041c707080a406c0fa82631fa101c69b184cd035e020a028c013018a033417b82f900f60014015869d00e203c405c808900a22cd49979027035e03da028c07b0d3a01c417b82f9272e02e4044802b0026033406780c5018203c433182bf0572037c0c58005017e02742c4805101f2045c43a81d701d6063207bc0f719fd03e6009839b018a033417b82f900f603e49cb40b985ee0be403d93970056004c06680c500e203040788663057e11ec24082b901be19bc0c580050bca02e41cd809d0232333c07cc0f90a7a054c97c411980e203f205cd32f0172333c344825f119103c60028166818301c400980c5019a0bdc17c807b272e0014015866902cd01c617b82f900f603cc9cb401385ee0be403d9397000a00ac03880f30182004a01dc03b0a7d02860db88750142070c0e981ec814303c40ec80a1038e3282078c1ed038e3322064ccb5038a071c74381ef1b9103063348663022e06dc9b1853d19ba4cbc9f4831507c2032406c88f5097e498c08180c121cd03662c3879480e30bdc17c807b272e00ac00280130cd219bc331855704d601c400d8099019235ec91186291e01032693284bf0d121e52009c86d0026447c08b868b242606a4065808180ce012a009c86d0aae06cc2e493630a7a074466092e100261a2c0d08c930e9247ec042820b052600543a688a9117d01ee002802b05ee0be492986b701e2155c5ff808126c614f48d88cc120c64b8463a81a103661ca427d90c7012e01ec0f581e702c607e406c89f113e627b41e880c881032ffc929811901020334935931f05e21b7c041c15101f90206002911f04d615342b890450026020c2b68379035e138c28187490422083c67f81df02ae020475683370e7d04665ff811881e31adc17b9253000a00ac17c80f1019e032c4368571208a0f741f083551a4a06dc01d91350a7d00ee01d8177250a04f454240f18d6e0bdc929800500560be4078812b019a03140af8167208a0d546928117024b075c07e812519fe03ac0d78e711d6e3abc6e680511f6d059e0ac819f030e045c3a491fb02c607240588293261e0d6445f415f818a03340b6816f090e109421a84370d361ca41b281ff015e15c4299821682571adc17b802b05f22ffc4369253208a34940db8119800a045e07b874881e31adc17b925300560be4078886d0ae241141b683411a4a483c0db81af02f603f2078c2f7018a03c4112933881e30be417b802b0d6e033486b9253000a03c42b881b50152024a078c74901ee02c464981c881b3275c45c8293145502fe1b683bd27da146c10340a59e3e))) (q (q (ReplayFast.packedGroup 6 0x35640ee829a80e30f9c9f7406b80fa047c64b8be10546307a02cc0590b19019609b806480cf00140824065825a308a02fc84718e21c2a02dc0050f21016602c8d850442364202cc23b045e360201bc3450a1a00dc2984057853e0a8c090405399fa4c3412f4049842607840e98cf2807f3e240f28d92805f3ae473281bf19b1001e09f80ad0092001c04886e3005e35c40ed8d86805f07740f28f02800f012401f813f005a0d14003805703ba00bc0f28ec50e863c0c36d82d100fa21fc0ca8e1309861b046ec80530716039403540579aca35c40ed8d8705a206544c69010800f012401f802d05fa13940bf850d00aa1df402b94d900b235c40ed854303d2072c6c38d8900fa0a740038d8080b3012401f8055037e0d1401684eb005d00fe09f803f03ba079478380711e0500fe09f8d8b1ae201c40ed803e80af1c3439e8563285d012609f8f0b1b1e07647af86e3012201241298f86800f080c1028006809307647af80711ee601f416885bb10fe06548088e2b0536130c0048209001a1cec13086bf29b206bc7684037868a1dfc36c8592805300a47f386171fbd00a630c86151fb9009e00882fa804b0f9c05d8025004e0b449234027804a00a4994802680534c5401240278052009428283e7004e0d9c240847f07d610a420e8001058200dca12824d0be219a48418630806f00dc0ec8b7900b22d82014c025009225bc1f383ed020e040a012c3e707da0094014802507ce009c1b3805b00be093403d805b07ce009c1b3802500be093401b8057030a01140ed80010686023c0329309011501960478343008a06142628cc1019a059202fc05b00ae0f9c013836700be31ec8d38037098a076c8d8800080bf016c1f3802706ce495c03d405b80ae00941f3802706ce0b4436a82a3000207745bc8b6124ae01661f88b8a80af00941f3802706ce0fac02b84bd0a12509412685f104a611fc23686b90cf9015e1f383ed005301241258108804b00a461f8c2b004a01f40a782231f823242012c029185630fc1f3802706ce31cc23e846d004a0e9c214842b18aa0164000834304fa2fcc1328057010a4f244c5405786862fcc02d8c3f04ca060c1f3802706ce31cc17e8fc100be13cc2d792890e46171c38884ed00ae15046608ba080b70fac287850d191a320c27f806480af2fcc02b8027085210740d381a503ee086c64680870732320a02cc48108fe42da014c025090211fc014834300020b0403e887f04a60774033402987ce0fb4215841d01020124014805905a2016a02cc029010210a4215827d08fa11b41f3802706ce00941d3848108fe023404d80a11f82099433f805903ca312c62e8b430702088c56c8ae1156e0d1404b814480b30f9c013836716f2020c570830715b500a60408429085609f423e846d07ce009c1b38025074e11fc20e86e31f8219fc98680a1010e00a402f81e50caa0162040c02501461b8c0448080814711f423683e7004e0d9c01283a7264e10a4215827d07ce009c1b380a305a201f484180a5186e2dc459f8baf18760e041a280e9120d02960528283016a02ac5b740b5844209945d540ab87ce009c1b38c27167a30a41c08345120d02961f3802706ce029405580e9044223dc61340ab87ce009c1b38bb3176a2cb41c0834515b102961f3802706ce2de45b080e911ed028e9938429085609f4240847f08fa11b4046809b014209940518b5703ca2d84097814881470f9c0138367113a23e447b80a316f102865b881e51865026e61281e516dd02365f481e516d100960c2848108fe0114012809b0daa0b041a1808f011703140b24025808a0614240847f07da109c215808b058202341a1808f098a009498480c500c5026e14b825d25710236240847f23620b02040c3e7004e0d9c03d40278aea009a038c2d10d79017e5c581e5192101665c58b6f16fe2da4132861715d900a6214841d0c5e312c62e8c33189e2dcc5f483810c2e06f453b402780be009c1258257084e107404b836312de107402f802704ae092c04b84290c5e0b4402c802900e207940ee8c4b18ba30cc62780010702185c1a18a77037a2fa2038c05f004e095c125809701020b4462a8071011a0d0c000409789fe1b12038c05f004e30fc1258c2b17e60994214842b04fa095c20e862f07d2320c10d8a688053017c013825708fe11b4168867f0102092c02c842908562dcc5b78b7117060234000834304fa2da4132823c804f109c20e807106c62cdc20e842700e20d7c0148059002e009a046c1db03b22e0a013c3e7017600841e2842b1ffe120423a84270852107401383df02d2025c09a8b828053017c03882d100b200a4001407180e20226284930880e301c4040c427083a2cdc066836280e3020420e842701120d8c27f805f00b2026c038805900be1074213808906c613fc168808d006d026e16880371716023603d901703b20002044c96f00be0b4403d4085970631540ae8bb681072dcc32a8b8a80f7020401b84bd00f607945c5408187ce02ea03dc037097a0794038cb6107e22de2033cb61171608bc5b7405f884e107495c908306c501661f08427083a0d7c986835c80a301440ea81d91bf9014670a81df1bed013e5ef8be109110136002804b871e25c2010c0210ae100ae172868a804300842a6856f00660044015928723ce0bec28082e304d6) (ReplayFast.packedGroup 6 0x1c5c251802b019a41bc001802f0046055402f8e08805f004401580cd0006007438b902724a203f401885b91e7606ac352802f00ea4d8c8d84031803a004443184a324a2001407a80fd0e2e00ac83780cf01761e540c7803101fe03a41ac8e91112a20c4695889c80633824701859f1c0100ae00e801110c6128c05d848b013e16ec928800500f200ac48d86a51062043c2ed892101d20fd43aa872701fa03d40bb87d7051a271c3b289908057004403c801d00470194163801124a200143ca8f3b11850076008801d004601e4423806f009a010401f40238056155c00e801124d6033406780c5077e000c011803d00622a8a011c011019a000c06280cf0056155c93583bf011e00740028847164e193c028815502f2008c7fa88431c9100ae00e801100ea017402c803f14d603340898034803b00440028021208a06d4015805d00a201cc06680c5014e02a400e804d01fa0b243ca8113035a0dda028c3790072211c3278051078e0182015c02106f200442a6826b00560e1c009405186f200e4024c005108e2c9c32780b700c100fe07d8071108d00de01b805500ad00de000815b00aa014201ac0850106012498781c7023500ce0c9800c803f007c65891b503ca34ba018c2cd0cad0026006824d0012004404f9073094a0082013c03f010d006600182e5027209cc97b40098012012c172804c8013012c00680110012092c17382e5055a0064007802112de0de409c8142803301bc0c04009802240c4006824d0496083431590c509fe4c3408a8053000615d40cb800925fa006405d92fb104a09cc025804125760ab40dd803503b235b200cc00d04964c3410684ff032e002497e800314d62c9c05d884700d20b340738ae9050e0064705400d80224ae40018031002e00341ac8026806300c491a8c0100f900c600b80112572000c0138069248e004495c800321061af401b8031006500de0088847006e1c2a003c0070cb9021e003811080e7001c0394085800e0562041c00701610206003821680fb001c0ba407b800e047200fc007003d01e600381fa80ef001c0494075800e1472038c0070fc101be003878c8007001c001406d800e447a033c007277d016e003922080b3001c4364057800e3192028c00718c5013e00382be8087001c160403785ce5342013c043159e0b344c1400f800e00dc87b4001800e2df4007801100a2015c314804f0a3a00043208799029a009c1578259000a016202bc4a528010146008800f00a22a04003925305da001408b8f4d036d0146003801100e6003c2529401009f001c35280f30dee05cc00281a28097001c013400180ae0002007c007001e03cc093400f800e01440088073001e0b1c0668002801f001c252864100de00440288073071a013c1cb804b20e615a4007807109120534033805b07360e3480d8409024610849334067800e17c403385b328f9003e003805100de0044039839700960e6c1c684a520e6159c00780750bc6048c199926680a3001c5be806f001e1a743f086a510b2173c079806d000e1f8448d80bb00ee271c002810501fe25849e380510102063c2c4851b1a7a0db49334077800e1f840bb8005106101be3208007002242fa027c00708f62d04027405d800e017400180cd00e501aea32810280bf001c71d81e103be074c7268d4d263e386a02ac00700e609ac04c8557094a190402781df171e2e340ad403380520d0c019402d9a5e3f7c0df8ef8805300fc014817103ca017c697402980d601dc0f28d2f1f923f7c77c8029005a0d1402a92571f8201bc1268e4d0da203547a940779b5636f46db8cb11ada13bc1a2802d00aa51da035c06b03ca04c4658406b9a5e00a40978fc11c990196003805c80b31e4492d93b080af001c5ef81d318c5012e0038eb31f46074c793402f8fb607840174043858e0b244e2403d9d8207847f24037806200ce79781e51afd00c60ec81db1b79001e00394f1006600f4008807d05a200c48068036800f001c1698b230066004409940378daa094c43f800d00b100ce150803d05a600cc09f82f5000e004403e8005006e31c480691f90166293a01bc00700fa2c9c1468a6a80670b4c17a82a1000e0b440078011006e00cc00280af019a010c0258cc30d562c9ca6891fa80870bd4168800f006600140578561009500de17a8007007a0b440078043006e00cc00280cf020a50f441b82c3164611e405e808300ee197a01bc2d1000a1e4a014cd2f1f923f7c6de8ef9005200da00ec0952255001e16980330542001c168800f002201f402b82f5015e013400e80fc80af1b54003c005007a004416882a100f21af484182f50746001c43f825302660f840658057242600ea02fc1c71fbd015e008807d1fc608ec723403d854201f401e82a3010a0194115814705560b44019800500ae1284082403d85560a7c00882d105a600f459d86970bfe066c8a285ef0a0e232c019403d80660b4c01e82d118f60384a6a84a100161b3c0e8403d80660b4c154829f05a2003c008807b099a13549ac86cf0186001425a806b164e017c10a8173007901ee01982d3053e0a8c03e82d1198246c40e8921300f601342b08274810b0b446004083800a004403e82d10c5608ac08283090c02249c01940819c0a385c0e98e36803b158400e407b8036335c39a88ca806f13a401b405980b2)) (q (ReplayFast.packedGroup 4 0x40058009000a120c24287530085001602582e70002002c00b837900720b940088009001a0014282801b003a01ec4b781f300461b141398019078a0f7432b80130882181a011c0050002002c0048575265201f41d0401d80960b9c000801706f200e41728048800b012c17380010016005c1bc803905ca00142ba801b07460e9c1e283dd094202ec034865708821dda005c0012626002a00dc005025201849b6400b8002002c00d801d0046004459b80cd018a00cc59180ed06fa480402680fd0ac200b2011c01700010076008853b0001006e98a800080170b9c0008045030a01dc8138647009e120402d80db00220b9c66880dd04d10006008800105ce40c48fc864716fa4554668900d0d32019c2118437086618240058b3b019a033c062804f00c612140a6807f24ce0274023835506be14cc040400b80160164027805b0042151c1aa848507ba1bfa005c0050aae45145af900b06ea4b841ee853d004200ec03640018022001400e80230042159c00084a503a24c7c839800b003600dc0358065005e00ac352883121a6216419d89208057007401180210002129400890730ace074400d8005001601ac98f803700ca1904015402fa63e00bc0ad8b6303be2ea2017cb6103be2e9a015c157260605545b0831280470074008800510c6) (q (ReplayFast.packedGroup 2 0x544078563000e034477c801f037603f2001c0050002002c00b80210096004400c8025001e004c00686290562129c2ba834300120dec2f08003012e00a200cc04b05ca000400b82e70031003e002802100960b9417380110002002c00b800f0033211c037804c802700040058009090612142ab8042800b) (ReplayFast.packedGroup 0 0x800b002e012c00882e705ca0014010800f00320d0c2ba80270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32155 : (runProg 6 (evenMask 217) (s32155,get4 s32155 0) p32155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u96 := (R (R u88 (R (R (R Z1249 u84 84) u86 86) u87 87) 88) u120 120)
  have u72 := (R (R u88 (R (R (R Z1250 u84 84) u86 86) u87 87) 88) u120 120)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u8 := (R u72 Z353 72)
  have good : Claims4 f s32155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4180 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1254,Z5241,Z1254,Z1254⟩,⟨Z2199,Z6414,Z2199,Z2199⟩,⟨(R u107 Z3033 107),Z7196,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z191 u84 84),Z4688,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1415,(R (R Z5403 u84 84) u112 112),Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z6672,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3210,Z7442,Z3210,Z3210⟩⟩,⟨⟨(R Z506 u78 78),Z4999,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5810 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6844 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7586,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5121 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨Z2813,(R Z6982 u92 92),Z2813,Z2813⟩,⟨Z3800,(R Z7760 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1310,Z5282,Z1310,Z1310⟩,⟨(R u107 Z2228 107),(R Z6494 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3076,Z7244,Z3076,Z3076⟩⟩,⟨⟨(R u22 Z257 22),(R Z4913 u78 78),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u93 Z1495 93),(R (R Z5567 u87 87) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6716,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u56 Z3266 56),Z7460,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u107 Z556 107),Z5039,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1779,(R Z5866 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z6870,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3559,Z7611,Z3559,Z3559⟩⟩,⟨⟨Z958,(R Z5162 u78 78),Z958,Z958⟩,⟨Z1991,Z6154,Z1991,Z1991⟩,⟨(R u56 Z2857 56),Z7007,(R u56 Z2857 56),(R u56 Z2857 56)⟩,⟨Z3860,Z7784,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4376 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1326,Z5302,Z1326,Z1326⟩,⟨(R u43 Z2245 43),(R Z6556 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7279,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z352 u87 87),Z4934,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1517 93),Z5622,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2505 49),Z6758,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,Z7487,Z3322,Z3322⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5061 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1850,(R Z5992 u92 92),Z1850,Z1850⟩,⟨Z2681,Z6906,Z2681,Z2681⟩,⟨Z3637,Z7700,Z3637,Z3637⟩⟩,⟨⟨Z1003,(R Z5182 u78 78),Z1003,Z1003⟩,⟨Z2047,Z6308,Z2047,Z2047⟩,⟨Z2962,Z7036,Z2962,Z2962⟩,⟨Z3883,Z7816,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z5347 u84 84) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2300 45),Z6597,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3185,Z7407,Z3185,Z3185⟩⟩,⟨⟨Z455,(R Z4972 u87 87),Z455,Z455⟩,⟨Z1592,Z5685,Z1592,Z1592⟩,⟨(R u113 Z2521 113),Z6802,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R (R Z5083 u78 78) u84 84) u112 112),Z724,Z724⟩,⟨Z1886,Z6034,Z1886,Z1886⟩,⟨(R u56 (R u22 Z2749 22) 56),Z6943,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,⟨Z3719,(R Z7738 u92 92),Z3719,Z3719⟩⟩,⟨⟨(R u22 Z1113 22),(R Z5206 u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u72 Z2088 72),Z6348,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2988,(R Z7128 u92 92),Z2988,Z2988⟩,⟨Z4120,Z7847,Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4190 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1276 u29 29),Z5246,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2203,Z6422,Z2203,Z2203⟩,⟨(R u107 Z3042 107),Z7201,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4704 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1422,(R (R Z5411 u84 84) u112 112),Z1422,Z1422⟩,⟨(R u109 Z2328 109),Z6682,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3235,(R Z7447 u92 92),Z3235,Z3235⟩⟩,⟨⟨(R Z510 u78 78),Z5022,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1754,(R Z5830 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7592 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6993 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,⟨Z3827,(R Z7765 u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1314,(R Z5287 u112 112),Z1314,Z1314⟩,⟨(R u107 Z2233 107),Z6514,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3099,(R Z7249 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u72 Z286 72),(R Z4918 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1500 93),(R Z5575 u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6722,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u56 Z3272 56),Z7466,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z567,Z5044,Z567,Z567⟩,⟨Z1784,Z5954,Z1784,Z1784⟩,⟨(R u56 Z2645 56),Z6874,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3575,Z7623,Z3575,Z3575⟩⟩,⟨⟨Z982,(R Z5166 u78 78),Z982,Z982⟩,⟨Z1995,Z6176,Z1995,Z1995⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7013,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩,⟨Z3866,Z7789,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4420 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1340,Z5310,Z1340,Z1340⟩,⟨(R u43 Z2249 43),Z6572,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7287,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4939 u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u22 Z1537 22),(R Z5638 u112 112),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u113 Z2509 113),Z6780,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7496,Z3328,Z3328⟩⟩,⟨⟨(R u109 Z659 109),(R Z5067 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1858,Z6002,Z1858,Z1858⟩,⟨(R u113 Z2712 113),Z6914,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3671,Z7704,Z3671,Z3671⟩⟩,⟨⟨Z1042,(R Z5190 u78 78),Z1042,Z1042⟩,⟨Z2051,Z6316,Z2051,Z2051⟩,⟨Z2970,(R Z7072 u92 92),Z2970,Z2970⟩,⟨(R Z4052 u78 78),Z7829,(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4604 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1368,(R Z5360 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2312 45),Z6620,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,(R Z7413 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z475,(R Z4977 u87 87),Z475,Z475⟩,⟨(R u96 Z1604 96),(R Z5700 u112 112),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2525 49),Z6809,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,Z7542,Z3412,Z3412⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5102 u78 78) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1890,Z6046,Z1890,Z1890⟩,⟨Z2777,Z6954,Z2777,Z2777⟩,⟨Z3758,(R Z7744 u92 92),Z3758,Z3758⟩⟩,⟨⟨Z1159,(R Z5226 u87 87),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6366,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2992,Z7140,Z2992,Z2992⟩,⟨(R (R Z4128 u78 78) u84 84),Z7852,(R (R Z4128 u78 78) u84 84),(R (R Z4128 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4202,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),Z5252,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2211 43),Z6432,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3052,Z7216,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z227 65),Z4728,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1429,(R Z5514 u87 87),Z1429,Z1429⟩,⟨(R u45 Z2332 45),Z6694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3255,(R Z7451 u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u43 Z522 43),Z5029,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1769,(R Z5846 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2602 113),Z6855,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3503,Z7597,Z3503,Z3503⟩⟩,⟨⟨Z907,(R (R Z5133 u78 78) u112 112),Z907,Z907⟩,⟨Z1981,Z6112,Z1981,Z1981⟩,⟨(R u56 Z2842 56),(R Z6999 u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩,⟨Z3842,Z7772,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1318,Z5292,Z1318,Z1318⟩,⟨(R u107 Z2237 107),Z6532,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3103 u92 92),Z7257,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4923 u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1506 93),(R Z5584 u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6730,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u56 Z3281 56),Z7475,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u16 Z582 16),(R Z5049 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u107 Z1819 107),Z5970,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2652,Z6882,Z2652,Z2652⟩,⟨Z3586,Z7631,Z3586,Z3586⟩⟩,⟨⟨(R Z986 u84 84),(R Z5172 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2018,Z6198,Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z7026,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3875,Z7793,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R Z4452 u112 112),Z88,Z88⟩,⟨Z1350,(R (R Z5332 u84 84) u87 87),Z1350,Z1350⟩,⟨(R u107 Z2270 107),Z6584,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3171,Z7292,Z3171,Z3171⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4946 u84 84),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u96 (R u93 Z1546 93) 96),(R Z5646 u112 112),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨(R u113 Z2513 113),Z6787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R Z7527 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z673 16),(R Z5072 u78 78),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1873,Z6010,Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z6933,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3684,Z7728,Z3684,Z3684⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5195 u84 84),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u56 Z2057 56),Z6330,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2975,Z7081,Z2975,Z2975⟩,⟨Z4088,Z7834,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4632 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1385,(R (R Z5385 u84 84) u112 112),Z1385,Z1385⟩,⟨(R u109 Z2316 109),Z6634,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,Z7418,Z3201,Z3201⟩⟩,⟨⟨Z485,(R Z4986 u112 112),Z485,Z485⟩,⟨(R u93 Z1611 93),(R Z5791 u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2529 49),Z6813,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3439,Z7553,Z3439,Z3439⟩⟩,⟨⟨Z776,(R (R Z5109 u78 78) u87 87),Z776,Z776⟩,⟨(R u109 Z1925 109),(R Z6062 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z6961 u92 92),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,⟨Z3762,(R Z7749 u92 92),Z3762,Z3762⟩⟩,⟨⟨Z1163,(R (R Z5230 u87 87) u112 112),Z1163,Z1163⟩,⟨Z2175,Z6384,Z2175,Z2175⟩,⟨Z2996,Z7165,Z2996,Z2996⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4220,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1304,Z5257,Z1304,Z1304⟩,⟨(R u43 Z2222 43),Z6440,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3070,Z7225,Z3070,Z3070⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4907 u78 78) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1436 u32 32),(R Z5519 u87 87),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u45 Z2336 45),Z6708,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3262,Z7456,Z3262,Z3262⟩⟩,⟨⟨(R u107 Z547 107),Z5034,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1774,(R Z5856 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2612 113),Z6863,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3531,Z7602,Z3531,Z3531⟩⟩,⟨⟨(R Z933 u84 84),(R Z5157 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1986,Z6134,Z1986,Z1986⟩,⟨(R u56 Z2848 56),Z7003,(R u56 Z2848 56),(R u56 Z2848 56)⟩,⟨Z3848,Z7778,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4294 u84 84) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,Z5297,Z1322,Z1322⟩,⟨(R u107 Z2241 107),(R Z6546 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3113 45),Z7263,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u72 Z330 72),Z4929,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u93 Z1513 93),(R Z5593 u112 112),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u16 Z2455 16),Z6740,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u96 Z3303 96),Z7482,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5056,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1840,Z5978,Z1840,Z1840⟩,⟨(R (R Z2677 u84 84) u120 120),Z6896,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3620,(R Z7693 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z993,(R Z5177 u78 78),Z993,Z993⟩,⟨Z2038,Z6296,Z2038,Z2038⟩,⟨Z2942,Z7031,Z2942,Z2942⟩,⟨Z3879,Z7808,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4484,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1354 u92 92),(R (R Z5338 u84 84) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2277 107),Z6590,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3180,Z7403,Z3180,Z3180⟩⟩,⟨⟨(R u65 Z437 65),(R Z4951 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1572,Z5672,Z1572,Z1572⟩,⟨(R u113 Z2517 113),Z6792,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z5079 u78 78) u84 84),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1879,Z6018,Z1879,Z1879⟩,⟨Z2731,Z6938,Z2731,Z2731⟩,⟨Z3710,(R Z7734 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u22 Z1103 22),(R Z5201 u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u56 Z2066 56),Z6340,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2984,(R Z7097 u92 92),Z2984,Z2984⟩,⟨Z4100,Z7841,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z176,(R Z4656 u112 112),Z176,Z176⟩,⟨(R Z1408 u92 92),(R Z5395 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2320 109),Z6654,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z7434 u92 92),Z3206,Z3206⟩⟩,⟨⟨Z499,Z4994,Z499,Z499⟩,⟨(R u96 (R u88 Z1666 88) 96),(R Z5802 u112 112),(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,Z7563,Z3462,Z3462⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z5114 u78 78) u87 87),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1943,Z6074,Z1943,Z1943⟩,⟨(R u56 Z2795 56),Z6966,(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3773,(R Z7755 u92 92),Z3773,Z3773⟩⟩,⟨⟨Z1168,Z5235,Z1168,Z1168⟩,⟨Z2180,Z6400,Z2180,Z2180⟩,⟨(R u43 Z3009 43),Z7191,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4166 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4182 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1257,(R Z5242 u112 112),Z1257,Z1257⟩,⟨Z2200,Z6416,Z2200,Z2200⟩,⟨(R u107 Z3035 107),Z7198,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z194,(R Z4698 u112 112),Z194,Z194⟩,⟨Z1416,(R Z5405 u84 84),Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z6674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7443,Z3211,Z3211⟩⟩,⟨⟨(R Z507 u78 78),Z5000,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5818 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6846 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7588 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5122 u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨(R Z2834 u120 120),Z6983,(R Z2834 u120 120),(R Z2834 u120 120)⟩,⟨Z3818,(R Z7761 u92 92),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4236 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1311,Z5283,Z1311,Z1311⟩,⟨(R u107 Z2229 107),(R Z6496 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3077,Z7246,Z3077,Z3077⟩⟩,⟨⟨(R u22 Z267 22),(R Z4914 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u93 Z1497 93),(R Z5570 u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z6717,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3267,Z7463,Z3267,Z3267⟩⟩,⟨⟨(R u107 Z557 107),Z5040,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1780,(R Z5867 u112 112),Z1780,Z1780⟩,⟨Z2626,Z6871,Z2626,Z2626⟩,⟨Z3561,Z7617,Z3561,Z3561⟩⟩,⟨⟨Z959,(R Z5163 u78 78),Z959,Z959⟩,⟨Z1992,Z6160,Z1992,Z1992⟩,⟨(R u56 Z2861 56),Z7008,(R u56 Z2861 56),(R u56 Z2861 56)⟩,⟨Z3861,Z7786,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4392 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1327,(R Z5304 u112 112),Z1327,Z1327⟩,⟨(R u43 Z2246 43),(R Z6562 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),Z7280,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u72 Z380 72),Z4935,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1518 93),(R Z5627 u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2506 113),Z6760,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3324,Z7488,Z3324,Z3324⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5064 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1851,Z5994,Z1851,Z1851⟩,⟨(R u49 Z2688 49),(R Z6907 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3641,Z7701,Z3641,Z3641⟩⟩,⟨⟨Z1004,(R (R Z5184 u78 78) u112 112),Z1004,Z1004⟩,⟨Z2048,(R Z6310 u92 92),Z2048,Z2048⟩,⟨Z2963,Z7051,Z2963,Z2963⟩,⟨Z3884,Z7817,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z139,Z4596,Z139,Z139⟩,⟨Z1361,(R Z5349 u84 84),Z1361,Z1361⟩,⟨(R u45 Z2301 45),Z6598,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3186,Z7408,Z3186,Z3186⟩⟩,⟨⟨Z459,(R Z4973 u87 87),Z459,Z459⟩,⟨(R u96 (R u93 Z1599 93) 96),Z5686,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨Z2522,Z6803,Z2522,Z2522⟩,⟨Z3382,Z7537,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z5085 u78 78) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1887,Z6036,Z1887,Z1887⟩,⟨(R u56 (R u22 Z2750 22) 56),Z6945,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,⟨Z3722,(R Z7739 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u22 Z1114 22),(R Z5207 u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6350,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2989,(R Z7132 u92 92),Z2989,Z2989⟩,⟨(R Z4122 u78 78),Z7848,(R Z4122 u78 78),(R Z4122 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4192 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1278,Z5249,Z1278,Z1278⟩,⟨Z2204,Z6426,Z2204,Z2204⟩,⟨(R u107 Z3044 107),(R Z7205 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4706 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1423,(R Z5415 u84 84),Z1423,Z1423⟩,⟨Z2329,Z6688,Z2329,Z2329⟩,⟨Z3236,(R Z7448 u92 92),Z3236,Z3236⟩⟩,⟨⟨(R Z511 u78 78),(R Z5024 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1755,(R Z5831 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7593 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5129 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1976,Z6094,Z1976,Z1976⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6994 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,⟨Z3829,(R Z7767 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1315,Z5289,Z1315,Z1315⟩,⟨(R u107 Z2234 107),Z6518,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3100 u92 92),(R Z7253 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4919 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u93 Z1501 93),(R (R Z5578 u87 87) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6725,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u56 Z3275 56),Z7467,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z576 16),Z5045,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u43 Z1789 43),Z5956,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2646 56),Z6875,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3579,Z7626,Z3579,Z3579⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5167 u78 78) u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1996,Z6178,Z1996,Z1996⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7021,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩,⟨Z3868,Z7790,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨(R u43 Z2250 43),Z6574,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7288,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4943 u84 84),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1538,Z5642,Z1538,Z1538⟩,⟨(R u113 Z2510 113),(R Z6783 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R Z7522 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5068 u78 78) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1862,Z6005,Z1862,Z1862⟩,⟨(R u113 Z2713 113),Z6915,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3672,Z7711,Z3672,Z3672⟩⟩,⟨⟨(R u22 Z1045 22),(R Z5191 u78 78),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨(R u56 Z2052 56),Z6320,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2971,Z7073,Z2971,Z2971⟩,⟨Z4056,Z7831,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4616,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1369,(R Z5362 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2313 109),Z6626,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3196,Z7414,Z3196,Z3196⟩⟩,⟨⟨Z478,(R Z4978 u87 87),Z478,Z478⟩,⟨(R u96 Z1605 96),(R Z5701 u112 112),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2526 49),Z6810,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5103 u78 78) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u45 Z1892 45),Z6050,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2781 u120 120),Z6955,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3759,(R Z7745 u92 92),Z3759,Z3759⟩⟩,⟨⟨Z1160,(R Z5227 u87 87),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6368,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2993,Z7141,Z2993,Z2993⟩,(R (R Z4136 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4204,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),(R Z5253 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2212 43),Z6434,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3063,(R Z7217 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u65 Z231 65),Z4732,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1433,(R Z5515 u87 87),Z1433,Z1433⟩,⟨(R u45 Z2333 45),Z6696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3258,(R Z7452 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u43 Z531 43),Z5030,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1770,Z5852,Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z6857,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3505,Z7599,Z3505,Z3505⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5135 u78 78),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1982,Z6116,Z1982,Z1982⟩,⟨(R u56 Z2843 56),(R Z7000 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3843,Z7773,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4252,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1319,(R Z5293 u112 112),Z1319,Z1319⟩,⟨(R u107 Z2238 107),(R Z6534 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3104 u92 92),Z7260,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z322 u8 8),Z4924,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1507 93),(R Z5585 u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6733,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3291,Z7478,Z3291,Z3291⟩⟩,⟨⟨Z589,(R Z5050 u112 112),Z589,Z589⟩,⟨(R u107 Z1827 107),Z5972,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2662,Z6883,Z2662,Z2662⟩,⟨Z3599,Z7632,Z3599,Z3599⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5173 u78 78) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2020,Z6206,Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7027,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3876,Z7795,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1351,(R (R Z5333 u84 84) u87 87),Z1351,Z1351⟩,⟨(R u107 Z2271 107),Z6585,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3173,Z7398,Z3173,Z3173⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4947 u84 84) u112 112),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z5650,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u113 Z2514 113),Z6788,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R Z7528 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1875,Z6012,Z1875,Z1875⟩,⟨(R u113 Z2720 113),Z6935,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3686,Z7729,Z3686,Z3686⟩⟩,⟨⟨(R u22 Z1100 22),(R Z5196 u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2060,Z6332,Z2060,Z2060⟩,⟨Z2976,Z7086,Z2976,Z2976⟩,⟨Z4092,Z7835,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4644,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1397,(R Z5387 u84 84),Z1397,Z1397⟩,⟨(R u109 Z2317 109),Z6638,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,Z7419,Z3202,Z3202⟩⟩,⟨⟨Z488,Z4988,Z488,Z488⟩,⟨(R u93 Z1614 93),Z5793,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2530 49),Z6814,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,Z7557,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u109 Z1930 109),Z6066,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2785 u86 86),Z6962,(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3763,(R Z7750 u92 92),Z3763,Z3763⟩⟩,⟨⟨Z1164,(R Z5232 u87 87),Z1164,Z1164⟩,⟨Z2177,Z6386,Z2177,Z2177⟩,⟨Z2997,Z7169,Z2997,Z2997⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4224,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z5277,Z1307,Z1307⟩,⟨(R u43 Z2225 43),Z6442,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3073,Z7226,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z239 65),(R Z4908 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1439 u32 32),(R (R Z5527 u87 87) u112 112),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u45 Z2337 45),Z6710,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,Z7457,Z3263,Z3263⟩⟩,⟨⟨(R u107 Z548 107),Z5035,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1775,Z5860,Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z6866,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3536,Z7604,Z3536,Z3536⟩⟩,⟨⟨(R Z934 u86 86),(R Z5158 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1988,Z6136,Z1988,Z1988⟩,⟨(R u56 Z2851 56),Z7004,(R u56 Z2851 56),(R u56 Z2851 56)⟩,⟨Z3854,Z7781,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4296 u84 84) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,(R Z5298 u112 112),Z1323,Z1323⟩,⟨Z2242,(R Z6550 u92 92),Z2242,Z2242⟩,⟨(R u109 Z3134 109),Z7264,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u72 Z331 72),Z4930,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1514 93),Z5595,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2456,Z6745,Z2456,Z2456⟩,⟨(R (R Z3311 u112 112) u120 120),Z7483,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5057 u78 78) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1841,Z5980,Z1841,Z1841⟩,⟨(R Z2678 u84 84),Z6897,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3632,(R Z7694 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z997,(R (R Z5178 u78 78) u112 112),Z997,Z997⟩,⟨Z2043,Z6298,Z2043,Z2043⟩,⟨Z2946,Z7032,Z2946,Z2946⟩,⟨Z3880,Z7811,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4494 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1355 u92 92),(R (R Z5339 u84 84) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2278 107),Z6592,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3181,Z7404,Z3181,Z3181⟩⟩,⟨⟨(R u65 Z440 65),(R Z4966 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1589,Z5678,Z1589,Z1589⟩,⟨(R u113 Z2518 113),Z6797,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z687 16),(R (R Z5080 u78 78) u84 84),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1882,Z6026,Z1882,Z1882⟩,⟨Z2734,Z6940,Z2734,Z2734⟩,⟨Z3713,(R Z7735 u92 92),Z3713,Z3713⟩⟩,⟨⟨(R u22 Z1104 22),(R Z5202 u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2076,Z6342,Z2076,Z2076⟩,⟨Z2985,Z7098,Z2985,Z2985⟩,⟨(R Z4104 u112 112),Z7842,(R Z4104 u112 112),(R Z4104 u112 112)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4674 u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1409 u92 92),(R (R Z5398 u84 84) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z7435,Z3207,Z3207⟩⟩,⟨⟨Z500,Z4995,Z500,Z500⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z5805,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u113 Z2550 113),(R Z6839 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z7565,Z3464,Z3464⟩⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),(R Z5115 u78 78),(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1955,Z6078,Z1955,Z1955⟩,⟨(R u56 Z2796 56),Z6967,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3774,(R Z7756 u92 92),Z3774,Z3774⟩⟩,⟨⟨(R Z1170 u24 24),Z5238,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2195,Z6406,Z2195,Z2195⟩,⟨(R u43 Z3018 43),(R Z7192 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4184 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1258,Z5244,Z1258,Z1258⟩,⟨Z2201,Z6418,Z2201,Z2201⟩,⟨(R u107 Z3037 107),Z7199,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4700 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1417,(R (R Z5409 u84 84) u112 112),Z1417,Z1417⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3232,(R Z7444 u92 92),Z3232,Z3232⟩⟩,⟨⟨(R Z508 u78 78),Z5001,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1731,(R Z5823 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z6847 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7589 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1970,Z6088,Z1970,Z1970⟩,⟨(R (R Z2835 u87 87) u120 120),Z6990,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,⟨Z3823,(R Z7762 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4242,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1312,Z5284,Z1312,Z1312⟩,⟨(R u107 Z2230 107),Z6498,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3078,Z7247,Z3078,Z3078⟩⟩,⟨⟨(R Z269 u8 8),(R Z4915 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1498 93),(R (R Z5572 u87 87) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6718,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u56 Z3269 56),Z7464,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u107 Z558 107),Z5041,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1781,(R Z5868 u112 112),Z1781,Z1781⟩,⟨Z2628,Z6872,Z2628,Z2628⟩,⟨Z3566,Z7619,Z3566,Z3566⟩⟩,⟨⟨Z960,(R Z5164 u78 78),Z960,Z960⟩,⟨Z1993,Z6168,Z1993,Z1993⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7011,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩,⟨Z3863,Z7787,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4402 u87 87) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1332,(R Z5305 u112 112),Z1332,Z1332⟩,⟨(R u43 Z2247 43),(R Z6564 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),Z7283,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4936,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1519,Z5630,Z1519,Z1519⟩,⟨(R u113 Z2507 113),Z6763,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z7491 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u45 Z622 45),(R Z5065 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z6908,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3653,Z7702,Z3653,Z3653⟩⟩,⟨⟨Z1005,(R (R Z5185 u78 78) u112 112),Z1005,Z1005⟩,⟨Z2049,(R Z6312 u92 92),Z2049,Z2049⟩,⟨Z2965,Z7068,Z2965,Z2965⟩,⟨Z3885,Z7819,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,⟨Z1362,(R Z5355 u84 84),Z1362,Z1362⟩,⟨(R u45 Z2309 45),Z6600,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3189,Z7410,Z3189,Z3189⟩⟩,⟨⟨Z471,(R (R Z4974 u87 87) u112 112),Z471,Z471⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z5693 u112 112),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u49 Z2523 49),Z6805,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3386,Z7538,Z3386,Z3386⟩⟩,⟨⟨Z750,(R (R Z5086 u78 78) u84 84),Z750,Z750⟩,⟨Z1888,Z6042,Z1888,Z1888⟩,⟨(R u22 Z2754 22),(R Z6949 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3733,(R Z7740 u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u22 Z1115 22),(R Z5222 u87 87),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6352,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2990,(R Z7134 u92 92),Z2990,Z2990⟩,⟨(R Z4124 u78 78),Z7850,(R Z4124 u78 78),(R Z4124 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4198 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1281 93),Z5250,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,Z6428,Z2205,Z2205⟩,⟨(R u107 Z3045 107),Z7206,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4708 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1427,(R Z5416 u84 84),Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z6690,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3239,(R Z7449 u92 92),Z3239,Z3239⟩⟩,⟨⟨Z512,Z5026,Z512,Z512⟩,⟨Z1756,Z5837,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6852,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,(R Z7595 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z883,(R Z5130 u78 78),Z883,Z883⟩,⟨Z1979,Z6098,Z1979,Z1979⟩,⟨(R Z2839 u87 87),(R Z6996 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3830,(R Z7768 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4249,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1316,Z5290,Z1316,Z1316⟩,⟨(R u107 Z2235 107),Z6526,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3101 u92 92),(R Z7255 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z300,(R Z4920 u78 78),Z300,Z300⟩,⟨(R u93 Z1503 93),(R (R Z5579 u87 87) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6726,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3276,Z7469,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z577 16),Z5046,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u107 Z1815 107),Z5962,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2647 56),Z6877,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3582,Z7627,Z3582,Z3582⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5170 u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2006,Z6182,Z2006,Z2006⟩,⟨(R u49 Z2898 49),Z7022,(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3873,Z7791,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4448,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1342,Z5312,Z1342,Z1342⟩,⟨(R u43 Z2251 43),Z6580,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3158,Z7289,Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4944 u84 84),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u22 Z1539 22),(R Z5644 u112 112),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u113 Z2511 113),Z6784,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R Z7523 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5070 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1863,Z6006,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6916,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,Z7725,Z3680,Z3680⟩⟩,⟨⟨(R Z1068 u29 29),(R Z5192 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2054,Z6322,Z2054,Z2054⟩,⟨Z2972,Z7077,Z2972,Z2972⟩,⟨(R Z4068 u87 87),Z7832,(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4624,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1371,(R Z5382 u84 84),Z1371,Z1371⟩,⟨(R u109 Z2314 109),Z6628,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3197,Z7415,Z3197,Z3197⟩⟩,⟨⟨Z480,Z4984,Z480,Z480⟩,⟨(R u96 Z1608 96),Z5705,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2527 49),Z6811,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3418,Z7545,Z3418,Z3418⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5106 u78 78) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 Z1918 109),Z6052,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2782 u86 86) u120 120),Z6958,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,⟨Z3760,(R Z7746 u92 92),Z3760,Z3760⟩⟩,⟨⟨Z1161,(R Z5228 u87 87),Z1161,Z1161⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6378,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2994,Z7142,Z2994,Z2994⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),Z5255,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2213 43),Z6436,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3065,Z7218,Z3065,Z3065⟩⟩,⟨⟨(R u65 Z232 65),(R Z4904 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1434 u32 32),(R (R Z5516 u87 87) u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2334 45),Z6698,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3260,Z7453,Z3260,Z3260⟩⟩,⟨⟨(R u107 Z542 107),(R Z5031 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1771,(R Z5854 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z6858,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,Z7600,Z3519,Z3519⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5136 u78 78),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1983,Z6118,Z1983,Z1983⟩,⟨(R u56 Z2845 56),Z7001,(R u56 Z2845 56),(R u56 Z2845 56)⟩,⟨Z3845,Z7775,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4262 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1320,Z5295,Z1320,Z1320⟩,⟨(R u107 Z2239 107),(R Z6536 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),Z7261,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z323 u8 8),Z4925,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1509 93),(R Z5586 u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6735,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u96 Z3294 96),Z7479,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z593,Z5054,Z593,Z593⟩,⟨(R u107 Z1828 107),Z5974,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2675 u120 120),Z6886,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3601,(R Z7688 u92 92),Z3601,Z3601⟩⟩,⟨⟨Z991,(R Z5175 u78 78),Z991,Z991⟩,⟨Z2021,Z6214,Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z7029,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3877,Z7796,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4464,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1352,(R (R (R Z5335 u84 84) u87 87) u112 112),Z1352,Z1352⟩,⟨(R u107 Z2272 107),Z6586,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3176,(R Z7401 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u1 Z414 1),(R Z4949 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1552 93),Z5651,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2515 113),Z6789,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,(R Z7529 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z5075 u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1876,Z6014,Z1876,Z1876⟩,⟨(R u113 Z2725 113),(R Z6936 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3707,Z7732,Z3707,Z3707⟩⟩,⟨⟨(R u22 Z1101 22),(R Z5199 u84 84),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u56 Z2061 56),Z6334,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2978,Z7092,Z2978,Z2978⟩,⟨Z4096,Z7838,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4648,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1398,(R (R Z5392 u84 84) u112 112),Z1398,Z1398⟩,⟨(R u109 Z2318 109),Z6642,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3204,Z7420,Z3204,Z3204⟩⟩,⟨⟨Z489,Z4989,Z489,Z489⟩,⟨(R u96 (R u88 Z1653 88) 96),Z5794,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u49 Z2531 49),Z6815,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,Z7558,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5112 u78 78) u87 87),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u109 Z1931 109),Z6068,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2786 u86 86) u120 120),Z6963,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,⟨Z3765,(R Z7752 u92 92),Z3765,Z3765⟩⟩,⟨⟨Z1165,(R Z5233 u87 87),Z1165,Z1165⟩,⟨Z2178,Z6388,Z2178,Z2178⟩,⟨Z2998,Z7172,Z2998,Z2998⟩,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4228,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1308,Z5279,Z1308,Z1308⟩,⟨(R u107 Z2226 107),Z6446,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3074,(R Z7238 u92 92),Z3074,Z3074⟩⟩,⟨⟨Z244,(R Z4909 u78 78),Z244,Z244⟩,⟨(R u93 Z1493 93),(R Z5557 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6712,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨(R u107 Z551 107),Z5036,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1777,Z5861,Z1777,Z1777⟩,⟨(R u113 Z2614 113),Z6868,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3540,Z7608,Z3540,Z3540⟩⟩,⟨⟨Z936,(R Z5159 u78 78),Z936,Z936⟩,⟨Z1989,Z6140,Z1989,Z1989⟩,⟨(R u56 Z2852 56),Z7005,(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3858,Z7782,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1324,Z5300,Z1324,Z1324⟩,⟨(R u43 Z2243 43),(R Z6552 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3137 109),Z7269,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u72 Z333 72),Z4931,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u93 Z1515 93),Z5618,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2490 49),Z6751,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,Z7484,Z3318,Z3318⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5059 u78 78) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1847,Z5986,Z1847,Z1847⟩,⟨(R (R Z2679 u84 84) u120 120),Z6902,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3633,(R Z7695 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z998,(R Z5180 u78 78),Z998,Z998⟩,⟨Z2044,Z6300,Z2044,Z2044⟩,⟨Z2958,Z7033,Z2958,Z2958⟩,⟨Z3881,Z7812,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4496 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1356 u92 92),(R Z5340 u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2297 45),Z6594,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3182,Z7405,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4967 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1590,Z5680,Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z6800,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3372,Z7534,Z3372,Z3372⟩⟩,⟨⟨Z688,(R (R Z5081 u78 78) u84 84),Z688,Z688⟩,⟨Z1884,Z6028,Z1884,Z1884⟩,⟨(R u56 (R u22 Z2738 22) 56),Z6941,(R u56 (R u22 Z2738 22) 56),(R u56 (R u22 Z2738 22) 56)⟩,⟨Z3715,(R Z7736 u92 92),Z3715,Z3715⟩⟩,⟨⟨(R u22 Z1105 22),(R (R Z5203 u84 84) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u72 Z2079 72),Z6344,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2986,Z7103,Z2986,Z2986⟩,⟨Z4112,Z7844,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4676 u112 112),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1410 u92 92),(R Z5401 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2322 109),Z6662,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z7440,Z3208,Z3208⟩⟩,⟨⟨Z501,Z4996,Z501,Z501⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5808 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6842 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R Z7578 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨(R u56 Z2797 56),Z6968,(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3794,(R Z7758 u92 92),Z3794,Z3794⟩⟩,⟨⟨(R Z1171 u24 24),Z5239,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2196,(R Z6410 u92 92),Z2196,Z2196⟩,⟨(R u107 Z3028 107),Z7193,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R (R Z4170 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4188 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1275 u29 29),Z5245,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2202,Z6420,Z2202,Z2202⟩,⟨(R u107 Z3041 107),Z7200,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4702 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1421,(R (R Z5410 u84 84) u112 112),Z1421,Z1421⟩,⟨(R u109 Z2327 109),Z6680,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3234,(R Z7445 u92 92),Z3234,Z3234⟩⟩,⟨⟨Z509,Z5021,Z509,Z509⟩,⟨Z1742,(R Z5829 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z6848,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7590 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5125 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1972,Z6090,Z1972,Z1972⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6992 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,⟨Z3826,(R Z7764 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,Z4244,Z35,Z35⟩,⟨Z1313,Z5286,Z1313,Z1313⟩,⟨(R u107 Z2232 107),Z6506,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3089,(R Z7248 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4916 u78 78) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1499 93),(R Z5574 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6721 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3270,Z7465,Z3270,Z3270⟩⟩,⟨⟨Z565,(R Z5042 u112 112),Z565,Z565⟩,⟨Z1782,Z5872,Z1782,Z1782⟩,⟨(R u56 Z2634 56),Z6873,(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3572,Z7622,Z3572,Z3572⟩⟩,⟨⟨Z962,(R Z5165 u78 78),Z962,Z962⟩,⟨Z1994,Z6174,Z1994,Z1994⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7012,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩,⟨Z3864,Z7788,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4404 u87 87) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1338,(R Z5306 u112 112),Z1338,Z1338⟩,⟨(R u43 Z2248 43),(R Z6568 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7286,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4938 u84 84) u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u22 Z1536 22),(R Z5633 u112 112),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u113 Z2508 113),Z6779,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,Z7492,Z3326,Z3326⟩⟩,⟨⟨(R u109 Z657 109),(R Z5066 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1856,Z5998,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6912,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3654,Z7703,Z3654,Z3654⟩⟩,⟨⟨Z1009,(R (R Z5186 u78 78) u112 112),Z1009,Z1009⟩,⟨Z2050,Z6314,Z2050,Z2050⟩,⟨Z2968,Z7069,Z2968,Z2968⟩,⟨Z3886,Z7822,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z161,(R Z4602 u112 112),Z161,Z161⟩,⟨Z1365,(R (R Z5358 u84 84) u112 112),Z1365,Z1365⟩,⟨(R u45 Z2311 45),Z6616,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3193,Z7412,Z3193,Z3193⟩⟩,⟨⟨Z472,(R Z4976 u87 87),Z472,Z472⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z5699 u112 112),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u49 Z2524 49),(R Z6808 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3388,Z7541,Z3388,Z3388⟩⟩,⟨⟨Z761,(R (R Z5087 u78 78) u84 84),Z761,Z761⟩,⟨Z1889,Z6044,Z1889,Z1889⟩,⟨Z2768,Z6950,Z2768,Z2768⟩,⟨Z3756,(R Z7743 u92 92),Z3756,Z3756⟩⟩,⟨⟨(R (R u22 Z1117 22) u24 24),(R Z5223 u87 87),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2991,(R Z7136 u92 92),Z2991,Z2991⟩,⟨(R (R Z4126 u78 78) u84 84),Z7851,(R (R Z4126 u78 78) u84 84),(R (R Z4126 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4200 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1283,Z5251,Z1283,Z1283⟩,⟨Z2206,Z6430,Z2206,Z2206⟩,⟨Z3047,Z7213,Z3047,Z3047⟩⟩,⟨⟨(R u65 Z226 65),Z4724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1428,(R Z5417 u84 84),Z1428,Z1428⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3246,(R Z7450 u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u43 Z519 43),Z5027,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1768,(R Z5838 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z6853,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,(R Z7596 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u22 Z894 22),(R Z5132 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1980,Z6100,Z1980,Z1980⟩,⟨(R u56 Z2841 56),(R Z6997 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3831,Z7771,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4250,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1317,Z5291,Z1317,Z1317⟩,⟨(R u107 Z2236 107),Z6528,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3102 u92 92),(R Z7256 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z320,(R Z4921 u84 84),Z320,Z320⟩,⟨(R u93 Z1504 93),(R (R Z5580 u87 87) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6727,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u56 Z3278 56),Z7474,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z579,(R Z5048 u112 112),Z579,Z579⟩,⟨(R u107 Z1818 107),Z5964,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6880,Z2648,Z2648⟩,⟨Z3585,Z7629,Z3585,Z3585⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5171 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2017,(R Z6194 u92 92),Z2017,Z2017⟩,⟨(R u49 Z2902 49),Z7023,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3874,Z7792,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z87,(R Z4450 u112 112),Z87,Z87⟩,⟨Z1343,(R (R Z5328 u84 84) u87 87),Z1343,Z1343⟩,⟨(R u43 Z2252 43),Z6582,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3169,Z7291,Z3169,Z3169⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4945 u84 84),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R (R Z1542 u29 29) u32 32),(R Z5645 u112 112),(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,⟨(R u113 Z2512 113),Z6785,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R Z7526 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5071 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1866,Z6007,Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z6932,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3683,Z7726,Z3683,Z3683⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5194 u84 84) u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u56 Z2055 56),Z6326,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2973,Z7078,Z2973,Z2973⟩,⟨Z4076,Z7833,Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z165,(R Z4630 u112 112),Z165,Z165⟩,⟨Z1383,(R Z5384 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6630,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3198,Z7417,Z3198,Z3198⟩⟩,⟨⟨Z483,Z4985,Z483,Z483⟩,⟨(R u93 Z1610 93),Z5789,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,Z7552,Z3432,Z3432⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z5108 u78 78) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u109 Z1924 109),Z6058,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2783 u86 86) u120 120),Z6960,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,⟨Z3761,(R Z7747 u92 92),Z3761,Z3761⟩⟩,⟨⟨Z1162,(R Z5229 u87 87),Z1162,Z1162⟩,⟨Z2155,Z6382,Z2155,Z2155⟩,⟨Z2995,Z7144,Z2995,Z2995⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4208,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),Z5256,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2214 43),Z6438,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,Z7224,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4905 u78 78) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1435 u32 32),(R Z5518 u87 87),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2335 45),Z6700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3261,Z7455,Z3261,Z3261⟩⟩,⟨⟨(R u107 Z545 107),Z5033,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1772,(R Z5855 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z6860,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3524,Z7601,Z3524,Z3524⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5137 u78 78),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1985,Z6120,Z1985,Z1985⟩,⟨(R u56 Z2846 56),Z7002,(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3847,Z7776,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4280 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,Z5296,Z1321,Z1321⟩,⟨(R u107 Z2240 107),(R Z6542 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3111 45),Z7262,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u72 Z328 72),Z4928,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1510 93),Z5590,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u16 Z2450 16),Z6739,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u96 Z3297 96),Z7480,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z606,Z5055,Z606,Z606⟩,⟨Z1837,Z5976,Z1837,Z1837⟩,⟨(R (R Z2676 u84 84) u120 120),Z6892,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3613,(R Z7692 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z992,(R Z5176 u78 78),Z992,Z992⟩,⟨Z2032,Z6218,Z2032,Z2032⟩,⟨(R u113 Z2937 113),Z7030,(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3878,Z7805,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4466,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1353,(R (R Z5337 u84 84) u87 87),Z1353,Z1353⟩,⟨(R u107 Z2276 107),Z6588,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3179,Z7402,Z3179,Z3179⟩⟩,⟨⟨(R u65 Z434 65),(R Z4950 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1558 96),Z5652,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2516 113),Z6790,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3355,(R Z7530 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z5076 u78 78) u84 84),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1877,Z6016,Z1877,Z1877⟩,⟨(R u113 Z2726 113),Z6937,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3708,(R Z7733 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u22 Z1102 22),(R Z5200 u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u56 Z2063 56),Z6336,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2983,Z7094,Z2983,Z2983⟩,⟨Z4098,Z7839,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4654 u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1407 u92 92),(R Z5394 u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2319 109),Z6650,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,Z7422,Z3205,Z3205⟩⟩,⟨⟨Z495,Z4993,Z495,Z495⟩,⟨(R u96 (R u88 Z1660 88) 96),(R Z5797 u112 112),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨(R u49 Z2532 49),Z6817,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,Z7560,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5113 u78 78) u87 87),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1939,Z6072,Z1939,Z1939⟩,⟨Z2787,Z6965,Z2787,Z2787⟩,⟨Z3771,(R Z7753 u92 92),Z3771,Z3771⟩⟩,⟨⟨Z1167,(R Z5234 u87 87),Z1167,Z1167⟩,⟨Z2179,Z6396,Z2179,Z2179⟩,⟨(R u43 Z3005 43),Z7189,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4230,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1309,(R Z5280 u112 112),Z1309,Z1309⟩,⟨(R u107 Z2227 107),Z6448,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3075,Z7239,Z3075,Z3075⟩⟩,⟨⟨Z247,(R Z4912 u78 78),Z247,Z247⟩,⟨(R u93 Z1494 93),(R (R Z5561 u87 87) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6714,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3265,Z7459,Z3265,Z3265⟩⟩,⟨⟨(R u107 Z554 107),(R Z5037 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1778,Z5862,Z1778,Z1778⟩,⟨(R u113 Z2616 113),Z6869,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3553,Z7609,Z3553,Z3553⟩⟩,⟨⟨Z941,(R (R Z5160 u78 78) u112 112),Z941,Z941⟩,⟨Z1990,Z6148,Z1990,Z1990⟩,⟨(R u56 Z2854 56),Z7006,(R u56 Z2854 56),(R u56 Z2854 56)⟩,⟨Z3859,Z7783,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4370 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1325,Z5301,Z1325,Z1325⟩,⟨(R u43 Z2244 43),(R Z6554 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3139 109),Z7270,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4932 u112 112),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u93 Z1516 93),(R Z5620 u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2496 49),Z6755,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3320,Z7485,Z3320,Z3320⟩⟩,⟨⟨(R Z615 u92 92),(R Z5060 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1849,(R Z5990 u92 92),Z1849,Z1849⟩,⟨(R (R Z2680 u84 84) u120 120),Z6903,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3635,(R Z7696 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z999,(R Z5181 u78 78),Z999,Z999⟩,⟨Z2046,Z6306,Z2046,Z2046⟩,⟨Z2959,Z7035,Z2959,Z2959⟩,⟨Z3882,Z7814,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4506,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1359 u92 92),(R Z5343 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2299 45),Z6596,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3184,Z7406,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z449 65),(R Z4971 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1591,(R Z5682 u112 112),Z1591,Z1591⟩,⟨(R u113 Z2520 113),Z6801,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3373,Z7535,Z3373,Z3373⟩⟩,⟨⟨Z696,(R (R Z5082 u78 78) u84 84),Z696,Z696⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R u56 Z2748 56),Z6942,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3716,(R Z7737 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u22 Z1112 22),(R Z5205 u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u72 Z2082 72),Z6346,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2987,Z7125,Z2987,Z2987⟩,⟨Z4116,Z7845,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4684,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1411 u92 92),(R Z5402 u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2323 109),Z6670,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z7441,Z3209,Z3209⟩⟩,⟨⟨Z505,(R Z4997 u112 112),Z505,Z505⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5809 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6843 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3472,Z7579,Z3472,Z3472⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5120 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1959,Z6082,Z1959,Z1959⟩,⟨Z2807,Z6970,Z2807,Z2807⟩,⟨Z3799,(R Z7759 u92 92),Z3799,Z3799⟩⟩,⟨⟨(R Z1173 u24 24),Z5240,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2197,(R Z6412 u92 92),Z2197,Z2197⟩,⟨(R u107 Z3031 107),Z7194,(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32155 ok32155)
