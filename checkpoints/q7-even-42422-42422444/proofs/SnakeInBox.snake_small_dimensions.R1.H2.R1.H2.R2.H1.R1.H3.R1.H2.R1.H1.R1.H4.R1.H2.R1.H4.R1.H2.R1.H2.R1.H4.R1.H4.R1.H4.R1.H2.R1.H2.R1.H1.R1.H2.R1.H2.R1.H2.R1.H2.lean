import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s20409 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9371864818334892130348) (lf 1155209) (lf 1155209)) (node (lf 9150418326558640242840) (lf 7231871349203642138632) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832853197) (lf 15839412332) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 7674638256168252833928) (lf 9371873833230728282170) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9445588753034933305504) (lf 7305676342096147333132) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930637) (lf 9076843009546522525732) (lf 68727060930637) (lf 68727060930637)) (lf 7600743184681767469072)) (node (node (lf 161631833538599) (lf 1157516373229092878) (lf 161631833538599) (lf 161631833538599)) (node (lf 130305886871693) (lf 1261716) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 1108019662845558900) (lf 2039929) (lf 2039929)) (lf 7822347312344609701912)) (node (node (lf 7010555477762724118670) (lf 1157559257941311558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319253) (lf 1062977065341255784) (lf 134704470319253) (lf 134704470319253)) (lf 3326221) (lf 9297978755151535980574))) (node (node (node (lf 1188989886728962057) (lf 7600959373956556062766) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4094009373) (lf 8560199052099731406856) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1062939682348564516) (lf 8523603999) (lf 8523603999)) (lf 3162467)) (node (node (lf 120407194837147) (lf 9298239987019668127816) (lf 120407194837147) (lf 120407194837147)) (node (lf 179226167328839) (lf 8707908114877520871436) (lf 179226167328839) (lf 179226167328839)) (node (lf 8523751503) (lf 9002893906963499352106) (lf 8523751503) (lf 8523751503)) (lf 9371720687753653223440)) (node (node (lf 6789194545579406164104) (lf 2105498) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302214671) (lf 107762475499588) (lf 5302214671) (lf 5302214671)) (lf 139105067032763) (lf 9371657643955939688476)) (node (node (lf 11879686289) (lf 1157560360539963508) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068102) (lf 16778477690) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359007) (lf 9371909846634584522782))) (node (node (node (lf 11611021453) (lf 9150666020136072118318) (lf 11611021453) (lf 11611021453)) (node (lf 4228309023) (lf 9933258764) (lf 4228309023) (lf 4228309023)) (node (lf 1827033) (lf 1098971777902477354) (lf 1827033) (lf 1827033)) (lf 3457393)) (node (node (lf 1288081174635479071) (lf 8855401042256591503444) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 119310502125705) (lf 107761669537806) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153054011328954544) (lf 9224434979833511772202) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 9298086833846011674640)) (node (node (lf 24741897609229) (lf 17248993398) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 891803995617148966) (lf 7583965261) (lf 7583965261)) (lf 9445872513900345131196) (lf 7600878299267658596380)) (node (node (lf 4094074917) (lf 747678911131074568) (lf 4094074917) (lf 4094074917)) (node (lf 14564384921) (lf 129753513033766) (lf 14564384921) (lf 14564384921)) (lf 3457321) (lf 7822239234749645635624))) (node (node (node (lf 113811198828687) (lf 7822347328837284118582) (lf 113811198828687) (lf 113811198828687)) (node (lf 1056825) (lf 108861046964236) (lf 1056825) (lf 1056825)) (node (lf 1630375) (lf 1126029659550466156) (lf 1630375) (lf 1630375)) (lf 3277179)) (node (node (lf 29140078370853) (lf 141297177395208) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860593524939) (lf 7453367389375915655182) (lf 119860593524939) (lf 119860593524939)) (node (lf 1135043461982617780) (lf 1044950575559278662) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9297870665461944008728)) (node (node (lf 6936768500368374268044) (lf 1157554857747251238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410953392339) (lf 909835986312708166) (lf 120410953392339) (lf 120410953392339)) (lf 2105597) (lf 7896161312436369653788)) (node (node (lf 1107989974287311014) (lf 14093975560) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003407855819) (lf 127556503011396) (lf 138003407855819) (lf 138003407855819)) (lf 3522881) (lf 9150512894450206359592)))) (node (node (node (node (lf 1220749) (lf 7600878309163263246382) (lf 1220749) (lf 1220749)) (node (lf 138001394393259) (lf 7453250292487068925960) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832803997) (lf 134155988795496) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 117110136316053) (lf 9372062984415078187066) (lf 117110136316053) (lf 117110136316053)) (node (lf 178125984563269) (lf 8707628891700623392780) (lf 178125984563269) (lf 178125984563269)) (node (lf 1639378441600868396) (lf 7305676356389798494246) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 6198808649475800924176)) (node (node (lf 12282355879) (lf 1157559254183215118) (lf 12282355879) (lf 12282355879)) (node (lf 130306960629901) (lf 13154549828) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905775554793) (lf 9224480056511715786868) (lf 136905775554793) (lf 136905775554793)) (lf 8855392002071987912728)) (node (node (lf 1450033) (lf 1157562556476244038) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1108019658684809332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297) (lf 7896107270340352737310))) (node (node (node (lf 110511187435657) (lf 9298059828740921819182) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685107373) (lf 1098993766927073288) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 765703206453198886) (lf 14967070879) (lf 14967070879)) (lf 3309923)) (node (node (lf 119857371906203) (lf 9371900864724097204300) (lf 119857371906203) (lf 119857371906203)) (node (lf 14430101703) (lf 84672328613902) (lf 14430101703) (lf 14430101703)) (node (lf 201219084517454) (lf 945864784808034346) (lf 201219084517454) (lf 201219084517454)) (lf 9297942718657935556624)) (node (node (lf 8560118009301034123400) (lf 13154656324) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609439695047) (lf 134150754566260) (lf 122609439695047) (lf 122609439695047)) (lf 1144052860663316666) (lf 7600815248872875294748)) (node (node (lf 3959873589) (lf 693631317555904520) (lf 3959873589) (lf 3959873589)) (node (lf 5973401685) (lf 108862657576996) (lf 5973401685) (lf 5973401685)) (lf 3178789) (lf 6862972514117985091624))) (node (node (node (lf 112711552868493) (lf 9372080992216517935150) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341855) (lf 882786900220870668) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 1062957274534608964) (lf 1810641) (lf 1810641)) (lf 3252619)) (node (node (lf 999903581619609754) (lf 9372081013107238862932) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128106595131529) (lf 127552879132686) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255365235) (lf 9224263857341322543172) (lf 8255365235) (lf 8255365235)) (lf 9371900831738748370960)) (node (node (lf 97318390292645) (lf 141298653937706) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 909820593149919274) (lf 7583965201) (lf 7583965201)) (lf 8523833463) (lf 9371765730346996776988)) (node (node (lf 134702591025301) (lf 115458654142472) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 107763548586026) (lf 1794139) (lf 1794139)) (lf 3195179) (lf 9371765736944066543656))) (node (node (node (lf 927837191354318991) (lf 7896161326730020814902) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564857) (lf 134149814779916) (lf 1564857) (lf 1564857)) (node (lf 66528037642281) (lf 7305658340891777351716) (lf 66528037642281) (lf 66528037642281)) (lf 3473789)) (node (node (lf 160532187643941) (lf 1157552656710696968) (lf 160532187643941) (lf 160532187643941)) (node (lf 1679437) (lf 9002902898769591320590) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 9224416980828165046342) (lf 2023543) (lf 2023543)) (lf 7600842268271616311320)) (node (node (lf 8707709976289488437388) (lf 1157552658992398378) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631485651) (lf 1107994369917370438) (lf 14631485651) (lf 14631485651)) (lf 3252619) (lf 9298122869240100470812)) (node (node (lf 135252682399910) (lf 135249057988616) (lf 135252682399910) (lf 135252682399910)) (node (lf 8191345281055680184474) (lf 111063962566726) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227973) (lf 8855392010868080934952)))) (node (node (node (node (lf 1613973) (lf 9297978763947629002798) (lf 1613973) (lf 1613973)) (node (lf 138001260044443) (lf 7453367386077380771848) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 135255768875116) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 14295670933) (lf 9150512912042392404040) (lf 14295670933) (lf 14295670933)) (node (lf 14295834821) (lf 945864782794768396) (lf 14295834821) (lf 14295834821)) (node (lf 139104396091565) (lf 945864784539598886) (lf 139104396091565) (lf 139104396091565)) (lf 8855139796094808195088)) (node (node (lf 57727112241189) (lf 2105492) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 15570468968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445854497302812360920) (lf 9371909843336049639448)) (node (node (lf 7583703085) (lf 141303754670198) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 11141333030) (lf 119311441748167) (lf 119311441748167)) (lf 3424537) (lf 8855364983772758523934))) (node (node (node (lf 1155085) (lf 9298086850338686091310) (lf 1155085) (lf 1155085)) (node (lf 12685058205) (lf 9224479997138087886856) (lf 12685058205) (lf 12685058205)) (node (lf 17114587343) (lf 1062940781860192294) (lf 17114587343) (lf 17114587343)) (lf 3309929)) (node (node (lf 1279072875734892573) (lf 7896161339924160348238) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 40136939708425) (lf 909808498119360526) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 945866983831322666) (lf 1974385) (lf 1974385)) (lf 7822320286348798918672)) (node (node (lf 163831125213227) (lf 1720353) (lf 163831125213227) (lf 163831125213227)) (node (lf 999913480378728646) (lf 765702106538917924) (lf 999913480378728646) (lf 999913480378728646)) (lf 68727732084845) (lf 9371702679952213475356)) (node (node (lf 7718002741) (lf 945832896688652296) (lf 7718002741) (lf 7718002741)) (node (lf 5973385289) (lf 135250937036836) (lf 5973385289) (lf 5973385289)) (lf 3326245) (lf 7822203205952626606120))) (node (node (node (lf 112711552966797) (lf 8855364995867386429492) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325087) (lf 1044916486806503436) (lf 12819325087) (lf 12819325087)) (node (lf 2105553) (lf 1044943975536721990) (lf 2105553) (lf 2105553)) (lf 3449251)) (node (node (lf 270365) (lf 9298276037806919712880) (lf 270365) (lf 270365)) (node (lf 8560262142083443753096) (lf 7305649321597894688782) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 64329148440629) (lf 9224281871739832057924) (lf 64329148440629) (lf 64329148440629)) (lf 6420169582758764707864)) (node (node (lf 130303739125925) (lf 141303619993716) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448465) (lf 1098971777499824170) (lf 14027448465) (lf 14027448465)) (lf 140204578693311) (lf 8855337961075482624028)) (node (node (lf 1098981675520925860) (lf 1125981279830884360) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510733439131) (lf 127554758180906) (lf 121510733439131) (lf 121510733439131)) (lf 3326259) (lf 9371783751342576058408))) (node (node (node (lf 82209907429036952849072136) (lf 9150666024534118629430) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548465) (lf 882790198755753996) (lf 1548465) (lf 1548465)) (node (lf 1621361843598065704) (lf 945864784405381156) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3383707)) (node (node (lf 11611218085) (lf 141297177427980) (lf 11611218085) (lf 11611218085)) (node (lf 59928551661581) (lf 9076707889463073259534) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826975031351) (lf 8707908148962381332554) (lf 69826975031351) (lf 69826975031351)) (lf 9297942723055982067736)) (node (node (lf 3154468879) (lf 1157552660737228868) (lf 3154468879) (lf 3154468879)) (node (lf 119311307530437) (lf 1062960572666839114) (lf 119311307530437) (lf 119311307530437)) (lf 3449251) (lf 7600815249972386922526)) (node (node (lf 8120639541) (lf 882790198487318536) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956382669815962) (lf 137452242026566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211591) (lf 9298122875837170237480)))) (node (node (node (node (lf 40133852274697) (lf 8855274920576303972398) (lf 40133852274697) (lf 40133852274697)) (node (lf 9224227824150619963546) (lf 945864782526332936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604055) (lf 747687708432056356) (lf 8523604055) (lf 8523604055)) (lf 3408225)) (node (node (lf 972865490711117960) (lf 9298113886230101524552) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 47834058006599) (lf 8560199054298754662412) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554573168812) (lf 7305793452179133595690) (lf 138554573168812) (lf 138554573168812)) (lf 7379409277394614468624)) (node (node (lf 89464347826477860678565896) (lf 141302814638184) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535523139655) (lf 16778428538) (lf 44535523139655) (lf 44535523139655)) (lf 69827377979451) (lf 6715326497336932417564)) (node (node (lf 11879702701) (lf 1157560359734657128) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164807) (lf 13557252170) (lf 135804116164807) (lf 135804116164807)) (lf 3375389) (lf 7896161313535881281566))) (node (node (node (lf 42334217805837) (lf 9371900848231422787630) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091037) (lf 7305550241306580729868) (lf 16980091037) (lf 16980091037)) (node (lf 729169) (lf 882798995788300330) (lf 729169) (lf 729169)) (lf 3244399)) (node (node (lf 8117414157133615939732) (lf 9150666037728258162766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729259970569) (lf 10335928334) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057856689) (lf 1062964972189745194) (lf 132507057856689) (lf 132507057856689)) (lf 9371864802941729341456)) (node (node (lf 11678351531) (lf 17248878696) (lf 11678351531) (lf 11678351531)) (node (lf 1712209) (lf 1062939681945911332) (lf 1712209) (lf 1712209)) (lf 139105067245805) (lf 7895990175650529263644)) (node (node (lf 942139) (lf 693632417067548680) (lf 942139) (lf 942139)) (node (lf 8120901657) (lf 108862791794726) (lf 8120901657) (lf 8120901657)) (lf 3309863) (lf 9150368779262130241576))) (node (node (node (lf 43432789811215) (lf 8855337975369133785142) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325167) (lf 10335911948) (lf 17114325167) (lf 17114325167)) (node (lf 1908935) (lf 1126008768829538374) (lf 1908935) (lf 1908935)) (lf 3162491)) (node (node (lf 1319069) (lf 141296371245064) (lf 1319069) (lf 1319069)) (node (lf 181425459003467) (lf 7305676343195658960910) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727329169461) (lf 9224471022924181962820) (lf 68727329169461) (lf 68727329169461)) (lf 6420178589958019465240)) (node (node (lf 130304007577765) (lf 1157554857613033508) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 115461875466308) (lf 16174948553) (lf 16174948553)) (lf 1056895) (lf 7822347314543632957468)) (node (node (lf 1499191) (lf 93467615510536) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 137450362978346) (lf 122610245066907) (lf 122610245066907)) (lf 3211583) (lf 9371864816135868874792))) (node (node (node (lf 114910844559503) (lf 8855337977568157040698) (lf 114910844559503) (lf 114910844559503)) (node (lf 2105529) (lf 7305649320498383061004) (lf 2105529) (lf 2105529)) (node (lf 15638012073) (lf 9076689887159191650340) (lf 15638012073) (lf 15638012073)) (lf 5756068777307456864272)) (node (node (lf 1368103) (lf 141297177444366) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 9076842997451894620174) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114800375) (lf 9224471026222716846154) (lf 17114800375) (lf 17114800375)) (lf 7896107267041817853976)) (node (node (lf 97318524510351) (lf 1157562556342026308) (lf 97318524510351) (lf 97318524510351)) (node (lf 134705007206611) (lf 129756466151532) (lf 134705007206611) (lf 134705007206611)) (lf 3211529) (lf 8855220868584682405918)) (node (node (lf 12416639157) (lf 1125984578365767688) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 134153975529546) (lf 8389369941) (lf 8389369941)) (lf 3457353) (lf 9372026945722454507560))))) (node (node (node (node (node (lf 1220745) (lf 9372026947921477763116) (lf 1220745) (lf 1220745)) (node (lf 1531963) (lf 9076545756577952743432) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 16376283252) (lf 16980353243) (lf 16980353243)) (lf 3244363)) (node (node (lf 10537345173) (lf 8855419042361449857082) (lf 10537345173) (lf 10537345173)) (node (lf 1613893) (lf 7453250294686092181516) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 9224416962136467374116) (lf 68727060930605) (lf 68727060930605)) (lf 7822104113566684741648)) (node (node (lf 100617059377319) (lf 141301338193934) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323589) (lf 11007066148) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528440393833) (lf 1126034061355073652) (lf 66528440393833) (lf 66528440393833)) (lf 8855364980474223640600)) (node (node (lf 855780697969082534) (lf 1157560357452955718) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 134704470204565) (lf 1099005862360285288) (lf 134704470204565) (lf 134704470204565)) (lf 3244303) (lf 9371765731446508404766))) (node (node (node (lf 11342585993) (lf 7822320302841473335342) (lf 11342585993) (lf 11342585993)) (node (lf 8389107757) (lf 9076707886164538376200) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 1098968479367594020) (lf 14967070935) (lf 14967070935)) (lf 3195235)) (node (node (lf 120409073885339) (lf 9372026963314640552008) (lf 120409073885339) (lf 120409073885339)) (node (lf 118211393167559) (lf 9224434963340837355532) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523751471) (lf 9076680883258471776298) (lf 8523751471) (lf 8523751471)) (lf 7379481334988652527632)) (node (node (lf 8560118009301034123428) (lf 17248321572) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 108861987127366) (lf 5302181903) (lf 5302181903)) (lf 140204578660539) (lf 6420223628153316507676)) (node (node (lf 16174686381) (lf 1157562559563251828) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621101254) (lf 91270471270436) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3440927) (lf 9372026940224896368670))) (node (node (node (lf 13758505101) (lf 9298239972726016966702) (lf 13758505101) (lf 13758505101)) (node (lf 8523341879) (lf 84672328597516) (lf 8523341879) (lf 8523341879)) (node (lf 1827025) (lf 1107978977157234730) (lf 1827025) (lf 1827025)) (lf 3506545)) (node (node (lf 10551960982613844549646) (lf 9298122900026426048596) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128106595147913) (lf 108861181181966) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913395) (lf 945864786552864836) (lf 7986913395) (lf 7986913395)) (lf 9371873810140984098832)) (node (node (lf 59926403964965) (lf 16778535034) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 115459862200358) (lf 5436448785) (lf 5436448785)) (lf 9445872513900345000124) (lf 7822239228152575868956)) (node (node (lf 7852171301) (lf 765693309640589320) (lf 7852171301) (lf 7852171301)) (node (lf 16711885013) (lf 134151559610406) (lf 16711885013) (lf 16711885013)) (lf 3506473) (lf 8855256902879259574312))) (node (node (node (lf 95668115996815) (lf 8855364996966898057270) (lf 95668115996815) (lf 95668115996815)) (node (lf 1056817) (lf 111060070252556) (lf 1056817) (lf 1056817)) (node (lf 135255501095078) (lf 1108019659087462516) (lf 135255501095078) (lf 135255501095078)) (lf 3375485)) (node (node (lf 1315079681447624741) (lf 17248092168) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13826097355) (lf 945863683417341966) (lf 13826097355) (lf 13826097355)) (node (lf 136355885252788) (lf 1098993771087822918) (lf 136355885252788) (lf 136355885252788)) (lf 6420223625954293252120)) (node (node (lf 8707655931444491223180) (lf 1157559255793827878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119861130461395) (lf 115462009684038) (lf 119861130461395) (lf 119861130461395)) (lf 2105593) (lf 8855392004271011168284)) (node (node (lf 135252682408119) (lf 127552476479496) (lf 135252682408119) (lf 135252682408119)) (node (lf 120410684874907) (lf 129755526299716) (lf 120410684874907) (lf 120410684874907)) (lf 3547567) (lf 9298086847040151207976)))) (node (node (node (node (lf 1351821) (lf 7822239238048180518958) (lf 1351821) (lf 1351821)) (node (lf 138001394393243) (lf 945849389363314696) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353229) (lf 135255500439656) (lf 16980353229) (lf 16980353229)) (lf 3539285)) (node (node (lf 12147990677) (lf 9371864833728054919240) (lf 12147990677) (lf 12147990677)) (node (lf 178126521434181) (lf 9224137725765430362124) (lf 178126521434181) (lf 178126521434181)) (node (lf 1639371844329504812) (lf 9076563787469136674854) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 7379400270195359711248)) (node (node (lf 100067236446375) (lf 1157560353694859278) (lf 100067236446375) (lf 100067236446375)) (node (lf 8707854109071898132676) (lf 13288767558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905775554777) (lf 9298113859841822457880)) (node (node (lf 3288719401) (lf 1157552661139882058) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834291348) (lf 1126034057194324084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522833) (lf 8855337962174994251806))) (node (node (node (lf 110512261177481) (lf 9371864819434403758126) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685107357) (lf 1108000966181830664) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 882796796765044774) (lf 14967038159) (lf 14967038159)) (lf 3342691)) (node (node (lf 981886983952629915) (lf 9372026965513663807564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117661570236615) (lf 765693310043242510) (lf 117661570236615) (lf 117661570236615)) (node (lf 201219084517422) (lf 8560181056392919564330) (lf 201219084517422) (lf 201219084517422)) (lf 7600869285471334072336)) (node (node (lf 8560118009301034107016) (lf 17248600134) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813078204559) (lf 135250266194038) (lf 113813078204559) (lf 113813078204559)) (lf 138555311210682) (lf 7822176177757792567324)) (node (node (lf 450613) (lf 6124949611188743929864) (lf 450613) (lf 450613)) (node (lf 5973401673) (lf 111061680865316) (lf 5973401673) (lf 5973401673)) (lf 3195173) (lf 7379481348182792060968))) (node (node (node (lf 11611119757) (lf 9371765743541136310324) (lf 11611119757) (lf 11611119757)) (node (lf 96114251522628260181950494) (lf 891794099475628044) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2105565) (lf 1098986071553638468) (lf 2105565) (lf 2105565)) (lf 3277175)) (node (node (lf 8191210140627843104910) (lf 9150666042126304673878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769540) (lf 134149948997646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974963) (lf 8560199085085080240196) (lf 974963) (lf 974963)) (lf 9298239956233342550032)) (node (node (lf 97318390292621) (lf 141300532985926) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 115460130635818) (lf 14027448525) (lf 14027448525)) (lf 115457138711704186634616894) (lf 7600959364060951412764)) (node (node (lf 134702859460773) (lf 1044916486538067976) (lf 134702859460773) (lf 134702859460773)) (node (lf 1558312547588472923) (lf 108863060230186) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3244331) (lf 7379535391378320605224))) (node (node (node (lf 113261375897743) (lf 9298113876334496874550) (lf 113261375897743) (lf 113261375897743)) (node (lf 1564849) (lf 137448349712396) (lf 1564849) (lf 1564849)) (node (lf 62129453998121) (lf 7305676355290286866468) (lf 62129453998121) (lf 62129453998121)) (lf 3506557)) (node (node (lf 160532187676709) (lf 1157554855733985288) (lf 160532187676709) (lf 160532187676709)) (node (lf 59928551710789) (lf 9076689875064563744782) (lf 59928551710789) (lf 59928551710789)) (node (lf 69827109511255) (lf 9076897071433748742214) (lf 69827109511255) (lf 69827109511255)) (lf 7822203197156533583896)) (node (node (lf 1433647) (lf 1157554858015686698) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1126008768426885190) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 9298239962830412316700)) (node (node (lf 3825655849) (lf 137448081276936) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675162) (lf 14094483526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293509) (lf 9371900844932887904296)))) (node (node (node (node (lf 1613989) (lf 7527109347266800336942) (lf 1613989) (lf 1613989)) (node (lf 855787295844155546) (lf 945863683014688776) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6376087631) (lf 137454792163436) (lf 6376087631) (lf 6376087631)) (lf 3539291)) (node (node (lf 1261056277933719577) (lf 9298086864632337252424) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 14295867589) (lf 8560181039900245147660) (lf 14295867589) (lf 14295867589)) (node (lf 132507057627309) (lf 9076707902657212792870) (lf 132507057627309) (lf 132507057627309)) (lf 9297861653864642740240)) (node (node (lf 57727112241161) (lf 141298251235364) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 15838904428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445854497302006923448) (lf 9298239960631389061144)) (node (node (lf 3288670225) (lf 141304023105658) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415315) (lf 11409768490) (lf 135804250415315) (lf 135804250415315)) (lf 3473689) (lf 9150512888952648220702))) (node (node (node (lf 24740957921293) (lf 9371873826633658515502) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091061) (lf 666610819571761164) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 1098969578879221798) (lf 14966972575) (lf 14966972575)) (lf 3178861)) (node (node (lf 10478164998020239958028) (lf 8855392031758801862734) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259986953) (lf 115458654191630) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194665) (lf 8560199070791429079082) (lf 7584194665) (lf 7584194665)) (lf 7896107262643771342864)) (node (node (lf 163831125229611) (lf 1720481) (lf 163831125229611) (lf 163831125229611)) (node (lf 936862535504150670) (lf 891802896105521188) (lf 936862535504150670) (lf 936862535504150670)) (lf 114852675792889672658419804) (lf 9371720694350722990108)) (node (node (lf 942133) (lf 8707493781512778776584) (lf 942133) (lf 942133)) (node (lf 8120901717) (lf 137449960325156) (lf 8120901717) (lf 8120901717)) (lf 3162407) (lf 7895990182247599030312))) (node (node (node (lf 918828892453732493) (lf 9372026952319524274228) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325179) (lf 1062930885316018188) (lf 17114325179) (lf 17114325179)) (node (lf 9445732885817342951584) (lf 1062958374046236742) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473785)) (node (node (lf 270361) (lf 9372063014101892137072) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 945847190742679566) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 9224416979728653418564) (lf 68727597867093) (lf 68727597867093)) (lf 7600761203478323494936)) (node (node (lf 103915460059277) (lf 141303754211446) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432137) (lf 1107978976754581546) (lf 14027432137) (lf 14027432137)) (lf 9445881521099733975230) (lf 9298059818845317169180)) (node (node (lf 1098979476296204436) (lf 10335879176) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138003542139035) (lf 129753781469226) (lf 138003542139035) (lf 138003542139035)) (lf 3391797) (lf 7600959370658021179432))) (node (node (node (lf 82209907429036952849055752) (lf 9372026953419035902006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548449) (lf 891797398010511372) (lf 1548449) (lf 1548449)) (node (lf 16712081641) (lf 8560181053094384680996) (lf 16712081641) (lf 16712081641)) (lf 3408255)) (node (node (lf 12148088997) (lf 10805673996) (lf 12148088997) (lf 12148088997)) (node (lf 114912724082885) (lf 9224281842053018107918) (lf 114912724082885) (lf 114912724082885)) (node (lf 13798732086666477846614) (lf 9003056054142271029322) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 9371765728147973521432)) (node (node (lf 3154436111) (lf 1157554859760517188) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771155) (lf 1098989369685868618) (lf 134704738771155) (lf 134704738771155)) (lf 3482023) (lf 7895963155152276619294)) (node (node (lf 3825541145) (lf 891797397742075912) (lf 3825541145) (lf 3825541145)) (node (lf 6241869909) (lf 14094516298) (lf 6241869909) (lf 6241869909)) (lf 3227975) (lf 9371909852132142661672)))) (node (node (node (node (lf 40134926016521) (lf 9150422825756193669166) (lf 40134926016521) (lf 40134926016521)) (node (lf 1126003273486385306) (lf 8560181037701221892104) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6376054815) (lf 882795697253416996) (lf 6376054815) (lf 6376054815)) (lf 3440993)) (node (node (lf 972878685320454292) (lf 8855401035659521736776) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1468220762757857351) (lf 1062964970176479244) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 131957301805228) (lf 7453367404769078444074) (lf 131957301805228) (lf 131957301805228)) (lf 8855148803294062952464)) (node (node (lf 101716168335525) (lf 141303083073644) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523106831) (lf 90170289455140) (lf 44535523106831) (lf 44535523106831)) (lf 13946306041455445950522) (lf 7822131141761518780444)) (node (node (lf 11879702673) (lf 1157562558757945448) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 1720474) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391773) (lf 9298113863140357341214))) (node (node (node (lf 1207006484530069517) (lf 9150548926545760272430) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1564735) (lf 945833996468731916) (lf 1564735) (lf 1564735)) (node (lf 663585) (lf 891806195043057706) (lf 663585) (lf 663585)) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 9298239990318203011150) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99135754527527676485877768) (lf 90169483231246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057660081) (lf 1098993769208774698) (lf 132507057660081) (lf 132507057660081)) (lf 7822347307946563190800)) (node (node (lf 12483657899) (lf 15839010924) (lf 12483657899) (lf 12483657899)) (node (lf 5436465225) (lf 1098968478964940836) (lf 5436465225) (lf 5436465225)) (lf 139105067245789) (lf 9297942725255005323292)) (node (node (lf 1378164162030911540) (lf 7453124191697502322696) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 14564384981) (lf 111061815083046) (lf 14564384981) (lf 14564384981)) (lf 3326247) (lf 9297942731852075089960))) (node (node (node (lf 43433863553039) (lf 9150485880549023481910) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325151) (lf 90169349013516) (lf 17114325151) (lf 17114325151)) (node (lf 1908903) (lf 1099005862762938472) (lf 1908903) (lf 1908903)) (lf 3187075)) (node (node (lf 1319065) (lf 141302814277665) (lf 1319065) (lf 1319065)) (node (lf 181425459019851) (lf 7453250295785603809294) (lf 181425459019851) (lf 181425459019851)) (node (lf 13724918087124272185396) (lf 9224480030123436720196) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7600770210677578252312)) (node (node (lf 130304007577741) (lf 1157518573862993958) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399313) (lf 1044942875622441028) (lf 14027399313) (lf 14027399313)) (lf 1056893) (lf 7896134290838605381660)) (node (node (lf 7986405415) (lf 107761266884616) (lf 7986405415) (lf 7986405415)) (node (lf 138003676356811) (lf 108864805060676) (lf 138003676356811) (lf 138003676356811)) (lf 3350935) (lf 7822347321140702724136))) (node (node (node (lf 6493974569610265067656) (lf 9150485882748046737466) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1450145) (lf 945846091096817676) (lf 1450145) (lf 1450145)) (node (lf 136905372803273) (lf 9224263839749136498724) (lf 136905372803273) (lf 136905372803273)) (lf 5829855753602429288464)) (node (node (lf 30239724216359) (lf 17248141326) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 9076861011850404134926) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 9224480033421971603530) (lf 16712130775) (lf 16712130775)) (lf 8855337958876459368472)) (node (node (lf 105015105904807) (lf 1157536168196784198) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510330785941) (lf 134154512662644) (lf 121510330785941) (lf 121510330785941)) (lf 3293449) (lf 9371729702649489375262)) (node (node (lf 12416622761) (lf 6125057697579801018376) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 135253487173706) (lf 6241820701) (lf 6241820701)) (lf 3490121) (lf 9372062974519473537064))))) (node (node (node (node (node (lf 1351817) (lf 9372080991117006307372) (lf 1351817) (lf 1351817)) (node (lf 8254873643) (lf 7231889363602151653384) (lf 8254873643) (lf 8254873643)) (node (lf 14832804045) (lf 16510500982) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 99516339658901) (lf 9150666026733141884986) (lf 99516339658901) (lf 99516339658901)) (node (lf 46734412161093) (lf 945849389631750156) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722466349) (lf 9224480012531250675748) (lf 62129722466349) (lf 62129722466349)) (lf 7895891089861657165840)) (node (node (lf 11745435815) (lf 1157552657113350158) (lf 11745435815) (lf 11745435815)) (node (lf 130306155323533) (lf 11141283878) (lf 130306155323533) (lf 130306155323533)) (node (lf 113643749955258445145505848) (lf 9224435013918372233320) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371873814539030609944)) (node (node (lf 855780697969082510) (lf 1126008766681628705) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 9003002018649834406084) (lf 1126027460124557416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408145) (lf 7600959365160463040542))) (node (node (node (lf 13490069641) (lf 8855337970971087274030) (lf 13490069641) (lf 13490069641)) (node (lf 8389107741) (lf 1044950571398529032) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 1107975678622351396) (lf 14967070927) (lf 14967070927)) (lf 3228003)) (node (node (lf 120409073901723) (lf 9372062992111659581512) (lf 120409073901723) (lf 120409073901723)) (node (lf 13893181639) (lf 9224479999337111142412) (lf 13893181639) (lf 13893181639)) (node (lf 7583948847) (lf 9224254835848416624682) (lf 7583948847) (lf 7583948847)) (lf 7822203192758487072784)) (node (node (lf 8560081976655523119240) (lf 17248337958) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858300559) (lf 127553684799592) (lf 114912858300559) (lf 114912858300559)) (lf 139654890217690) (lf 6715371533333206204444)) (node (node (lf 11879653521) (lf 1157562559697469558) (lf 11879653521) (lf 11879653521)) (node (lf 1108007568553951430) (lf 93469494558756) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3490079) (lf 9372080983420424912926))) (node (node (node (lf 95118293082253) (lf 9372026949020989390894) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243487) (lf 738671712144752652) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 891820488694218820) (lf 2105567) (lf 2105567)) (lf 3539313)) (node (node (lf 122606218076303) (lf 9298239993616737894484) (lf 122606218076303) (lf 122606218076303)) (node (lf 128107132035269) (lf 111060204470286) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255348851) (lf 8560181070686570725444) (lf 8255348851) (lf 8255348851)) (lf 8855391997673941401616)) (node (node (lf 59926403964941) (lf 17249026170) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965257) (lf 882798995385647146) (lf 7583965257) (lf 7583965257)) (lf 9445872513899808129212) (lf 8855256896282189807644)) (node (node (lf 11363716799950966136868) (lf 891794099207192584) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885001) (lf 135251071254566) (lf 16711885001) (lf 16711885001)) (lf 3522857) (lf 9150404808059149271080))) (node (node (node (lf 113260302041231) (lf 9298086854736732602422) (lf 113260302041231) (lf 113260302041231)) (node (lf 96718788214909369626001440) (lf 14094008332) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1908841) (lf 1126034057596977268) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 1315079681447624741) (lf 1157532865501102088) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14631403723) (lf 9224254820455253835790) (lf 14631403723) (lf 14631403723)) (node (lf 138554908508340) (lf 1108000970342580294) (lf 138554908508340) (lf 138554908508340)) (lf 9297915701458217795608)) (node (node (lf 8707709976289488486540) (lf 1157560355305472038) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14363033811) (lf 1044943975134068806) (lf 14363033811) (lf 14363033811)) (lf 2105585) (lf 9371900838335818137628)) (node (node (lf 135252279746726) (lf 129751499767816) (lf 135252279746726) (lf 135252279746726)) (node (lf 138003407855771) (lf 134153572876356) (lf 138003407855771) (lf 138003407855771)) (lf 3178821) (lf 9371873823335123632168)))) (node (node (node (node (lf 1613965) (lf 7896026214343152943150) (lf 1613965) (lf 1613965)) (node (lf 138001528610987) (lf 8707628889501600137224) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832738461) (lf 137454523727976) (lf 14832738461) (lf 14832738461)) (lf 3359063)) (node (node (lf 14295474325) (lf 7822347338732888768584) (lf 14295474325) (lf 14295474325)) (node (lf 178126521466949) (lf 7305793435686459179020) (lf 178126521466949) (lf 178126521466949)) (node (lf 1639378441399271468) (lf 7305793449980110340134) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7600761199080276983824)) (node (node (lf 1384489) (lf 1157562552718147598) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 13557203018) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641238745) (lf 9371900836136794882072)) (node (node (lf 3288719377) (lf 1157560357721391178) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 1126035156705951862) (lf 1761367) (lf 1761367)) (lf 3375385) (lf 9298059819944828796958))) (node (node (node (lf 110512261243017) (lf 8855364992568851546158) (lf 110512261243017) (lf 110512261243017)) (node (lf 16980091067) (lf 1126015364691345416) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 891803996019802150) (lf 17114587351) (lf 17114587351)) (lf 3178857)) (node (node (lf 119859250954395) (lf 9372062994310682837068) (lf 119859250954395) (lf 119859250954395)) (node (lf 1646665) (lf 882786900355088398) (lf 1646665) (lf 1646665)) (node (lf 201218144714798) (lf 8707755008982864412714) (lf 201218144714798) (lf 201218144714798)) (lf 9371765723749927010320)) (node (node (lf 1400875) (lf 13557309514) (lf 1400875) (lf 1400875)) (node (lf 122609439694991) (lf 137449289449594) (lf 122609439694991) (lf 122609439694991)) (lf 139654822838458) (lf 7895963154052764991516)) (node (node (lf 7717969973) (lf 6272523563778688778248) (lf 7717969973) (lf 7717969973)) (node (lf 8120901719) (lf 14094204964) (lf 8120901719) (lf 8120901719)) (lf 3227941) (lf 7527055300772736909352))) (node (node (node (lf 13758603405) (lf 9371846808334429126708) (lf 13758603405) (lf 13758603405)) (node (lf 12819325111) (lf 909808497985142796) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 1107993270808395844) (lf 1777873) (lf 1777873)) (lf 3408249)) (node (node (lf 999903581619609742) (lf 9298239994716249522262) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 7969930299079227113608) (lf 135249460641806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1007731) (lf 8707773037675025088580) (lf 1007731) (lf 1007731)) (lf 9372026932528314974224)) (node (node (lf 130304007577771) (lf 17248698522) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448521) (lf 1044928581971279914) (lf 14027448521) (lf 14027448521)) (lf 140204578889951) (lf 7822320292945868685340)) (node (node (lf 134702322458773) (lf 1062930885047582728) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439179) (lf 111062083518506) (lf 121510733439179) (lf 121510733439179)) (lf 3309867) (lf 8855274917277769089064))) (node (node (node (lf 9346855575561) (lf 9371900852629469298742) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105535) (lf 738675010679635980) (lf 2105535) (lf 2105535)) (node (lf 66527500509225) (lf 7305793448880598712356) (lf 66527500509225) (lf 66527500509225)) (lf 3539325)) (node (node (lf 1315079681447624741) (lf 1157559253780561928) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 42336231399437) (lf 945866981952274446) (lf 42336231399437) (lf 42336231399437)) (node (lf 69827109511223) (lf 9224480031222948347974) (lf 69827109511223) (lf 69827109511223)) (lf 7895990173451506008088)) (node (node (lf 25841409253391) (lf 1157560355573907498) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287651155116117) (lf 115462278119498) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3350935) (lf 9372026939125384740892)) (node (node (lf 3825655833) (lf 738675010411200520) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029609626) (lf 127556637229126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342661) (lf 8855401018067335692328)))) (node (node (node (node (lf 1122313) (lf 7600896323561772761134) (lf 1122313) (lf 1122313)) (node (lf 1126004373065261226) (lf 8707745983091911983112) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6376087583) (lf 135256305746036) (lf 6376087583) (lf 6376087583)) (lf 3318163)) (node (node (lf 10330573028833030774792) (lf 9371873840927309676616) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 116561924391109) (lf 8707754992490189996044) (lf 116561924391109) (lf 116561924391109)) (node (lf 139104127393965) (lf 1044950573411794982) (lf 139104127393965) (lf 139104127393965)) (lf 9371648630159615164432)) (node (node (lf 57727112224777) (lf 141300398719044) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 16375775348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056315) (lf 9372026936926361485336)) (node (node (lf 7583703081) (lf 1157554862176436328) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 13154598980) (lf 122609976631495) (lf 122609976631495)) (lf 3490073) (lf 9298086841542593069086))) (node (node (node (lf 42333143965709) (lf 7896161322331974303790) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992669) (lf 78074720927756) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 1107976778133979174) (lf 17114587295) (lf 17114587295)) (lf 3244397)) (node (node (lf 10478164998020239958028) (lf 9150548944137946316878) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729796874309) (lf 1044916486940721166) (lf 57729796874309) (lf 57729796874309)) (node (lf 111225898279994892218925104) (lf 9002920928561263624234) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 8855337954478412857360)) (node (node (lf 102816082665643) (lf 1720449) (lf 102816082665643) (lf 102816082665643)) (node (lf 999913480378695822) (lf 115459727982628) (lf 999913480378695822) (lf 999913480378695822)) (lf 114852675792889672121417788) (lf 7600842270470639566876)) (node (node (lf 483383) (lf 666610819303325704) (lf 483383) (lf 483383)) (node (lf 5973385241) (lf 93469628776486) (lf 5973385241) (lf 5973385241)) (lf 3211559) (lf 8043564134837543878696))) (node (node (node (lf 1171471) (lf 9372080995515052818484) (lf 1171471) (lf 1171471)) (node (lf 17114325175) (lf 1107966881589805068) (lf 17114325175) (lf 17114325175)) (node (lf 2900082) (lf 1098987171065266246) (lf 2900082) (lf 2900082)) (lf 3506553)) (node (node (lf 270353) (lf 9372081028500401651824) (lf 270353) (lf 270353)) (node (lf 1486237360290627659) (lf 9076545759876487626766) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727597867061) (lf 9076861041537218084932) (lf 68727597867061) (lf 68727597867061)) (lf 7822122132363240767512)) (node (node (lf 130304812884139) (lf 141304022646906) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948557) (lf 891820488291565636) (lf 16174948557) (lf 16174948557)) (lf 1153061708849987774) (lf 9371846795140289593372)) (node (node (lf 1098981675319459988) (lf 90169080578056) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245066955) (lf 134151828045866) (lf 122610245066955) (lf 122610245066955)) (lf 3359031) (lf 7896107275837910876200))) (node (node (node (lf 79724190736521) (lf 9372062982216054931510) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105533) (lf 1044919785341386764) (lf 2105533) (lf 2105533)) (node (lf 16712016073) (lf 8707755005684329529380) (lf 16712016073) (lf 16712016073)) (lf 3441023)) (node (node (lf 12148121765) (lf 1157554856002420748) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323595) (lf 1044950571801182222) (lf 130306155323595) (lf 130306155323595)) (node (lf 13798732086666477846582) (lf 9224416983027188301898) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 7600959361861928157208)) (node (node (lf 4228243471) (lf 1157559257807093828) (lf 4228243471) (lf 4228243471)) (node (lf 119311307530389) (lf 1107996568940625994) (lf 119311307530389) (lf 119311307530389)) (lf 3514795) (lf 9297915704756752678942)) (node (node (lf 8120639529) (lf 1044919785072951304) (lf 8120639529) (lf 8120639529)) (node (lf 6241869901) (lf 127556905664586) (lf 6241869901) (lf 6241869901)) (lf 3293511) (lf 8855419032465845207080)))) (node (node (node (node (lf 40134926082057) (lf 9297996778346138517550) (lf 40134926082057) (lf 40134926082057)) (node (lf 1126004372998013082) (lf 9076689871766028861448) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523604047) (lf 891802896508174372) (lf 8523604047) (lf 8523604047)) (lf 3473761)) (node (node (lf 972878685320454280) (lf 9150548940839411433544) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 179225630408775) (lf 1098993767195508748) (lf 179225630408775) (lf 179225630408775)) (node (lf 138554371571884) (lf 945863685296390186) (lf 138554371571884) (lf 138554371571884)) (lf 6420223621556246741008)) (node (node (lf 92919941079177) (lf 141303619944564) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214727) (lf 91269801082918) (lf 5302214727) (lf 5302214727)) (lf 13946297033705831219258) (lf 7895918118056491204636)) (node (node (lf 16174686383) (lf 1157559260491448428) (lf 16174686383) (lf 16174686383)) (node (lf 999917878962176198) (lf 15570518120) (lf 999917878962176198) (lf 999917878962176198)) (lf 3490077) (lf 8855401012569777553438))) (node (node (node (lf 1207006484530167821) (lf 9298122879135705120814) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4228341791) (lf 8559928838321111941132) (lf 4228341791) (lf 4228341791)) (node (lf 106390194915959185433296928) (lf 1044928582373933098) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408241)) (node (node (lf 8117414157133615890572) (lf 9372062995410194464846) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99135754527527676485861384) (lf 91268994875406) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1153054011597586640) (lf 8707908131370195288106) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 8855364976076177129488)) (node (node (lf 12483674283) (lf 17248911468) (lf 12483674283) (lf 12483674283)) (node (lf 7583965263) (lf 1125990076729212964) (lf 7583965263) (lf 7583965263)) (lf 139105067180253) (lf 9371729701549977747484)) (node (node (lf 1482805) (lf 9933225992) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 14094221350) (lf 14564384969) (lf 14564384969)) (lf 3408169) (lf 9371729708147047514152))) (node (node (node (lf 43433863667727) (lf 9371846809433940754486) (lf 43433863667727) (lf 43433863667727)) (node (lf 1056829) (lf 91268860657676) (lf 1056829) (lf 1056829)) (node (lf 2023623) (lf 1108013062017695848) (lf 2023623) (lf 2023623)) (lf 3219847)) (node (node (lf 1319057) (lf 141303082745889) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 945849389765967886) (lf 120410416455883) (lf 120410416455883)) (node (lf 138555110105300) (lf 9002920943954426413126) (lf 138555110105300) (lf 138555110105300)) (lf 7895918115857467949080)) (node (node (lf 130303739076749) (lf 1157533967026012198) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 1107993270405742660) (lf 16174948497) (lf 16174948497)) (lf 1056881) (lf 8855364982673246896156)) (node (node (lf 11437512784544570728486) (lf 108860778528776) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122610245001371) (lf 111063828348996) (lf 122610245001371) (lf 122610245001371)) (lf 3440961) (lf 7896134297435675148328))) (node (node (node (lf 7674638256168252850316) (lf 9371846811632964010042) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105521) (lf 7305658327697637818380) (lf 2105521) (lf 2105521)) (node (lf 1117024664621220008) (lf 9224281854147646013476) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 6420151563962208682000)) (node (node (lf 161631296618535) (lf 141297580097550) (lf 161631296618535) (lf 161631296618535)) (node (lf 130306960629963) (lf 9076897040647423164430) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114783959) (lf 1099008065544290412) (lf 17114783959) (lf 17114783959)) (lf 9298059816646293913624)) (node (node (lf 96218744414351) (lf 1157552660871446598) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 135254024290422) (lf 134704470319301) (lf 134704470319301)) (lf 3178765) (lf 7379517371482252951582)) (node (node (lf 16711622837) (lf 7453223270889304653832) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 137452510462026) (lf 8389369885) (lf 8389369885)) (lf 3539273) (lf 9372080988917983051816))))) (node (node (node (node (node (lf 1613961) (lf 6863008546213539004462) (lf 1613961) (lf 1613961)) (node (lf 103916399583387) (lf 7305676339897124077576) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353237) (lf 16778936442) (lf 16980353237) (lf 16980353237)) (lf 3342667)) (node (node (lf 117108525703317) (lf 9298239979323086733370) (lf 117108525703317) (lf 117108525703317)) (node (lf 1459212463857270853) (lf 8560054939110678544396) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68726792233005) (lf 7231889380094826070054) (lf 68726792233005) (lf 68726792233005)) (lf 9297843639466133225488)) (node (node (lf 12282306727) (lf 1157554856136638478) (lf 12282306727) (lf 12282306727)) (node (lf 130306960629957) (lf 11409719338) (lf 130306960629957) (lf 130306960629957)) (node (lf 113643749955257345633878072) (lf 9224480049914646020200) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7896161310237346398232)) (node (node (lf 855780697969049742) (lf 1126008767151816774) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8117540287063797563540) (lf 1126029659147812972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440913) (lf 7822320294045380313118))) (node (node (node (lf 13490266249) (lf 9150485876150976970798) (lf 13490266249) (lf 13490266249)) (node (lf 12685107381) (lf 1062964969908043784) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 1125990077131866148) (lf 17114587355) (lf 17114587355)) (lf 3260771)) (node (node (lf 102265185861787) (lf 9372081006510169096264) (lf 102265185861787) (lf 102265185861787)) (node (lf 14430052551) (lf 9933275150) (lf 14430052551) (lf 14430052551)) (node (lf 8523472943) (lf 7453376411968333201450) (lf 8523472943) (lf 8523472943)) (lf 8855220860888101011472)) (node (node (lf 8560118005452542083208) (lf 17248370730) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858267791) (lf 129752708055148) (lf 114912858267791) (lf 114912858267791)) (lf 139654890217658) (lf 7379454319987958022172)) (node (node (lf 16174686353) (lf 76974940848136) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 107763145932836) (lf 1777753) (lf 1777753)) (lf 3522847) (lf 6715398561528040243240))) (node (node (node (lf 112710479126669) (lf 9372062977818008420398) (lf 112710479126669) (lf 112710479126669)) (node (lf 8523341871) (lf 765693309909024780) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 1044942876025094212) (lf 1810649) (lf 1810649)) (lf 3178869)) (node (node (lf 122608365592719) (lf 9372026969911710318676) (lf 122608365592719) (lf 122608365592719)) (node (lf 128107668906181) (lf 14094024718) (lf 128107668906181) (lf 128107668906181)) (node (lf 958579) (lf 8707755023276515573828) (lf 958579) (lf 958579)) (lf 9298113855443775946768)) (node (node (lf 59926403915789) (lf 141298385502246) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 891806194640404522) (lf 5436416017) (lf 5436416017)) (lf 9445872510601273245884) (lf 9297978754052024352796)) (node (node (lf 134702591025317) (lf 909808497716707336) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 137450094542886) (lf 16711884953) (lf 16711884953)) (lf 3162411) (lf 9297978760649094119464))) (node (node (node (lf 113261375783055) (lf 9371873831031705026614) (lf 113261375783055) (lf 113261375783055)) (node (lf 1564861) (lf 127552744914956) (lf 1564861) (lf 1564861)) (node (lf 66528037642313) (lf 1126035157108605046) (lf 66528037642313) (lf 66528037642313)) (lf 3416479)) (node (node (lf 160531650773029) (lf 1157533965012746248) (lf 160531650773029) (lf 160531650773029)) (node (lf 14631420107) (lf 945864782928986126) (lf 14631420107) (lf 14631420107)) (node (lf 1135043461982617780) (lf 9003056051943247773766) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371702677753190219800)) (node (node (lf 8707709974640019669132) (lf 1157562554328760358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14631469267) (lf 1062958373643583558) (lf 14631469267) (lf 14631469267)) (lf 3187075) (lf 8855401011470265925660)) (node (node (lf 1107989974287311014) (lf 134149546344456) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003407790235) (lf 135253084520516) (lf 138003407790235) (lf 138003407790235)) (lf 3195205) (lf 7896161319033439420456)))) (node (node (node (node (lf 1351829) (lf 9150404811357684154414) (lf 1351829) (lf 1351829)) (node (lf 138001528610971) (lf 9076563770976462258184) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353181) (lf 134156257230956) (lf 16980353181) (lf 16980353181)) (lf 3424599)) (node (node (lf 117110136348821) (lf 8855365006862502707272) (lf 117110136348821) (lf 117110136348821)) (node (lf 117111747322053) (lf 945863683283124236) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104396091597) (lf 945863685027954726) (lf 139104396091597) (lf 139104396091597)) (lf 7895909104260166680592)) (node (node (lf 22542605918217) (lf 1319060) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 1720468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905641107641) (lf 8855401009271242670104)) (node (node (lf 7583703087) (lf 141302815146088) (lf 7583703087) (lf 7583703087)) (node (lf 12618104422856315822150) (lf 11007115300) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3408153) (lf 7896134291938117009438))) (node (node (node (lf 900812294652559497) (lf 9150512897748741242926) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685058221) (lf 9224470989938833129480) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1044926383350677542) (lf 14967038111) (lf 14967038111)) (lf 3211625)) (node (node (lf 119859250970779) (lf 9372081008709192351820) (lf 119859250970779) (lf 119859250970779)) (node (lf 57729259987013) (lf 891794099609845774) (lf 57729259987013) (lf 57729259987013)) (node (lf 201219084238894) (lf 9002902914162754109482) (lf 201219084238894) (lf 201219084238894)) (lf 7600959357463881646096)) (node (node (lf 163830319906859) (lf 17248632906) (lf 163830319906859) (lf 163830319906859)) (node (lf 122609439662223) (lf 747687708029403172) (lf 122609439662223) (lf 122609439662223)) (lf 2072701) (lf 9297915703657241051164)) (node (node (lf 483381) (lf 7305541231908302716936) (lf 483381) (lf 483381)) (node (lf 5973401625) (lf 127554355527716) (lf 5973401625) (lf 5973401625)) (lf 3309861) (lf 7600842277067709333544))) (node (node (node (lf 13758734477) (lf 9371864822732938641460) (lf 13758734477) (lf 13758734477)) (node (lf 12819325103) (lf 115458654175244) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 1126007669317910596) (lf 2105561) (lf 2105561)) (lf 3424633)) (node (node (lf 270367) (lf 9372081014206750490710) (lf 270367) (lf 270367)) (node (lf 8560262142083443769480) (lf 137448483930126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2007157) (lf 9076707919149887209540) (lf 2007157) (lf 2007157)) (lf 9372080975723843518480)) (node (node (lf 95119232770189) (lf 141302814687336) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948559) (lf 1062942980480794666) (lf 16174948559) (lf 16174948559)) (lf 140204578889919) (lf 7896107269240841109532)) (node (node (lf 846777897163456660) (lf 1107966881321369608) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 138003542139091) (lf 14094254122) (lf 138003542139091) (lf 138003542139091)) (lf 3326251) (lf 9150422822457658785832))) (node (node (node (lf 82209907429036952849072140) (lf 9371909859828724056118) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548473) (lf 747682209934393356) (lf 1548473) (lf 1548473)) (node (lf 1621357445551554600) (lf 7453376408669798318116) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359103)) (node (node (lf 99517413531813) (lf 1157560353292206088) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 8560199055398266290190) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528440148023) (lf 1044950575827714122) (lf 66528440148023) (lf 66528440148023)) (lf 8855220865286147522584)) (node (node (lf 3154468903) (lf 1157533969039278148) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262711230532) (lf 1044946174157324362) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3416479) (lf 9372080982320913285148)) (node (node (lf 3825639449) (lf 747682209665957896) (lf 3825639449) (lf 3825639449)) (node (lf 9224362949183415074970) (lf 135253218738246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162439) (lf 9150548923247225389096)))) (node (node (node (node (lf 22541666230281) (lf 8043618181331607306286) (lf 22541666230281) (lf 22541666230281)) (node (lf 1126004373065261210) (lf 9224254817156718952456) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054863) (lf 137455463252086) (lf 6376054863) (lf 6376054863)) (lf 3375457)) (node (node (lf 10330573028833030774792) (lf 8855392028460266979400) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1630279) (lf 9224263826554996965388) (lf 1630279) (lf 1630279)) (node (lf 138554573168844) (lf 9224480013630762303526) (lf 138554573168844) (lf 138554573168844)) (lf 6198817656675055681552)) (node (node (lf 89464347826477860678582280) (lf 17248698516) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 16509993078) (lf 1695823) (lf 1695823)) (lf 69827377979483) (lf 9372080980121890029592)) (node (node (lf 7583703057) (lf 1157559260223012968) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068499) (lf 13288816710) (lf 135804653068499) (lf 135804653068499)) (lf 3522841) (lf 9371873817837565493278))) (node (node (node (lf 42334217707533) (lf 9298113871936450363438) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091053) (lf 6272532573176966791180) (lf 16980091053) (lf 16980091053)) (node (lf 761937) (lf 1125991176643493926) (lf 761937) (lf 761937)) (lf 3211631)) (node (node (lf 86322065875085) (lf 9371909873022863589454) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745221) (lf 1107966881724022798) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057856721) (lf 9224281857446180896810) (lf 132507057856721) (lf 132507057856721)) (lf 9298059812248247402512)) (node (node (lf 102266259734699) (lf 2105554) (lf 102266259734699) (lf 102266259734699)) (node (lf 999912930287337614) (lf 1044925283436396580) (lf 999912930287337614) (lf 999912930287337614)) (lf 114852675792886373586534460) (lf 7822203199355556839452)) (node (node (lf 942135) (lf 78074452492296) (lf 942135) (lf 942135)) (node (lf 8120901705) (lf 107763280150566) (lf 8120901705) (lf 8120901705)) (lf 3227943) (lf 8855220874082240544808))) (node (node (node (lf 25840603766799) (lf 8855274924974350483510) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226783) (lf 1125981280099319820) (lf 12819226783) (lf 12819226783)) (node (lf 2023657) (lf 1107994370320023622) (lf 2023657) (lf 2023657)) (lf 3539321)) (node (node (lf 1319071) (lf 9372081032898448162936) (lf 1319071) (lf 1319071)) (node (lf 181424653697099) (lf 7231889366900686536718) (lf 181424653697099) (lf 181424653697099)) (node (lf 66528305913909) (lf 9224434994127162933316) (lf 66528305913909) (lf 66528305913909)) (lf 9371648634557661675544)) (node (node (lf 130303739125901) (lf 1157552658589745188) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432081) (lf 909834886801080388) (lf 14027432081) (lf 14027432081)) (lf 2105473) (lf 9371864809538799108124)) (node (node (lf 9002857885867424645268) (lf 91268592222216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138003676356819) (lf 135251339690026) (lf 138003676356819) (lf 138003676356819)) (lf 3424567) (lf 9371846801737359360040))) (node (node (node (lf 114908697059465) (lf 9372080996614564446262) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515697) (lf 1107970180124688396) (lf 1515697) (lf 1515697)) (node (lf 16712016041) (lf 9002902910864219226148) (lf 16712016041) (lf 16712016041)) (lf 3506559)) (node (node (lf 98967590600869) (lf 1157559254048997388) (lf 98967590600869) (lf 98967590600869)) (node (lf 121509793849541) (lf 1108000966584483854) (lf 121509793849541) (lf 121509793849541)) (node (lf 13798732086116386258998) (lf 9076897073632771997770) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 7822320290746845429784)) (node (node (lf 97318524510375) (lf 1157560357318737988) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510330785989) (lf 1126010967450140746) (lf 121510330785989) (lf 121510330785989)) (lf 3547567) (lf 7379481342685233922078)) (node (node (lf 8120639513) (lf 1107970179856252936) (lf 8120639513) (lf 8120639513)) (node (lf 6241820749) (lf 129755928952906) (lf 6241820749) (lf 6241820749)) (lf 3342663) (lf 9298239969427482083368)))) (node (node (node (node (lf 1188989886728896521) (lf 9371783754641110941742) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8389107765) (lf 945866981549621256) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 1044925283839049764) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 9298122893429356281928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 179226167279687) (lf 1108000966450266124) (lf 179226167279687) (lf 179226167279687)) (node (lf 1135039063399170220) (lf 8707746001783609655338) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7895963147455695224848)) (node (node (lf 128104447385737) (lf 1319066) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 93468824338474) (lf 43435743043599) (lf 43435743043599)) (lf 13946306040905085960250) (lf 8855148809891132719132)) (node (node (lf 11879686313) (lf 1157560360003092588) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568621101266) (lf 16510042230) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3522845) (lf 9298122870339612098590))) (node (node (node (lf 10537279629) (lf 9371909855430677545006) (lf 10537279629) (lf 10537279629)) (node (lf 4228309039) (lf 9002650696090946486284) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 1062942980883447850) (lf 1827037) (lf 1827037)) (lf 3441009)) (node (node (lf 1288081172622204942) (lf 9372081009808703979598) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 110514274869385) (lf 93468018163726) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011597586608) (lf 9003074050948594499626) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 9150512881256066826256)) (node (node (lf 1417261) (lf 17248977012) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 882796796362391590) (lf 5436465169) (lf 5436465169)) (lf 139104664527037) (lf 7379517370382741323804)) (node (node (lf 3825639461) (lf 84672328564744) (lf 3825639461) (lf 3825639461)) (node (lf 16711885015) (lf 127554489745446) (lf 16711885015) (lf 16711885015)) (lf 3424553) (lf 7379517376979811090472))) (node (node (node (lf 1216014783430770703) (lf 9371864823832450269238) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 466993) (lf 93467883945996) (lf 466993) (lf 466993)) (node (lf 2023591) (lf 1108015261040951404) (lf 2023591) (lf 2023591)) (lf 3244411)) (node (node (lf 1351717) (lf 141303619682337) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 9076563774274997141518) (lf 119860593524939) (lf 119860593524939)) (node (lf 138555110105268) (lf 9076707920249398837318) (lf 138555110105268) (lf 138555110105268)) (lf 8855148807692109463576)) (node (node (lf 130304812884109) (lf 1157552658723962918) (lf 130304812884109) (lf 130304812884109)) (node (lf 8855378520966094717072) (lf 1126007668915257412) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2105599) (lf 9298086840443081441308)) (node (node (lf 104465954168998) (lf 111059801817096) (lf 104465954168998) (lf 104465954168998)) (node (lf 138003676356763) (lf 14094467140) (lf 138003676356763) (lf 138003676356763)) (lf 3506497) (lf 8855364989270316662824))) (node (node (node (lf 7674638256168252850312) (lf 8855364999165921312826) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105505) (lf 7231889365801174908940) (lf 2105505) (lf 2105505)) (node (lf 1941613) (lf 1062964971787092004) (lf 1941613) (lf 1941613)) (lf 7379382255796850196496)) (node (node (lf 161631833489447) (lf 1157515273717448718) (lf 161631833489447) (lf 161631833489447)) (node (lf 121509793849485) (lf 9224480000436622770190) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144050661371592886) (lf 1126029663308562540) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371864807339775852568)) (node (node (lf 105015105904783) (lf 1157554859894734918) (lf 105015105904783) (lf 105015105904783)) (node (lf 117112149942421) (lf 137453047545978) (lf 117112149942421) (lf 117112149942421)) (lf 3293453) (lf 7600878300367170224158)) (node (node (lf 16711622809) (lf 9224110701968642834440) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 15570976872) (lf 14832853205) (lf 14832853205)) (lf 3162443) (lf 9371765739143089799212))))))
set_option maxRecDepth 524288 in
private def p20409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15942b0844f0896125c041808507660edc1dc886d10ba1bcc1478385070e022426f40858ac2157c2b1887510ee0e2404284d309aa21b44258089011e1bcc3a480d307fa08942ba856f0b3602c22bac55f0ac621d40fb80d30b1e024a042cd9f08fe157c2b188750aca21cc2b088770aae114413f827d010a1d2406883fd044a164c29b825f03ea07dc332866b0f921bcc2b785750c7a167425a80b5068a0d24018885d0d5a00b40404085871215942b084970932367c23f855f0ac621d443985570f9e141c326864f0caa15bc2b885750cca18fc2ca80850de6034c04b8015122a1ab4437c197069212d2042c5610abe21dc2ab8087010a21b442583f9043e14da3e7c1f703e21bcc042884a8713020c2b28561092e12642af844b04fe09d41c487cf0e92014405e47cf9b3e11fc2af856310ea1594439856110ee155c227827f04f20ff411285370b26199412f81f503ee15bc3e486f30c7a027c25a802d068a21721c4c55f0ac621d42b08877089e112c26784d3071221b22c9c22507fa141c29b864d0877199c33242879a3604c2041c55f0ac621d404187c903ea15942b084970932367c43b8557089e09fc13c87cf10da0a1c4bc886f0a0e1354425843b0b26245435680170de6022404f491588a209fc13e89148b272384474837f1a9910ee2af856510e606542b1887503ea367c23f8557002a04642df85c10ae215cc31f8593096a10ec1a28349012e217435680290de521be2ab85610abe21dc2b188751b3e020c3e481f50f9e0a1c436856510e6065424b847f08a2113c21c83ad076e12d4437885d0c7e0a3c2b885bf054e046400a82cc92f3157c2b28873032a158c43a81f50ac2125c24c8d9f08fe155c228827f04fa193c32985710ae618fc2e084b502320d2400a86ad122b012404047cf89a60ecc1fc850706da360c3264287810615942b0849705d2126409f8d9f0abe158c43a887710da0a1c48c838106fe265c4b884d50acf367414642878abe21b42b1887505d2158443b856508ae11f4156828f050e06f426a84df1b26268a143c287122a34fc6c9897512f21f3c31085670b5203aa143c2871b3b17b46bacd6701d5020e2b285610932158c13c82750106137c69f80ef039d16c66b480fe88f316bc0e8c6150bd5020e2af84790aca158424c827901060742072c95712e203942d88d750519020e2af856310ea21741db85650ac2125c24c8d9f08fe21dc2ab84d5043e07c4283864d0ade199429b83fd0e920144041447988f2157c2b285610932125c6ce8d9f0ac621d443b8279132e13540e8c1d1109536762b1856108a2113c26e828f08f236726cfc55f0aca21cc2b1887508ce217423487c908ca1144227827d04f2367c0948461059d367e2af856310ea159443984690f92119c013885c8b2f15dc2cb4d9d8596158c2b0827d04f2137c2308d9b81de048a6ccc4d51239268e4d08975134613241448d9788aa17944a8c65b0c41237e227827f04f2026a041c951123a157c2b288730ac221dc46f855704fa09d4041874907fa0894058859d0aea19ac29b847f09061ffc3d3c00f02d1020e2af80b701061bcc2af845104fe09f413c8003001e23b404086ad002e1e9c3e4496b92d605bc4b04989863a26226cac451089e003400082d09b2715842af852507ca24826b5c5bb1ad60a7a6c8c5650ac2125a6c7c55f0862114a6c6c19f01de0482065c26d088a032a2e9c43d0a9619bc30b41c58ba607126c5c36507d11b6602d80590db1362636d80570dd1361e16e83108eef361c02d80590eed361e3c2805710411e9e090845b0255091e3e482470f4d361606c840d00a202ea6c1c6670c1119be338866e9b03067c11780ef02c135fe06d8d57089e0a020e8c0ef045e07426bec22f033e0a026bdc2d71a6f34dc0984d5781b602722c1c4551aae03f202fc05f0b6e19242c14d7986fe0d9a691c6490cbd184621e86110ce2185a306c6710c1918ce32d8632905715942b0855f10922114240882a8f9f131422a47cd88a209fc13e804900f91f2e2b285630f9e1f2c23387cc8beb18542fa45698ad2348a6bbc16d026535a66a385b28b9f15942b18d688adb15b42e74d758ada17b26b9c2db1a6e04ca6b8c2db1a6334c414e4d6f8ada16ea6b6c5bb054235ae2b685f691df0abc1598977000e23ba438c5650ac611ac23688709ad311ac23688ca9a7734ec22a46038c92180a6b3c56d0b6135962b285611aa9358e0758d619a8e171a6aec5650ac23572431c4a70946218a6afc03711e935760a884989ab705bc0974d5988aa355e2da865d0c45355617c84969aa704440744d5182e604026a7c31d130535362b2856308a2113c22c82cd08f9352e227844b001e004c1c54d4986fa13726a3c65b0b5135162b1856104f209d426f8d3f039d15f632d857c9a8715ac16c4d419a2e180a69fc5630ac20e0426e4d3d89e2211a69dc6291a6a0b6a69cc5ff051134de2e68d358c2a18122b5c60508aa15ac3144d1582de343e68a8d0e9a670b6c1508d319a4a18022ffc5ff1a5f196c2f24d2d85d60a32695c14301d534a622a82a11a4f188c692c65d0be1348e2e581309a33115468c81329a4319242e54d1f8ad2347631284549a37115468cc5cb1a2f19243124d158202344e2e48d118cba16d2687c16f026534360b781009a1709f413c81030245) (ReplayFast.packedGroup 6 0xee42b986530a0d0b262af828f01e6213a147c5630ac206f426f828e857b352c454428f843e158c2af88ad0ac222bc26a828584f209b422d845712c626840f0822383b600b210fc2751b2209f42af8565115615844578995090620040b2821f132e14c44cd85610abe149c108894e843f15842b184df039a24620f8c4551a820b5a077c5630ac2137a044c5630abe22b42b088af04f209d426784d509a6213c45481d7011e02243ab86ff01a20ff411280b5077207dc04b80e58b36199c2c740b38ae61902043c8e711ca0abc474408580fe000403e408384fa09e4022c123000a04a2016c55f0aca21cc016885d068a158c43a84670ac221dc02287ff0906155c0c884b50c7e15c42c880870de607dc06983b7012501162af80e5050a1594439856310ea00b442e84670106158443b827904ea011426a884b010a217c2408995016602440eb40b38aca158c077847c810b157c2b18875010e1bcc0fb80d3005a21741db856510e602cc0f880490d5a065c04285870ae2164404a41f18166157c2b188750ac221dc02284d51096021c37981f70aca21cc016885d08ce0edc1a2808308a2112c13e8275062a05a414180df01de0af43e485fd032a04640e2c5770b8901162af856310ea021c37981f701ca1594439802d10ba119c1db83450106158443b855708a2112c4ce85070902194c42f85730bf202cc15e804505060c52059c55f010e1bcc016885d002a006448a86ac810f0a142af856510e6158c43a802d10ba119c1db80830ac221dc2ab827d04ea088c14788df0112021c4258749043e07c428380b30c9a05a42b780df03890a3e142855f0ac621d42b0887709aa0a3c425422381ca0a142af856510e6158c43a80830ac221dc227844b04fe09e43ff8483133a135442580890716001c04f40e5850a157c2b288730ac621d4016885d08ce0edc1a2856110ee155c227827f04f2133c26f80e50ffe06442418223096a18f431f856f0ae2199432785370a0e0ff40fb87490de6023c04d40e581ca158c2b08565005a137c22d847d099e0a14041855f04fa09e413a8d8d01de00540b480450de60a3e04488de808b00c42af856510e6158c43a802d10ba119c1db83450aae07dc283864f0ae202cc06985870e920114356819700e502ce018855f0aca21cc2b18875005a217423383b70ac221dc2ab859301661204356804910bd0396267828506d6157c2b288730ac621d4016885d08ce0edc041856110ee11442258995090612043ff885f051e0c54018804900a21ab43a480b303ea07c43e4884b01de0392147c2850706157c2b288730ac621d4016885d08ce2462142c55f0ac621d42b0887710da134c1428011075a2472142c5610abe21dc2b1887510da134c2b28873005a2174041845108960a1442f8315075a2674241804f0ffd0a16240828512e500b6041855f0ac621d42b288730ac221dc016885f09020a3c43684d309ba2672147c55f0aca21cc2b08877005a217c24082c9002a020c228827f04fa0a3c1b7808111ea1ab401a808d0e910dbe004828f8abe1594439856110ee00b442f84810106246a016c2c9002a1144227802d06de0a3c6a682d086df157c2b28873005a1f2416480150ac221dc227827906de120c3ff89150d5a005c1c4436f8ac2157c43b856310ea21b42698083075a2672016c02d01060dbc4ce845108960eb4147838506290eb62b1856109b90e16041802d0012246a1b7c0830abe158c43a856110ee1144227844b099e134c436828f0716002418a402d8106157c2b288730ac221dc228844b09061ffc016804f062902ce2b0855f10ee08941fe80d50ac621d42ab850701661932016c55f0ac221dc016856310ea155c141828f10da134c1d983f9070a1194283864d0ade18241b743858ac2157c43b828f10da158c43a84d30aca21cc164801509061ffc13e8279025603bc27384b3132d0b26041855f0ac621d42b288730ac221dc228844f04fa09e4164846508d21f241c288eb05a204ac24184810ffe217c077828f1096139c26a88ec870b157c2b288730ac621d41648469004e1f22164c0830abe1594439856110ee114422583ad090612043ff885f005a0b241c283150062012402886ad0e9203540cb83fd044a02142c280b38ade166c059402d8abe158c43a844f04f207dc01683899aae1bca164c55f0ac621d4436856110ee134c16484dd11d90b262af856310ea21b41d9856110ee134c2ab85070ca615cc2e0864f0ae2161c2b28873075a120442f84830ffe020c228844b04fa09d41c48085062a05a416480df132e046427380ef0f91021601880490d5a035404243ad8106157c2b188750aca21cc2b088770aae23ac4ca82c305920e242ba863f0ae2193c01683ad10da134c1d98506875b157c2b18875010623ac016899505860b244b9897f055a0dac3e783ad13470a7c4bcc28b11bb34bc2f7402d83ea07dc3e4802d0de51f3e04188eb132a0b0c164855f0aca21cc1c485750c7e15c4327859111ba158c43a856110ee155c227844b0a0e133c26a838b1096025404486f28aeb020c2af856510e6155c228844b088a12d41a0833d0692217c43386ad062a01d419a4389832a065c3e4802b0d590e1e22782791aad0e16041855f0aca21cc2b08877051e217c24088eb05922652042c34900e5020e2af856310ea)) (q (ReplayFast.packedGroup 6 0x1fc3678019013a1c5a079c9050ac2157c13e826d01e5039600780e481e7257c0b980f281cb15842af827f08a209f407286cf000a01fa072c00500160882039c55f0ac2114413e827f051e01fc36780e50022003c2278451059a15942b1836f00e611f2072c0e50abe1584228827d04fe0a3c03f86cf044323c4470806d11f10396004828f01c907d62c585e30bf9039604485610abe1144227800d00160b341c48483114d011e04485610abe09e413a891d03ae244c0e18854805300542b0855f0ac6235c047827f08a209f421c843706920d0436788af00fa00ac0148049008e00c43fe8717100a1dbc0fa822101c9127e04785610abe06540cb87fd00561b3a1c4c0890ac2157c2b188d7089e112c13c827503ae0e2c42a84d711910a3e001891081e7061c42440898ac2157c13c844f01121114136845708b2116c0f0887707460af2048c6cf051e1ff2044c55f0ac20e2442a80910ac6235c047827f08a2113c13e8279093e022404f82d10e2e229c23388e9003a1ff4079812a81130004044449f8b12024448b43898ac615841c4438790ee13fc15e436f811e15842af8451089e09f413c812b059e1ff41b788a6816b0ff405a84e10a6d0226048808881df15942b085bf004d02260778089070e158c2b0829309b902262b28561004e127c044891a870f1144225838706290af615e894081df024407740b187fa089429b80b109c319ac30f859c81eb114422782ab08b20b42077c4e101ea03ba270c27904ea15da012c02501011356228844b070e162418a44d3929208144aa43878aca158424c40398aca1584013849f011200e20b2c08f0ac6157c44484690fa100e62af827d04ea23d40b283870d2a00e43504387806a00dc39940bb8abe21f40d4884c8143257c0ed8998811f15942af844b04fe09d42ba856f0eda02f4001808f0aea02ec05088f6817715d42af85650ade1db413a844b04fe02f42b185610116023427040a18b82157c2b2845104fa09fc2ba80810d9a023c22582750ade1db405d80bd089e23b40368909070e1c5400c88a300220c34166832b05ce0284032408f84ea15d4225827f0abe15942b7876d017a158446a856311a6134c26a808e8b83157c2b2845104fa09fc2ba80810d9a17046c8844b0aea09d413f855f0aca15bc3b680bd04fa1e9a2e0c0270aea15942b0855f1006127c0448d5e8b7f127c04488f48b7b36440b4459b8bca0a322c9c27904da077c22f81e28adf164c2b7859b0abe15942b088d5044a0ff42d0c0d10161164e2af856501a2158c469858f0b261c541dc81f70125164e46f827d04f209d413680031afd039606980e48b13158c2b08d488b0b19442c84577839e03ba2bac5650abe158446a856311a609e413a800b0012073c42984d501de2472241c483130115ce2ee82648ae316443288586811f231c04788528a0f19c42ea44e78c3e1652241c8ed056225d21b7c46b06dd0e164be831d131503862b285630abe234c45e84a5108d02d611280b4810f0384043896f056625c21c1c5650abe0e0c2338384870715942af838311450a3e234828e88f305d430b43b78b22194430d43b38ae616221d6c5770c2505d633885a081cb025c07280b481c3021c15c80e0811315942b0855f011205d446a40918ac6158426f809109b9046613e827502d2022408c4389837a137a1c2c46d0ff10e0e23487d686df006c47442c98ac2157c2b188d70aca2354228844f05a2229c233801911d10af62b185610abe235c27788ce82eb121440241198ac2157c2b288d508a209fc13e8275010205a43678805006e121447a40898aca157c04440e1856225f2044c481090e200a039c27d04f205d2019c47901d1009e01381191b22157c2b088af0aca22ac2b1844b04fe09f413a80e100e605a4400848311ea23ac00180bd0eae00cc35c8023004a11f2039c0e1004e119408c8d910ac6157c4568561115e15944558557089e09fc13c80310002002404488eb11b2027c24186ff10020ee40fb80410a0e1ae432b8197069201cc2bb858a81c3157c13c8015004e09f408c80e10fb205d622d812081c3005408c8d910abe1584457856511561144227827f04fa09e413a817502d2020440086b90906005c4ac88f50dfe0384019809f109e022c3ab4175821a0054013800d1a99009e0ba81191b22009c13a827d001205a2147c01711d105d62b1855f115a1594455817502323644013827504fa05a413c80010255009e08c8d910abe158c4568561115e1594455827d04f22004241899508ce11a444587d9004e04aa08cc00b02310a16693845482eb1f6423489188233158c2af88ad0aca22ac08c84690fb203c42af8563115a1594455811908ce222c23487d902ea1ae46c88561115e112c13f82751002120c47a80330eae003c05e417588a209fc13e802b0101046608c855f0ac622b42b088af02ea134c15e421f8a4e08444904175843e0a1408cc21f08b6157c147884f01be158c4568565099e073416487d908fa07d42af8561115e09d4225827f017a1d5c11283fd01a2113c13c836f0d72046400a8017013e1bfa08cc5650abe22ac1a481950ac222bc2ab827d04da04642de85bf0ade15c433285870bba14dc038826500aa05d40c3882a86df15942af88ab032a158c456855708a209fc13e8081002a00a408c86ff0b82) (q (ReplayFast.packedGroup 6 0x115c1c385650ac6009c102881b103211a404187a8804f157c2b1821909fe0284014827504da085413e8183128a115c1c385650ac2113c2228205004e128c443851711060f8c1ce43878ac2157c0728205103e207428b881707c6263a10cc0a104ea09b410a827d0306251429a8205070e170a0b2c3e309c100a64aa84d3099a3464014845f12aa13342698461090209d41368219014213bc24f85d5020e05942a4895289df11942b285630ac2157c228844f1306152404788890966119c2e5897e893f171415f84650aca1584228844f09de152425188870a2e220c47782dd10f2125c165899f050614c424f44ef88ca158c2af8451089e023c44484b308ce21f422a82cb0c46359432e899f0be213bc14d45cb90fa172c24b45d58aca00b425188568053120413e826d0306119413a82190aca158c13c84d30052206c40c8469008a1ea2013c4650ac6157c228844f011e222401384b308ce25ac43e85cb85f20b2a2e2c2bf0aca157c43f84a311010096155804300491206240856f88b6253a240c48108ae253a240c27d04da060c13a82190142134c4aa856f070e00a60b78946804f023c01485650ac2125c013848112d50e1e136827903c215942b0855f103e207440c88070a2e205c16e8497102612041c3456f8abe170c2b78549057e22022e1c5650abe205440f84a11031170631384548b4f15942b185a710e22164234885a8b7f076c4a045a78aca158c3e187c508ce1efa2cecd5901fd028649380a1125d161e227844504f209b41d183ad83ce0462050c451088a028422e8331075a161a2c8c5610abe20cc41885190a2e35ca2c3c27d04da117c0c18451088a1174198845704ea08541dc85870b2215d418e892a8b2311442228331070a081440a43ad88ae117c22e85650ac6039404183b9057e0eb425187df117211b444744eb8fbe1f8423387d28713158c2af83830ff503860b789668143028422d82c909d60e2407081050b2116562a484ae8b2309d41368215128a24e42c5c549040a0592070c2c908c2116c2af844f088a0e8c08c81070772161c2a4883301c20e122c3c99b131215d208cc5630abe04622bac5650ac620bc4168467104113ae230845b0ac6157c4a2838907720afc2a488bd011e2254233893881c30e0c070438988c225146a78388875b158c2af838311790e2613a826d042a133410283ad0712267a050c5630abe113c222827d04f209b40c180a108b20e8c0f385351282046608c857509da13ac40645758abe158c08c802d09de20fa29ac16f1249028613e826d030614d42ba80a10aca157c13c827504da08540f08205103e206440384a109660eb41c340a19332152405045778cba18da050c27904da0784050802c8aeb14d42b2856101ca15bc26482bf0a92023c259845512d618a424b861505d2181416b456f82de25922abcd6d020114d64b3816f134a121c4b3450588ce1fba270c44f088a0e8c1b4449f934226442c48976890f076c26584839ab2040223cc62b08a910e63118454886f23443fb846d11410ee6228844f05960ede00382ce875b15942b0849709320ba409f8d7a871315942b084550c52189430a86490c0a172c16b8131090e1214443438792c2076c4cf436f89421a9c02c8778868305c409742cd82e204ca164c451088a118419842c3855e0a2215fc4a7094a023a15ec4551a4e0a72147c821112a128c447409781a207cc04b4221811a08d405e41f78aba065423584b483af109c2aa4119901e34f441d410386a6100422940bd81b202f2079c2250a6903be21a825b08ae155204ec3bd08560d342294089887a11e4061407381820f2c1d685a6806f0e041b3402b887a0edc04940298052000c01480730112247400283888053157c2b0845104fa09fc01580810d9e03542b188d7089e09e404e871703ee0ee401486510b2200dc4538019012d00de2af856108a209f413f802b01021b3c0398279089e027438b82c908b20b32014c55f0ac2114413e827f005602043678073059211940478349032e035401480550aae112c2c3863f00e221bc00b847f0ffa0c54457803701e20462015c0730016002401540e582de257a01bc55f0ac222bc402803701dd01ce04485610abe158c46b827f08a2113c13e827904ea001c0068013002202040eb809f0d9e215438b891d11c2135c00c8073119102466b580fe80e70a44453404782fa04f2014c8fb00e609fc2278279044200a4161809d0ac2157c38b855f0ac2114413e827f00e6088401482c300fe1b3c222827904da03343d2805700b2212445f82a308ae0af44718877002e079c08187fc805702241c4891c80530394023822101ca01cc2b0855f0ac6235c047827f088a09f413c826d005211a43fe812b00561b3c06687a500ae016442488bf1a160a8c1c34029844215842af827f089e09e4014871700060272014c5610abe158c46b83b90122005401480f2812303942b0855f0ac6235c047827f08a209f413c807f02560242079c5610abe158c46b81f70112265c072895711b60ab4039808f0aae23a404b849f057e16544b8861f0caa170c3218505096a130c079845501f218a431081170c2a196c2f585a90512121407342218442023c2b0855f0ac6235c4538467051e23a40018918851f116403942218ac2157c453827f08a2113c13e8279002a) (ReplayFast.packedGroup 6 0xe8c01442c984fe009402a8937011e11842228451066a038407a84ef01960b8c2b2813901761f3402d805d0d361a64235869682cb118422d83b8811f009402a827d04da061c04740e18aca0b24070846d08d2223a070c5650ac622e42358890811f24dc01280550aca158c2af827f02720e1c070845908ba25944cc817301760a942408321131a0b8c27787cd01960dbc04740e1870e009402a8451088a038427f896508ae0cd40b2848112bd13fe0708387126e009402a85650ac615842af8451088a364c490833509de03d441984811062127c22b847d130626944c682ad0a2e35c224fc02501ea24dc6c985630abe118c4be899b1316145c16d86010cba17c42da82a11aa20e340ec84fe875b0ee405d894e81c30e1c49b802508a2113c28f895d12ca115c0b280e1055a0b2c14e85890be2258c32e8623098e11521cdc11301fd0e1e49b839b075a127c6c98386893f13a424f438788b2046415380bb070e266a29ac0f509df0f8c17344379012158c2af883309da20ba1d6c39b09d2161a1cdc0250aca158c1cd845908fa0ab428f895d02ca0a742658284873713a409e802509de147c1cd84370422251a1cdc2a5075a0e6a28fc1730049141649b85610abe0f8429244ef89d2118a275c63b0c95138631d8660893f09e413681e6890315942b187af105e11a4416408f811e211c23487bc886f158c2af82bf02e6257c4b289670a92023c45e84690fc9048e0788122875b09e4136895f12ca086427881e10b4d0e7e1d689988737009402a846104da09f40c3845d08b209e415282a90052257c4cc817307590e1613c8275039e15942b18561117222ec6cc885086630c8c4be40bb8ac602ea070c05504da09f40c3844508a20cd42b2856312be059414782190592128c07042c98aca158c27541658646257205dc0bb02ca1ee423387aa81cb05cc0b8895a8053158c01480e484470a8410fcd250b91053e0a1813081eb0c84191897a8053158c11185cf0a0900962b0855f004a03d4293821111fa157c2b080f50a4a00a4230802504fe114413e817d0272087c1f082c90662019c002814f0101087e01280f50abe15842938211129903d6014845f004a09e413a826d01ea05f409c813d042e24dc0f1845f08c2113c222810b01e20e8c013833081eb00a422f845b004a15942b18561121a241448584cd0a92023c25989070932357409f88ff010606f40e184df12110106020816881cb088c44e84690fa9020e075802d88aa25442d44029804a15842af821f0052117422c8083005a0e241b280f504da09e40f080e481eb113c22582a5052203d4002800307090e2622e826d04f2078422c82a701cb10dc072402d88ba26440168549132500b622e826d04f2078421b802c870f1524016821903b6257a014c0250ac2157c10f8028866315942b0827f08a2112c222827d04ea0cc40338041010205a4003830d092d0a3e2b2855f051d0e0e3248638814313242a480a0835334442f341358992152428f40ed9b2e0a32070c46d1171028628f8d1f0cbd00a6012839b0142158c2af844f088a00a2050c92b08ae158c2af892101060ee42c984ff128a03940508924817715942b180ba81430e341dc80830aca1584266893904320e0c07680a1026a126449e84b308aa0e1c31185310cba24fc2f88d450b120a7c0028086814315942b181a907c6028407041a988a21114198892f063a15d2076c083077224e410c813b073e0e2409f81a9094212cc150893d0bde357432d89230b52044407643838aca114422282bf070603ec25183e306621f7a1cfc56301060ee43e5838908d611a443d439b84da09e40f08437005a25042a48944870b35141c540e58b4e24e2012c92704da039422e855f0ac2009429385250ac6113c222827504260f94014c5930051088e2b282228307262c1c28d7281cb0394230845b0abe158401285250a4e15942b18451089e111413a826d04260f9c05283e506620e6c48183b900d6164c0828991131e169c10c84f109da232c25088b481cb157c2b080250a4a149c1cf848108b209f4136818304f209d40f08213014a01ac04182a5055210dc2d380e502322662240c55f0ac2149c292827d04da060c2b28451088a09e413a81e104260f9c1988437005a218c2c388091a9e263221bc5bf12490e7e0128d93120500960128926871308642b28563070e14643e5888508da21e21c3c5650ac6158421b43838aca158407d84a30fee145c3fa42238fda173c44d42198ac6157c0478383071211ac45240a182ca0284420416588d211ac41340e18ac2157c3de87bb0a2e1ed205dc8410f6e0286236882480530e7427f402787c60da2012c029014209fc228844f088a09f413c826d004e118422e818303c202ec070832b05ce0b8c03383e3073e0092070c26d04f20784480890b0a92088a05dc45d08c2113c222890d01c22694195811905ce0f8c1cf402784da09e4013845f03c60284014827504da0854013821908be116c05d816512720e1c082858b13210e1e2278445073604644c840bb814200a413a826d042a009c10c845f08b605ac0b2810b127202ec2a489908177116c2b2856108a2113c13e8275011e00b4259893d092e126417c8301059605846c0811d010e02ea10cc45f02ca264a013c593014200a413a826d042a09f40c189450432)))) (q (q (ReplayFast.packedGroup 6 0x16461c6836b06c5162e1f283688b130c5c150456185d615822c3c0c900d516061178199050115fe15889f4820b0ae4082457b828a12f229dc53b0c0d121616b8485095915e616d83c906d215d61c685328ae710b40f042558a56149c12a81d68adf14b4292822d042915a616d83c906cd15961bc836683d315a42d641e583d209a40f245639a3a09fc30181d10ac30b6420ac3c906ce0dac1464073882a01ca2afc3e506cd02161c680848aab0f3c1eb84528aa714ac10a826703c1152e1bb83668a8f0df41b24545863a07c20f1c26b04ee078a2a1c5f5053d1506259846e8a7715b409745379a3a34846ad4535821e039a299c31d05410a6e18e829a8a3f344c097451982da040228bc285053d144e17581f08a23070c07545058bfe0b5a27fc10f0b0513b60b6812e89b70acc14f44d5857227ca269c50309b5103e105840e89830bbc0f8440f841e0a0211cc40f047202f225fc2ef097b01b401d44b58286120224fc1bd09c5120608a80e6831f063c2b9446d8a7614aa234cd3905ad119e2f482d10919115605b80ac88a30bbc16b444f863e0a82039c0cf00e502d606880b481df157c07740b181a202c2225c6d91b11025e1da809681e7156c079444583f635f221ec5590a9501be06a806e886f157425a409381a6024a04ac0d301290ee62ad8536875b156c299439f8bc6167a1c4c61f0bf50e1e30f85a4870b176c2e8436f8bb616021a2c6150afd0cde30a857a8667194430743318ca2175a168c6490c69088632e82208593197431742bf8cba15e2152c65b0c8d0a3e32d862c84ff18a422a427d8c3a10f213cc61b087909d630c843c84cb185c21e424b8bbe0992110c5d9049502fe06780be8183033c060407181aa01c2061c0cf018507de1a281f68097012c11041d78abe075a040c0dd010101ee06e807a8173036405c407d81ba01f2066c0d70199032606b80c884db159426042198aca12fa06dc5650979027e06d809e8133036c04c409b81b6026a10ac5610a8d07862af8554830b158c28941838ac614420c0c55f0aa505962b08544824715842a141218ac2150208fc2351b09047613285e30bc1046608880fe8213115468b8638820f0cdc2218332820b0bac14440f5853a039669285aa81c300b407340cb8c42115205dc17d00d5023e2668087864634a203fc56b05b60f2403f8368810b0f241b4407f871a34a2011c12b0046018a02fc5ef0cb6166a02bc2af008b25e414e403991ba0a22014c05f0201009613e82790052009422c8461008900960148937004a0154228844500fe116c0828335011e13bc0b280f5007204740098087051d00e62228451004a015403f83350052041c0828937011e13bc07a845f00ae086405d8437010a116c225827d04f209d46a2812b000e000c000830d070a058405e84a3007102ee4b681710231023e13a826d00ae086410a844508a2009402a807f066a00a408284d30b8a170a02bc44508a2009402a807f066a00a4082845b126e112c13e827904ea04e409e805709de03c4095800700020c342de4057888a1144012805500fe0cd401481050aca158c13f827504da032c2b782170a0a03d40b280850aea015c047407f926e009402a8451088a09f413a826d00fe060410c8215066a039405d85610abe205441988310a32251203fc937004a01542288445066a01fc05dc0f509de248203fc02500aa09b413e8187027a11142288335126e09fc084892109de084405d80cd00fd02ee22b802500aa09b413e8187005204342b0855f01c225944c689a5106620c407e85170b760b6c2ed860680ff0094136827908ae078402a827d030e00a42b285630abe09fc22884370242047c03f80ba824309b413c845703c2009402a827d030e10dc01485650ac6157c0908123017702ec04784ed10c5048e01180288213009402a826d04fa061c09c802904f2048a02bc10900ae1abc23386bc82131e44233878481c305cc4b240bb8f2e015c361408f8f26015c35f4029811e11842228451004a015419a845b005215842af81650176149c292850504060f2407a80e112d205c40c140bb811e059413e802904da009402a818508c21114228833508be116c2af810901760cc44cc899b0a9220ca084c08f08b600a4012810902e225a2084c08f02ca11842228451004a015419a82bf01c1023e014802500aa09f413c826d0302023c10c810908b211741c480e5073d086649b85610abe09d413685270a4a0f941094109804a0394222845100aa0cd413e826d030224dc2b0855f04f209d410a810909de03d44198831102a086428c8457134a078421b410984ea09b410a802501ca11142288055066a09f40c084d30212205210cc49f12bd04664c689a50b2225b2084c0250646252a047c08f08ca09f41368029004a01540c0893708a2113c22582750212117407280bb054a0a9c24083651b2a0a4419082d1131a000c00282e30716058426a4109926e09f41368029004a01540c08451088a042419a80e50a6a1202084c46504fa09b4014802500aa060407283ac811f09f41368029004a01540c0827909d2078404780e501760a9c08c408f89d21194231408584fe114413e80848053023c22d8939011e11842228451004a015419a845f0052260c191816501c100a6047816508c2111422f844f04320b2408485a709e2) (ReplayFast.packedGroup 6 0x108c10e481b85da0b6240cc359092d205e0a380ea84af066412b464b821e14d432580fc886710cc19a455982de120a045c45d19010136026808b017910862ac8420816b156c05a4257815e095c0c34815816e029a114c2290425204e29c8524901f14e424e480d82d6042a3e7c53902ae1272399c2af0e6617d40e887ce90130dac27245098a121372399c5af0b721cca403cd6f0e6518a629c86710a4e18a413581d68feb096c0f042c18a721fd433842ab85820aaa402c53909c9200e0ed8d5090030bb432dc1410cb511c60de847109c51ffe2658bc487830f040734633827e05ac32244d38386134a246c1bd091912263198488893f140424f43f18b8213ac1f847fb8a12138a3fac5250cd7094c0f0440b88160c52305c4e509ba15060fe861c8613132c2668b8c85a30bc40a382d0860b0c1418443798cd615021b1c21d088a0de41b1439f873e182a197c7df01d50c9e197832704391afe1f386be8fdf0c8469d47e187ce0b92399c1110e651f7e1a285ae8faf051c6ba465f88660322322c1110cbe177a2cbc7d7019508d611a813a838b165c3364117822e071432247d983862d423ebcd2f05851f4e26384cd1a051f461f382e684fb0ac413e448d8a5e1232257c2e9095e0a723e7c29d0c2a0b0a3e1c37306c511c628084708e67039c32585de8c8f04442a0427d84fa191a2f8c4cb099a321226bc11509ad122e158829c85a309fc68e80cb03a20b446a385f105110f063e1848a81330f0404c44ad895a1ccc2ef45f18be2122a3e6c2570191052e0a5813a86130c2410e47cb87760e2a3e4c44906691f16117822702751236075848d0f870b442d640b9814602e23dcc24d04351ede158829e817308ac05c47b58a4208b4091454585d615123d7c25701991ea6202840106c5057e0af815b04351e9e27783e30bd20d2c1b4842b06691e4e0b785de8f230ac414542d585d60b52350c6a105c91e16157829e8ef30ac44d1464b827e192a3abc423074518861f086210d43114c17343c387860d9226bc0e909ae11c2333c111038603a231cc36b06ca0e343504619855e170a269c205029d08261028130829f050c6b1814e80670ac4087803282a7054c1044421819e108213cc0d504f109de26184d2816b089405a417b85f2199a093c17b0c7102c62ad80b0824b049c13b812481e70ff4079409b83fe026a0c0c25303011026205861880971024025455785720a2a0e5c1cb01ed13de19181730aad077e135827703bd0fc626484f687df0fc421f83ee8e670e0c2db46ff8806048a379c0fb012a0774283858c8b1f360c2c743b987fa0ee236cc14101051b3e17480ec8d9b0e641b444f78a9213da361c4cd1a391afe18082e48d7b0df41b3457789963472255c57709551ae619081710a75085610a852a8d5b06640b4446d880211b2350c2af0a2d1a7e0d080808d370be4172469585ca0d2c17346718a7214aa335c2c90b55188e1a7826c82f305fc0bc821a88a70d2c22983690c460d9a333c61b084a0b92332c5390a56149c12c81d68a5b0834329852c8cc303ac6b481008bbb043c2ee85348cbf35a4073465d8a12137a32dcd3705b116662d080c102ea16621d2c009121d059e15c8503051618c4238416382c609c40b343a18ae201c21a1c3a508820e8213cc34307ee09e2318c1d10c61195e20181648cab05942724651881619420c0c4270a460602329c25904a604f2328c61902ca08b409d463d884618f2327c2ed051119360a8849c8c9705ac09c450585da1414146440d842214aa05ec40d0179192615c828886270d64136430f86261124187464785620a222cac3830b2918ae31584708c830f841b4463f827a08a409c463d877a040a0aac1550413082409d463b84a2033231cc10b049a04f231bc17d00c518d6174828c8c5f126424d82330816048a316c29d0c5717d43184629893a189e24c862586aa09b2311c3bb08560872310c3e105c9187e1288429014a0322020c1a1008118761df81848c370be41714619846e12540b2409f878e07fc04f409b878e026a2c0c003000202f22aac3e106cd114e200840506cd00960128580888b00942aa440f804a103a081c02502050276012809c85030094222421d804a114a10dc0250501075610d82670439074e0ea826f03a5036e13680db033a185e0a68138843f087c14e461585d212be18b82e28213042425741e983d203aa019c0330515174e19582e68843108412485d28c270f94054460f842204ea304c11301f918163b987dd00b21a7a2fec2051a3117ee264827e8bf30bb40f845bf8b2a132408444f3899216fc27945f188d6039a2f5cd591aa1024608780908bd30f8c17245e5862a0b922f1c32103e117861bf836486170c44006830a89e7152427942a5854a032a2efc11101f917766b480fc8bb7132c13f453b8a760b5a2ecc2af0579175e0a0812e8bab17d414e45d18386020a2e7c17301f9172e0ab81388b9305bc07e45c5887609d22e1cd97051516fe27585c08b7b084409e45bb863a34c416b45b586020b8a070c14101c100e6157803884fb237414e403980720a7212fc0d504fa09e41d9858500e2097c04a45a98966122c1688d1c890b0c840b88d1d1a42180c1c184848b4f01ac032819b833602022d2c31d05ad167e1b786068b3705bc2c14485890a04ba2c9c36b06c9)) (q (ReplayFast.packedGroup 6 0x203c0fe80d90c52204a06cc3550426004406c44b9901e201429c84dd093212e4113847303fa073c00987688efb1dfc3be8781109b105c19d855b0b891da6200835500160c341f38212897307f4409867104a6089c10d84b90c5313e40c28441058117ee1fd83f90ed1084e136826b01b6084a06cc40107ce03620c0c1810c5116a61f082de85df0bbc2d443418ada0d02257c2af095d175615985d50bf520be004800b039d173e2e78d130681207e2e487cd9a26356a3dec1db01fd163e29c8498897f01943e6806683df051c25f409383de0db42c780928ec30d1c13a43c78e861d842788764834f069c40f4247882e10643f241ff878e07fc0c2423f848e090c11f87bc8f0b1e1441786b08f0b006c00b86f68d93129c3644657966a070c5bd452188321f72124c5210cad08c6124843c809b08c4026439d888611341ce4601913a18022b9c1110b610a961ca8377043909de26182a504ed13f612984fd0ae5009e2af80270fc11b0e22b845d059d18ee18e8d328b270abc2c9878489cf0df4149829489030f8c029439b885e18ea17bc42307d907b60f680928593089c361424b884a0d2c10e422b86ce0d941e683930439009e1f182fb05e60bdc1bf8371043a02f42178026817b02bc054822b0179087e1a08323043d088619082ed05ad06fe0ed839a83570acc15e40bf961e02fc4574191863a00e205fc8ef17d62c3c5cd88ed177a21345e780bf180e08443078047027e2b1c191888101eb0acc07a8480817f23bc5f5893512622c3c26684390196349415f82c91a8e000c4f0811505661204074846f00420a7c14e8191035e06ac0df81c1075e105c049858d09ce05d41258323094a128405f8220909b23c458784790ada21bc426808290df050443748f191da2ef4265845f180923be5cd8461177a23bc5e788ad175a18cc60384cd11d118ce30786330b7923be2308bbd02de2c3c45785df8222177a476c11111d223ae0db81b30b6123a608888278872032c6888d47104d11a61768468909f16ac42745fd899a17f2473c1db0ab115fe26584c718c5135626a82af0afd135626a8c5085e30bc407648e580222e522d8c5b101d1238e0088b0091c3002452c48df8996131c60a48dd863a141246dc00914d1236600189dc91af02a431d80ac91ab0bb407648d38006269a2b1c2ed0ac523465858399162d22f645e827e8413050410448cb899a131c67c48bf899a131c68448bd8bea074414f8593871a164c14548b98abe0f943078211009602b22cbc2eb0b2d0af618e82bc8c2b17d40e8829d0c2a0a22257c4390b2e349425748b598e2070c67148af801e2eb2456c00f161d22a65ef88a780222c3a452c4cd098e3362451c011162122766928532913700044de4895863a34ea448c37f0abd222e26684cb19b522265fd839917d1221e58b88858702157a441c00313c5150e15985429103000c4f0486f80122992064c25b0191216620c886e83bb07ac07d81dc8057034c1fd802a85470ef41518858822f07dc00d846b022d21fe120841f0185075610b81d5049e04e243ec85316090ede1db829484c70ef410e4261845a086a12fc25f04c2098c1d0c3a1012921ee1c08364877308941dc45c581a20ff42e280f290f311cc13648758a1a087219fc0cf067e016420f808890e307fc1e38d5685b30d5c16c486f89e210f20c7c55d031d166620d859890c721bc4318cad028e2a02437cc7514f2051463548638286050454a485f8696361a42ec39706d1216e113824f04350f060a382ef09660f02206c3e708190de608a8379096921661a682ce90af0c740b78d728a3f147c08041a586a2069242ac1711a31214e0ed8b1690a3043c4de484f81d206cc21c484d835e04c2425cb39028a291241fc1c317151f7e0a08510846b05040754207840e08d2255c4b3095610e23dcc42d07451eae6b680fc8d43089c10d405380a61a821ffc05307fd1b0e02987b8860b014c182436380a60d8a193c053064d1886029862082bf014c0af417980a605e231ec0530c79114e0298452804b014c012444580a61112207c053081d040e0298102813b014c04e469f80a6363a140c05305010876029821c8437014c10d45a7892e12740d1831285b3012434f40c5818a169a139c0eb0fbe12f206ec3990b150366004830c81af04fc40740538f5609cc49680d705d2037406c80531251035e06b892d04e709cc48f40d781ae250c41f82d90c061b0a41fc3c9107e247a139c84b1265014e17682eb11e624ec029800b02ae09ca425c3e3107d1eae008890e8bbf177c2c185b31a8e06cc07440d781ae03644998613123d1b8e08780e880331eac34e80190dc5211e3dd87e300ba1dd213dc27b1aed21060a081e8907f035c06c80a885270a4c1b344ed82e216fa1d2c4ed04f7344c28c427384f609cc1d28160907705b4322404f809e0582417c01d0d0520b63e882128a7705bc18e853a8c3b0abc4d143c388460d9a15dc1850c3a0f0a090c1210cae15940b241a5834a0202091c2330245093614c82ba83cf09340f346d7894e1b5a415c111055e0a742f785f71a8e35bc413c0e9035603fa3dcc1f90f71208620083ec87df20841f74235846a029a410c3eb08020b8a32fc0630cbe019a40fc35d04d9032621a80c8829305240bb8138903b139426e83c503fa06121ffc3ff0776) (q (ReplayFast.packedGroup 6 0x7f406c8117005600642868497045e013c10d82530aa214ac236830507d216f40b081cd161d013e29c80190a12201426e81fd01b200ac24b822f04d6056c0f0843f08860302015c0190a721374286849705ea0bf410e83db05cd006629c8497100a036411784dd03fa11fc2678515005606140ff8541103a113422083a7009e045c0ee81df060219043e8808900ba025c01787f503c201a4135865302c207344e98019157205c458340978502194c6c0405d823e0434017805d0486034c00e80c9048a071404b8417067609d412d86ca812f1d7404b88ba84b7034c20b82750ed6210c1fd805b04bd07163b388cd012f025c0e280f2848b1b143b188c5118222cc1a3855b0489032600e80c88487043401781eb068e090c36a87090e161c1c380855d048b105c2e24243868e035412287130e1e090c3814245803603262358a2480bb047c02e81eb0dee1bf437c86fb0dea035412e4089834201f410d825b00d50176069811f04ca032400b88970d62223444c88230f0e15741fe805c802f0fec00b86b51142223c412878b0ab60176122833e802f157400b86a30d5e1a6419e824500ba1acc06984170111005e0ca81f3002e1ddc1a483a084cb1a2c3a8874b0e9e1d4c3a6825d8692090e20b819e841f1ca439386890e561cb439784170676035413a41eb8d0a19e4340867f109a1a1a0eec5390056201426e81fd030a125c0ee852b05ba077e40280d9045e14e426e81fd030220bc1a941dd809e14e426e880503fa00ac0c284410cd5065e39f84f10ea9013e402853909ba07f406c8497005615040c284470882204c0cb804f045e06041a986411735065e40985390a4e201406c822f09ba07f41f3840f0302056c1a940a38146047a060c1810619013e1808d8a805714e424b880501b208bc26e81fd08be142c0ef80c10436153c2938813040608341e4802b060a11740b081cd044d00ae402853909ba07f406c84970a16077c060822f0436153c293820d009e00aa061c3a90482198c33781750a0e183421e819703d6033c0618275071e077418d883283d7156c39087a3041e1e5a0cbc55b10ce1d241078872809f08bc04d81cd009d03ee0cb80fa831f090405a86690eb61ce4347871d0e9e0ecc02e818b068e01ba068c22f03fa086c11d824303d6097421e876510722324463822503ba0cc4068818e84bb19cc33a843b0662077439b80f3106d090e436880b094e2182118c095042610f4339867708760e1c12087c70eea211c43f87e284271fcc3fe87e50ff21cc41d4855b041f0cf42e2402b900a14e426e80d9045e07f424b850b03be030410d854f1026149c10784230822110c22f8d9b023e1004125825110b60b2411d84e908fe133c28a802b012a08a421e87f30dce1ff43f287f9075e034c10942298ce619d421d858504821fc4372867d0f8d02563f587b1094e1f6a015c4e90a2a090c069802b002a007400b86c305b21acc35786b70d6a08a424c402b83e600ac11880950b1a19bc21e87830de61dea118c3af076a1e62015c1f30056097411886750b0a02541d783b5116109760f988b71066219c1d786f2805707cc12e802b00ba030c2d18585066202540ee83af076a21a2015c73d109220e4422855b076a0cf4015425d8462129c33a8585012a0ebc1da88348487090c36886d70da5090e16582430dd6129c386424381a20fec121826504ba0ea438884a70dd90b2e38286e909461c0a132c33d0e2a129c377425d84ea108438b42438dba1b8436f86db04530cf40cf4213867a09d20efc2f505fa08741ed854d1025030606c814d04d614e426e850b092e03041838303043a1534293881307be08a2060c53909ba030427c8526833f0ea413a40c1833e030406c819902b614e426e850b09d2125c23f84cf0a2a13e422e84fb10260b2c35083d30146092c186833903be230c44f88cf0bf60ec421041df81621d6c3b384a50e71067e06080d902b614e426e850b092e11fc28a84f908ba13ec40982cb0d420f4c05280a304960c343ce878f0e3a1e843c4879f0f320ce42ae841d02070ec42e240c18a72137435084f901b214e426e855f033e0664285845f09d2125c23f84cf0a2a204c1e283d307be028c10e824b02060ce40ef86a50752030410980cf083609d44328811094e21da109c77d0e31030606082130486216420c83a90ce619d421d8333071e09043c682990f2909061fc83ac84271e94058872081830ea4067841b048209d4060821302ea0fec2cc825d04c91a96352841b0d76090406085a3070e0cc433b88590fd6077441c46bb8e8602c443546a58e3602c43cd42758ab60fe413a46a181b20534135822886a7111c226830c85970b2c1a98818839f10041f4844306190576117815d039d09d613a843b07590eae06a83ab0ec119f61d481ec8cf708bc0a6821b041a149c08b813c8c5310fc20082c0822f096401240fb83d603ec08b44b78a72068c207821b0a56149c2a8854f07a618a422684b7030918a643a826c878b14e42938813080210a405283e885970f1416544b9902619c42a886a089331aec36486a48897112c340867b00ba19f21aacac5157a2b0c42b8abe844f2c1c5828b0b10ae2c32109c75f0ede129c39d41818022004c0e740d98a72126426e847301b214ac29384f90301036625c8805044e14e426e849908e6) (ReplayFast.packedGroup 6 0x68c29c84dd03fa08bc10d803105920944012801906ba21e2012c0d90a72137400b81a308f60c4a00cc539100a036411784dd03fa005c0d1821b0056006402480690062094c409820d047612dc249813f08fe133c28a826d005e112419c844309d2117c6cd809f09f600940ae80b901360254114804d006a013c21e84a70a41013e3f987fd048e067a01ac7ad0e4600d434e404d94be28d42e78a5c809314e426e8473002d00c629c85270a9e11cc017c26d089a0612015c259049e149a00ecb1102262c1200cc0d9002e124c14a8805045e14e426e81fd0346086c25b813f08e609b42248443089a061422f854f08ba13ec2938813040608341e4802501360064113810d005e01a409f85a90056112c4de8113003a2ee410f8bb480572b4c08989b8804b08bc0e6836502c216d41f4401980d2043401789e315922f845e88bed0562087a00bc53909ba0064284850d08b2009406083a30a72201426e81fd0032142422d805d092e18a428680250182087417a852b0672149c0eb826b04760364117804f022e012418280ef08ea11dc015846508fe145400b809b039a0d9405a8160802f133c026805b01a607cc0188059012e01f4044801701920074365825b119901662ad822501e619a433680b3023a01640c581930d4d016e22580c300e2064c02d866904820ee436a40c3812e1c4c25286f080e307ac34283a90d05016e1d980b300e2016400d86fa806300c402d87530d261dac39d80fb0e8d028e216866a804b006429c8509004a028c058c813085a0b02051c0250a72137400c850d0a1211643ab4089876a0ec437e407d9132231443586c701f620da02dc2410ec61d6425287368063198c3348175016600c402cc195086d00c63ae87450e3e1a4402c887e804b14e426e880503fa03641178497003214342848629009e0094024845b00ba119423f84cf0a2a016c018833908860bd41608523014601f404483c7048219a40598d8b081e062421b876d0e8a13c43b340898a72125c26e80190a1a1424314804f100a07f406c822f004a012402d847f099e02c203ec539092e137400c850d0a1218a4027880503fa03641178049011201a4160845b00ba116423b802b05d204fc23f84cf018602c403e40c399262b5435c8365191602d62de83e880fb01a403e8aeb19be05cc190873480fb01a403e8af1063a16ec346875d0e8203ec39a407d82e60c8c39a40318a72137440281fd01b208bc24b80190a1a1424314804f004a012402d845b00ba11d423b802b08fe133c28a821d082201f4063842707b6028c0678007061a00c40af815b047602d406880c3031d02d605a855b023d033e06c8539092e031c05180190a1218a426e850d043a0f6c1ef842700fa104440281fd045e013c012804900b6156c22d805d08ea116423b802b05d204fc23f84cf0a2a033c008830d0062055c0af80b504760354081811f878e09041fc818f0cd210ec0cb80b303ee0eac3484103943a283c501853b1445035626780b500d221c43c28ab9031e030c225801d032d033e06c8539092e031c00c85090c521374286821d07b60f7c222880503fa08bc0ae8181039d031e29c849709ba006428685090c52013c40281fd01b2087422d84770056204c25c855102b605640a680cf061a001c00880c6819f14e424b84dd003214342848629009e201406c822f1059031e5828851160501f60778429102501261ab81a1009201f410e821b018e01aa02dc8050a7213740fe80d9004a0064284845b00ba11d424b850d0c52013c23b802b08fe016c04b40c9832a033c21b86430712032204bc89310ca20c436080fb1175016e00c853909ba11d424b850d0a1218a402784770056119404b88a10d962334462884307620cec00d819300b609340fa8070812f14e426e80190a1211d424b850d0c52013c23b802b08ca11fc04b80cf894a1aa204bc195012e190c1c4833d0193129441b883d10520ea400d824c818314ac2138526812f0cf421b404f8696092c34f8812805714e426e80190a1a142401584590f721d5c409402b803214e426e8475005614e440284dd03fa125c06c847f099e1454044804f06720d5c04b8117013e03243ee87730faa1f9c3f8841f01810326064841708361dc2064c0c9033e1f8c3fb84a50f7503263d887db094a1fa204fc0cf01aa1a5a04bc04f0672025c00c80890a72201426e81fd0a12116c02e849701b211fc26785150a4e0094051823f0192091c118809f0ab6047c27887250f7e040c3e0411f84261faa064c7dd0fe612843f640c1876209d2027c0190112013c04b8539092e1424314880509ba07f422d805d0a1a036423f84cf0a2a0874208842707be149c08f8025047e08c4186803101821f743d984a50fd9030604f80b50e6213c4392409f8ffa13c43e3404f8a72137424b80d9000e004416c804e812f00640448539092e1424314880509ba07f406c88130ce20b0412984430972057c0d0830d000e0044027c09f009d022600c8539092e03bc1b283c480bb079c12a404f8056006422c845b0a72125c06c84dd100a07f423f8515009e149c4098203079210040518365004a0174034867b06a901762678605048e112c423805d075e156c19c85c5041d0096127802480bb1814267844b108e2c3c1d78011041e02d4018830c809f0d94402853909ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac62e84cb03b6089416c89f480af0b5460f8195183a0abc15e8c1d055e0c7414e85f30c0617bc69784c71846015c11e419588ba11846128c1905aa132c60f8577019610e43018d2f1a2206fc4f6800114da038617684151035035e1148b99171e065411580e104c2035c0c4c45f04bd035e0ca822b058206242bf80d709960c4c626418985822e541318011035606240a083010105098e35e83c911290986160832d098e09840088b2903420b5a130cc4b063a05bc1308263095a04fc62484b10b1d0cb6088859a8637132c129c253189903865cb8b99171e08a40ca822b05820384188c46104bf097c61540e181c2117417bcc4500222c8a070c0e10afe132c62681a104c6317a160c311187108ae18d8c46832b2e7417b819508ba2e5a0cacb9d032a0b04115830d861a1184196422b8ac6090423080d18456032c6a380d10572045419dc22318a9090619c824113dd0ce60658d4701a20ae408a822318650b0616080e0865b132c62b42c184c20b040a084cb14ee00044fb42c18222045c688884e81c3044407082c0832b310c61d8461032a30a20c4c007001a26a206bc0d706fa151c1c6818881af0acc18e85bb06f203d417480d718910c6e0088b2485370abc13f86190bea0dac1b2838d05350b5612a8c1a848b132c4734057802e0dac02b42299736116c5c88b8f05aa115c122801104522caa122cb9908ae0cb418d8c67189a0c742668244865b116422b8c57188a09ec196424b863a092a198c40901b10b5622b833104a6116422b8c571732313419c857f16560c7401b887b07020f241c680170a66317c2f9860305a90ce622c845718ae0c74122c27f0bea122c12242478a8e091c35e433189960cc2199c037048e21ea198cb9908b201fc5cb432d83b60894183431b8bb60c742fa8d350af10c4e00389f68623004458f410982de0c742ac827f021217d42788532823f132c0ed811e861b132c61a43078ac608aa182c5f70a65092e282836b04950c060e18b2885fb0efc26e42f7855e011618e804485bb18e430c42db899a309a16cc563000229d203fc31d00fd09261bf82491af1011614e80450be60dac301856885af2c7c1318b26859f31544f9827b059b00b406842cb800e096c35e8547072e0e4c16782c988920fb2161c4c716510b064708b00851f044418e83c114e200044f882b30c5a191a089cc51022212cc1e0822b0572041431881128503131c2668c648363050c6b3856d01d606c4098427b899a316213ac2af0579099618e882a84c7050c130c7cd0f2505d62638c5480770bac01d836b02ea159c29781bd0cb9097e0088b1c84bb001c4df4229800e08a212dc37d09ce151c14a8423104108a62658229137d09661be85470d7a073c17b425580222c6a129c011165509366b08d5a84970d9c124c365048f0f241c6863a848b27dc2b1800114ed090e1028286848300042b18a6e847f0444113423d8ac2308211dc2ed058508c61188b908467050c143423183b6132c21c8d111a1a2e4a117c5950b6d08ae4f9800114e505661c68158832b30f40ed84cb032908a6087822783b61672112c10f0b39088e23c80cb0b86359c147836b08e203a2038c02d00e106260c4849f0315039607280ea8353155c0d48608843f0f3c2b242198642144a109c2e50d2a102a107c1db17f501f6211807c841b108c1314201863a17e20ffc10f13d1039e0a080e683fb35b407f41f7987e081463041f5902610c416041f384e2061a0f6c22b07aa0d9a0f5c34f0c35079e1be8547013a0a520f0cd550d36078424d411d864a04720f0c2370dfd077e1e6854a830b05940c2826f03fa19520b2c4e302ca13720eec37101a90596119816483af075c54d814118fd075e0a2819f14f5073e30584030d7907362b780a30aa5066e1be818109c5058e0b186ad0279016625f8081033609ac2c3404b809601620e2c3990145068e14a834d05c506861be801682b318042d240738c0e0562014c16d0a3209ec01485b9047a34d416d82d707ea01ca0cfc14702862a1206ac3d501a9067617e82f50439065e62782051871044e089846e81cf05bc28f401b82820bb400d85d680771fec2468508803717342e3834503a2351c01d82890036039a0cac1110b39064e26485490955059e1478d470572045426b8166831f04440b685828317032407284da83130454159862b09b505de26280ca82eb34b4175846682c30e3404d415f8646088c166415d8996032a0adc5af0b72192a0acc5ed0ac1055e1278260829b08dc24a86ac824b139424e836b0c69047e6ac8518823b0cb410e411782261722081c19d043103ee26384cb19d503ce6b38806819f076c06740ef85ce02ec30f804681b3075409d40d5879a0872069c7bd03b6043427a850108f903460e180c8819f043c2d840c9822a03a2049c3b50125031622180c4818f0ebc0f640c3899622fa05cc40110bd02d611682488167100c3da409f886a1fd204dc4c907e1025e0bb8616812b0d0423c4089873a0ffa03ec3bf043901c60a3853480d30d5c02183108093074c024405d8282131c29b405b8c7a0d6424d405984721272027c3bd06b60872026c3a5036e14da024c125040100d608880318282207a017c84b0282050c5294025972200660ed8b9e802f14e426e80d9002e068c00c84730c45006640280d9002e) (ReplayFast.packedGroup 6 0x22e45f5410980222d1a06bccb10c6633ba015c02b1582058c06b803100ae00ac56281c102120624103858b0abe02dc1c6836b0c3a2ad2103c26515e906262658207016e2a9a084c03100ae0704474810915ea02dc55a410984fe17d4018805703120424103c45715ed07060e084c703d228ec51f8885146507a60a081b9036607a20e0c27f007a17d451d81898aea162a0b1c02b1582035c01880570056058c0c48199038202dc05f8af4838306dc0dc81b30ae6210451e419991d22b220c4caaf033223a455a41638062015c0158163154e02dc563416381ae00c402b802b158a062422c8162807b11e413f836f1ace074469a803c82c728e4573814105da157c442836b02c62ba20c4c03100ae00ac5628aaf031206662658ab301ba2ada0c4cab30ac628ca06bc02b01ae00c402b8abf0b7a183c45c816b027e191457a40d781ae00ac018805703122b5c45c8ae2831300c402b8189033222e41108ab283332b7405b8aaa831306240cc88b9158d066651b823f15b9062655f88b908b22b9a0b1c1c30acd035e015803100ae2b6c45c8aec805700ac0b1803100ae035c28a8029023e00c402b81890b1602dc468418980122c3a06bcb0d17e602de05b80d682db18cc45c8bfe82c700ac018805702c608442de88b903122c3a0b1cb07016e2f3c1f2858b0c2610bc46b40d787ca162c309839b08a9017e64c88b9198500ae018802b00be058c06b816d0bbe299a06bc16d01ae175c2e685c7068a074469a8d47007a2f820b1ca6301ae2fd202fc02b0062145402f8a6302c600a618f802902da06dc0da8d1882c7017c22c8a6080bf086c015c03100ae00ac52f88b914c900ae0e0803100ae08a4015805e8183000c512402b8062015c07c814b17be03e40188057029600c402b802b0482300a015c5bd0c1e0664108802b02c6081c11b80c10f5d017e018805700be2f241768bcf0abe22141b5828d0bda359c5e8866717a9017e5e4803100ae0bb41268bcf0b16157c1c6836b00be113a126c03100ae11646548885195e0906263804c84532f3407c814b17e507065208031045205b458685d70b9a171c1a281d11a6a351c584803d82820bb440d80eb007a0a3414483f3038607042d083b1073e0db2114c031161a00c402b8229160e18cc58842298062015c07c822b048208a40a5c3e5029508a60188057042203e4114803100ae16f4307813f04220932015c0f90056061a126c16b08ae2df433281db0cae1982120cb45169608fe176815982b2162a115c4591615088610885bd0313115440a83df0f5d052e10885bd04ae183a073c2110cca16f2015c53900550116158804480bb04440b9858280a305cc27f404d8ad6088201ac28d0bfe0882018c621175a0134055803107ce1f8417d87d108a60ba4195831700022f7c5f5827d13c100c601a805101560f9c3e887e108a60174008803114c90176547814101ce06d40db8286806b014405583e70fa21f8422982e9009a0cac18b805d006a00e413e8175144900d6548803519c10176141805101560f9c3e887e108a60ba4026832b062e06240a5827d00ba05d60018b0e80bb26c402e8a2882972a4445a817480a3013405587d100a20f9c3f08453179d01461f387e10fa201440a6404d8c422b1c1158b9b0d7e052c60081430099052e07c814b179d08ae05587d10fc20f9c0a68453179e2b1c3e887e107ce114c532821b82820132055c6211735014610885bd0c1e018402880aa82970f9c10885bd0a5a052c0c34179862a10fc19a414d8fc216f4307814d081905560aa821b02f2185a114c13d027606640c3826702c5022e0458c7284270ac430a40318062043c00389c883eb0f8435e41c5856218540ad419582de13fa0b3c64102ce0e541c8819c83230f840c882e70d2a0aa4194836283230e443e141898d2a0b9c22b81f504260c542958525087e19aa0b3c5550c820f84366839502cd05d60a0824d01d5059e0e684070a56071429240d7828220ea068c1c30db1015e5cd801580ae005422f80d701a2133461b40d180ae035c140801508ba09ec5cc82db01a208a413282cb01e7133462740d79732005422e845f01a2035c616829b04bd035e06888e9171d005606880571732035c079811302ea005462b829b04a500565cc822900ae034406b80f302ce05d40898b950022096412e801503560b3a0b3c1750226059a0bac11308c20904188416781960a6c18382b9022a059c19d41138996133463340f3973e132c5cf80d7047e034206bc0d100ae08a45cc8c27184a13240ca8c1d04ea0b52068c2291739015e5cc822901ae015c115801901a206245cc80d7003208a402b822b01a20c6c5cc80d70452015c115801901a203cc0d588e504ba2c82079c311172d0346068845f08ba30b4157831d032211a417482eb14de30c43e78c330002131c19c89ee81a30344186857f055e0c740c8846905d20bac2658a770f9e317a068c0f30536158c06840f3852e1184186824080332e6411480d700ae08ac00c845d022623a426382f702ea2e6459082c30a8e03cc1c6830482eb00441478260822723a41328175164608f40898c52803308ac5cc82290032015a130c0111892312c11ec381002d00664748019036615ca115c229173208ac11e8c51098e316c1998b24847b08ac03f8c508457015c22e8461185e)) (q (ReplayFast.packedGroup 6 0x2c41b58bbb01da07241768ba3001629720b3c4cb176e09fc0e885770c0612045dd8561178201445e3820503fa0f241304103973e1184118405985c6174c2da82f507aa035402c8391055502c6014832b07c20b9a03bc1b5090200a4000858b07ca0e441ca82a9054e02c410e830f00ee019c081835e828b0514177402982ce00a455c4167805211745cf802902ce118422e811303fe2e420c8c1390276093c0f981d4805312040144167805206441f0864102ce0aa416f4191832200a2028c58b07ca02c2014c0510052088e0078b0c84330df42a381cf07220e54153821d04ae0612014c029157600a422e82190c420664111845d159a076c11284811372000c554422388c22af210cc051158900a6014821908ba088c5d8421988c22e8a0b9c621176500a610c802908ba097426685eb01f205cc001887c84bb117460b8223899607fa10cc22308c211745e2825f08ba188410c825d0196351c131cbb504c605ac2df831709de2e42131c13d0272080c09f80a10a220f245e18261806e2c1212fc621178d09761028854844701442308bba83ff076c2f54173899a05cc2f5858303b607fa0cac1710bf9047e2658afa80a3047c0288161801e2a9a08fc45d0446065412e811f00a2058411e8b1682c3237c0b04223832a01442658160823f097408f8223110e2e7a111c25d0446065408f825f17cd047e12e819500a2098400984cb023e2c244428b948447004447188b9044509860ca81db11be17aa12fc8df023d0966261825884bb1174028819504a6058621c8d111006037208fc0cb1a3a10e469786031a2215844018c1081bb003c58b4051832a014401d8abb032a0144169811f01ba006208fc19500a200ec5d8803b023e0b4c45c8018811713145c64051811601441cc887b032a115c0b0422f899a2eca0b0cb0311da2c42045c08b00a206545538acf159a21ec0ed81608333132c2668afe8117065404588ed0be208ba045c195052e116412e819901150976110825c823f047c5d2422f8bd6076c5d8419999060c840b9822f1005014622e8459032a030c0cc80c300a106660cc8aba84bb23a40c48b11021e220a028c5eb03b6214c5d88051000627a212cc4c91715095e181829484472c1c58b8aa71626132c2424115822a0ae4111419588c20652129c4cb099a305a126c00f160109060078b08825f17f40978bb3028229aa0cac195048203745c84241832a2c145c887ff002202dc2af8bb714ba0dac46a423f801229720cac45d157a07a40ca422b84322e8c5e182cd13ad065610c81948393070c13b4195976e2f1c0ca81c9176908a626584c715f9088626584cd1a0d086e0078b048433132c2668c968097023402541d7825a075a0e7c37d039d078617c81e083470bcc0d140df86e20a92044c361011100ee06f803a83fb02845e241e980222c120e4cbc503920c842df85f902d6172c52e4195978e2af40ca8bc483932af45db8219178106d61e88564832b0c8427640c185da1922051cbad0077028c476803b0062030402b88b917a103060ca88ed0076035c06040a3832a028c476803b17fe22140018c09036a278a0cac8ed00762c420c7c38d10f505fe00089c482ab2a240008a0c81cf29fc0008a04819f294400089ca80df2a640008a20807700ec051806f019e000c307813f0b7a05ac45c85dd1452131c2e8403b8052028c03780cf0006183c09f85bd02d622e400880e702aa17745098a270076121c5154155814601bc06785bd0c1e000c09f816b117200c42ee8a1e81cf16f40bf853902aa039c0e4865c819f028c037860f027e16f40b588b9019e17744e440cf814601bc307813f117200c40678b7b0cae03ac263802c819f16f4003860f027e05ac45c80cf16da2d645bc803b090e2df20b6c4cb19c9033e22b80e680df028c018806f0b16157c1c6836b031e000c4488885019e06540f481fd1122000c4ed816d000600244d341e993b21de45e4419588b2000c4ee80d7821e0622067c459071a07a406789df0ef2035c0ca40cf99ba070c06741e9871a282465a8c9b03861de4067418f814601bc2c5838d07ca00c4583818f08b2001c35e81e9161626f40fec10f02de0c743d541e9938e2dcc0dac4c70329063e58380a300de00c4586822b031e2c242c5838d0abe0dac3bc89bc831f0004584816d148106360a082ed0acd033e4ef80cf111101be453806e831323ac413406f82ea27845ef810f005201540188bf3179e11645f582b102da213c69282bf1a22122c3db8021003e03fc07e8319018e06342b8806e82db07a401e41638872346468881b50201052e6888d470c95035e2658457199d028e018805680bb1494051852a805727640008a5e805300a40158011154d00a601580310a2a058c02e8029040d01760b1802b0062015c0a580d7036e05b402e818881af00c406b816d063e062408881fd071a162c0088b4a831300445a640d781ae0f9445c8d791691052e0b1802b0062015c0c4845701f23014008814b16a506260ed81890b160e3427b418982e6076c08085b31a8e2f3c307813f0a6a001c00889c882c700ac018805702c606240e0818f017e03740088b16817f02fc5ff418f8996063c451420780222c320e0c0111615062622c811f08ae00445b44163805600c402b816302da00445834163805600c402b84590212) (q (ReplayFast.packedGroup 6 0x4fc09c40758176188405d8075003205dc0c984cf01862f4c0e184791ace03a40868385090207dc0dd81d9101a34620c9c1c3099e030c23c8d6701d6050c0a38b070012297a0bbc4cf0186009c63d8c7518f231ac2a482050a621704270851a808301045fc80bb0c4201d4061801902ee303c05d8193090231020c9c62103fe12046324177804e31da037c2b10b1605dc2af40418082064c05d806f002a132c4428b7480df01040c981cf017600640378057110a2d82037c0bb002a157c1b585c308b601ba0f8c8171505073e05d81cf16ae221402b41cf81760df42af8014832f009c63741938c4202ea033c0111691010605d804100ce116c0c2836b0702116c00c80590b862d84037c15f055e33c4178806e830b0d9c1b282190806182a033c45b0176120402983cd04320dac1b9811d05c60ba408980ec80b3132c2668cfa8083016405d819708b604ac6668cd1199e332c2a484c9032612cc2bb816b070612a418b81ff193604e431f804100cd04ae1be836506fa073c0958184832f02ec03a848108b6086c0cb81f1194a328c11280a083e312040cb8217111634740f88d23026a08961e4805284370df40ef821982ca061428782ba842f336c66a8205099a08ca0ffc1430485016605d8019004e31ec6378c79160601d401b8c6b079201620c5ccb3031628220a2ccc5198e0514546800916a907f6656886305de2a0204fc0ad013e02ba0f9ca4f0cae1b62068ca9301a2339a05ec02d017907c6652823319ad078e5038649195502ee22d80be80c705f405d863706a2018a011c17d027a18fc22d821704d209ac0938251004507764ef80c917e9073660681ab13d506966098c0d13d612d45ec402f805e2d3c0a38a46817b27145b28b47096a2d9a031c063034a02040f1810a80c3018405e416980321e9a013cbad02d2079c0134187830e07320b4c1dd02d22ecc0f88009160507c6266831d0bf2296a0f5c2b103cb0bb42dd41dd975a2c0c001816903ba07940af89fc83bb08bc0ee827e83cf22e4310801483cb133463e4169974e004458140db822e1a6c0bd82f901b60f3406e8371058e0a52095c3bf02c901d6023817d027218fc240845b042e09a4135812704a204ac0b480750c6d040e158810283c30b94173869502f1077610989d4839b06440e4c6ad02d204f41358216837f186c0bd81a983c207ac19a418784ce09c40c3863e834f10943e483ea82e701440e44027804e2e920afc2b1117900a616983e50029009e0af8bad004e00a40b94183879202320b9cba7008a27520afcbab175a057c5c7862107c62ecc55d820502620da20afcb8f02be2eb40138183000605cc1f184cd03522ec41b48367071a0e4c1b581a7071609fc20285f50b120b820d3c3e3036a069a0d4c29709d20f8c1b3836907760e8c21584ee83072eb4310815f03062eb41f1815f099a0da41b38b0307760dac1bd81a7823a1b3c170408d86ce0da404683750111060e1f189ff05620da41b38177871a0dac4d1415f804e2e9a098c38d02bd02a6142848a811302241d1842f0151009e0138bad04922c0a013cbab004e2eb43108007022e0be430d869b03c207ac06a81dd052a0b1c1518364804f009c5d6812f04a9009e0088b3500222ce40c1845b001a04c459b8b3b005e12cc0bb8b1b004e2cf20bbc1770a6212220c1c18300222cba0c1c011026200c459e816f0bf904c60088b30825f0f8c35e411785f2077c08b40db83c207ac06d40b381661272096c37503d9045e0f3861a8207185413f40df86fa068c0f640dd823a0674171409f8472027c29440c1935a00244e1409988b2026204ac4cd1459022e04a84610116035c03b408b811600644f040b185da1ae204cc019017d025600c8bac8117000c03cc019161d01de00c8bbc80d70bb4076827f1a8607c40e883f30826193c1e582b5056e184202cc2050141010e0a0809480570504098401988ba006200ec08b1711006600c80dd003a006422c8bb1181600ec12988e8803b00642308bc48033116423080190056003c0ed84cb0b3a001400e89bc8057132c00c84791ade076c0158baf16220894441402b899606fc47489d50053000c58140198056118400c84cb177e00a402c8bbb04fe07440f48bb7160a000c00489d701822972014c029178e15245df84cb178212cc0c9816b1a3a0e0c254831700d6019c04f81a70086086c5d140438996032c6a384b30a9204b40f48bb704c60b445dd8a5d05d6010c455405980520cac2778058803300ac05888b900ee093400c40778056118445c8b90809308145d0402b88b200ac230807700f20034024821900260264061816f08f215b4097409988c200ac03c80490432004c00380c3010b2f545e88ba5059a276203cc8e3005501de015846100ee001c0098049043208ac5df40498052004c0088007001a07942c583e50abe0e441ca809901be0a4c35e83770522060c1938049039a012c056840f097601e41af407788c22e42015c461020600ac5e28bd7181605bc03b88df08f235bc08b89e900062c5a03bcbe7181617f460b855f00ee0dac0d489e88057040c01580848393162c1f2855f0f9614f402e416793b2000c583402b890209142658bc917a22f3423c8d6f037e158c0154085820611845da8bb7177e059c5e1850303922f1c10281fd010a13ca0e4c4cb0abe) (ReplayFast.packedGroup 6 0x2fca021c04318060034263801103e5010e0068c03006a2fcc5e78029063e2784532804300da300404b807b00520c7c0e18297020e1aac00881d2806b01242408ac7006a00a402887d317be2784142804c80a300d4024802907ce300c0e1805100c61afc22f8c010286053c07582031a8e11540ae8b7c80c7070c3f082e90fa20c5c4f0806304fa2a3a031c14104e5014603180650d7e014465c40658fc20ba43e88317029a327413e8a0a80c711fc0318051179d018e23f83e70d2a1f843e8829702f101463f082ff07ce054c1088214806b01240b48ac700a200a402489e1052e018c0df8c030386019467f8035001a2a6a032c4d3180d018e1f387e10d360ba417d81d700c6070c07585af1a8e0d1422f84bd02ba2a7a031ccfd153a15ec22f857d02ba3402028c029052e01244f08051037e300402489e100a2300c3e981c3001a29940a3808280a31f8417d814d15ba0f9c34d87e105f60ba465c8a851976067c25e81c3065d0136191848a80932c0401480571736004431089d3174213340818b94805311840148ac2806b08240a08d62805300d4230802917e22fa45858009099a0044530804d17b5010e228859f03dd00d62308beb0f4e2e5a014c08b008600d4637804918e22ccc01480368093022c01a8c77098e0124568804318de31c459980291af231b460e81710fde178c68c83c905da080c22a8a78806b022c56180350086022c02b8beb016e2c2a025c45f00a100d60458a610116012c024804300ae2fa40a080630abe0dac01a8bda80c702c4661404b81160702021c08b0086188457340438092022c021804b18e20f8401b8b32809731dc26381711a32080c60e83e70fa2012c057404381160124031845b00ca010c3108ce11986000450c845f02da0452021c45f0c42010a032c00d08be07d4021ca9102da010a031c08b00c618840018b6280c7018c22d8621143233841668ce280c7117c07d405f85f21f82025c695086501260258049168e00645a5404b81320124025405d8fae01ca025c1e716c50126024846117d50126024801903ce1884653404980320b4c02480570022157c45c805f06d62b6401ac2ed006901261698057003202dc45c8a80808f297c46e8bc88083000c58c403f899a01fa017cb09008a26f2016c45f0029008e5ab815f138d0056011802d05a602ec0178015000200642c5855f07ca000c04f83bb07460224105843f0b0100be05d8023005a0b4c00a80bb0032162c2af83bb07460224217842b00ca00fc0624023805e05f4020802d0176006401184cb099a33b418e845b044204e409f80f51462001c000888b154a0abc2344023817600bc00c80490046012c02382030b8213845858bef030604d2024c0bb005e00b400c845b0046011c02480bb16220a6c0d58b09000e26f2025c0bb005e00640238b1900930024001808d014a018a017c02f08b6088401680bb0032132c2668ced063a030c123888b055e01142348aa5000228c2017c02d0176116c01780490032019c540804b00ba3262033c01900122d1a02ec27f03a2006417681e300062d1a025c0190211012622d802f08f215b4020802d01760064024820900ce02ec00c8a60809300646748987130a0124664806b00b9012600c801116d500be22d802d005e09fc2fa804b00ea0024024407583a22f445e4823b14bd012e00380bb112a0f2435e8084805f00b416980bb002a00b422d84790ada010401782090096000400489bd03562c42025ca67148206ac469402f805a116c13f80bb005e34d444a85a507920ba41b38369009600040e6404b87760064025808880cf0024585405d952e00245b54049863a2d14100848b148e00044e1403d8bfa2c62017c02d008202ec00c845b007a00bc65581fd0002002405e402f88b600f4016804101763474301802f0012000c02e8049197e32f41668a0c80930c7422880c103562a1a017c02d08b600f423c8d67008201245a787d901d6051c0178b4d0b2e0324073402f801a00ba024c03d08b602ec016804900ce327c100815f02a9019e5a285971699012609580ba807b116c05d802d0082006402480670012004400181450196017401e8d2f01a22a5408289ae80cf2dac0ff8b66809300b422d80410092002400184791ace15b403381ff041226cc0d58aa080cf000c0d2405d87020612024c45b005a010402e84791ace15b402481ff0412294c5c0800103562732024c83f0091017622d802d0176010402e8205046611e42b682091702294c0d5829b0002003450a405d8176116c01680cb1a3a34bc301818502560dac02e8cd70c32341202ec56116bd01266958b86808302ec00c8027175100b605d8049002a02ec020802d0032162c2af83e500a201741dd853d011202341c5800d047100b60248059017600b422d801917ea2fa416e8bdc805b02ec00c8049032e016403a81c300ce00b40bb406780ce070c00680cb1a8e03ac0a08011149901d605d8041009200640cb8bf900b2006435e801106fa151c00383c9071a108c1d183bf09c613740de852f0a7e116c0cd81f903f6042c0be80750316329a03acb77040a147432c8d4703b9012605d8621017601d4240805307922e7c5d08b930092028203ac0bb0902008a020c0bb008201d400c8197098e11e46b38bf7038605dc6958b49001207c20bbc17d01d6)))) (q (q (ReplayFast.packedGroup 6 0x13a00bcbbb002e017403b804b00d101de02d8bc3098e01fc034c0091685017600483e51685012e025858a802f2c140078a5d17762e8c011805d1786005c59f8885191d017602d8023098e070c100805c802f005c1b588dd00b50176041813f0282183c643405b80b6118403b405b806a00b40078b63009f008c22f8172806b324401a8c690046323431083e50b162eec0058a7d009e012c5e1404f898e158a01ac023191a3244310855f11722eec1b58c89006a063453e80091681012e33884fd102500d60e18b41047a2f0a011c0230026004401d8b028047004c0168bbd002600b400c8011010a2c1200ac013001a00540088b070046081402582e9006a004458186bd161a29041e4865a8097004c01685470d7a108c1be8295077a00641d1854706fa0a5435e80130046004402581b5041a0b142668b03162223a4582404b8a8e0df414a83bd0d7a108c01a80230a2a0fb404e84030a11005601a80150a8d00d60118515009500561be80150786013a00ac035004614541de801304b6005402d404f806a013a02dc03506fa00640da812f0d7a0d9421183a3089a0ef414a830b0112118a01ac02306fa004400c88e306ce06d41ec800706ca004c1e4838d0726017410e8457006a117c18184fb160a0a542d384e3055a016c29781bd027e039414f80a101c616ac2d68d111a4603f40b5813d0406133428e403586fa0d9401a84fb09b900d61be80230a2a238c22b80190022004c02e8365071a001c1b3800d01be08e409080b504ce08dc01a813702d605f458280ad099a145c13f809700d102b605084cd0b050276011851506fa006435e82c9076d021e29f833080d32fd415989de809f00641d1402380222c640438011009e004c0118b04809f00341be855f0d7a0d9410f83d700d2027402784be80d318841be8295043e068403486bd0172157c1eb84be810f004400c804d010e02b2044c2c70a1a0a5426e808909c502b60088b18814f14bc28e4035815a00d405340c5804e31a2061caa7001e008a060caad156a09d455840bd809a00ec02440b7809a2eaa058c17d027102be005802c80cf05240a881390276116c0578157023603dc0e38066815f0544313864c80630134018405f8c42017c64740a58076022a050c111021e286a04fc1ed025a0dec10e80d510b9025e2fa85750a8d023e30d817b0c42045c06d81a8811b2d0410989c08117013401340898a7e123c0c081fb08f9021e01d805c810b00ec026801100b901f60a880050276188424081d504e209bc3e2853f0396137c23b812880f70b8c17283cd023901e62668b7e80c305a41f185e900c213ba03ac4c7099a2e2a039c00f16310136002804c80df004c584404d80260904026800f00f201b60078b0a809b01cc456804d00de0932026c06d001e0132036c06d00e7003c4de406d82be22b2035c4c7099a28ba033c62f04da189422481230c9901961d187a8803b096400e405d804e2cca02bc005004500b60168022802b005401140518996034a025c11706fa1af40d181df02ca01f42a34049804e011e5d680191751010e2218314808300645e5403588520332014c5ed0bee164a011c029004e117c01480230082010c0288199006a011c000800315620804519404780062ab2021c45f0052008c01a80410092010c560855f06d61884000805708b6012c02382290c31015e0148041004600d402480431582157c1b586211172000422d8047055e186414584cb023e17b40d88ade8087010c02b404795de28f457c84cb0401010e3108048808302ec02880570082010c023845f04a5011e025845f11bd010e01480bb00fe01440118003161901060248035004600a403284cd0082014402e81b30372015c0008043008e04c42c5405d80820194266804903ce304a021ccc110822a8a020c04300ca13340248035004600a40288041036606e402b814f0002011c65b805d1515011e000855f06d6011c5e6404183ce0102021c03517c6019426684c7009200d40118067036606e402b814f00d632940218ca080d7079c0018b5e80cf0194024803500520a5c31087a701e5019601480350046014403280670002000c5b8820114a5019e00183230a8a176422d8b6e80cb2f8c001800116ae292418f84c080a301240148023052e1e9c0018b00809305d40114035800e008a017c4c500fd008e0288023006a0124014802f158e01944db8045007e2b92032c885136a01bc556402f80a200d40148247005d014601a802f0092008c01480511376019457082b100de2bcc26688bc80cb004455840518c4204bc1f1803706ce0da41b5838d136a01440af8aac80a313343bc8ae4805f2b1c011c035005202ec0178022809b133458c4043917222145a2402f848e0ccc0174023806a02ec0248029004601340218051032a2ff2028c885138e01bc5ab40438c420f8c01b8369071a023c58c4023806a02ec0248029009a010c026848117fa1334043818f0045013609782068087188445c8c9b00de282201ac04d008600d40148acb098e01fc562404d80520134021805100c7131c03f40518052013458a8011063e2f944f382b108d2236a026c029006a010c5fc89df098e014413f85f5009a2f72028c4c7010e0e342f08b0c80872b1c014804300a2300c2638bdf040209fc2fa804d136200244e44051806a) (ReplayFast.packedGroup 6 0x2eea012c205004a2f1c039802c804b06e40b1400d805a2eda003c01d004a001c00640258046009401c89e6800f010c1998006804b131c021807f000d008e0268048800f01340218007004d0076001800c800f008c003800d0006002c008801d0062010c26688a51116285c43d845702b60e342a18cd280470074017800d000600444ed401d800e002c0188043038a1ccc00e800d000601ac13f80230c2a27d44fc803508ae27da011c4391a4a13bc2f483e3062e0ba4150859101d90076005800700620074266805307c62e8200ec00700a60f8c1ea83cd00a2010c21c827f1a4a0744006887b07020e34150831705c6008c02a80250f8a007202ac00b0062037404382fc8047002c01880f90322008c20482fd03390146004800c800f002c05b8051016e002c02a805700760064003887b0702115c01b84230746111c286816480ab010c05b805517ea002c16e80291ace35bc6a981ad0231015e00580b70076016402b84cd11da33d202bc05700b6010c28b838d10f6001a02cc05b001602dc01d804308ae016445e805708ae016c00a800b016e010c66781db001a21ec001838d0122284202dc2ad00ae016c006887b070200dc211800b016e00ec02b845700b2006410783a30b3a120c286810d02d6137423e84910271016e02b801500862fd41578bdc80af002c05b80518076232c21c8d1100a2015c2e8813f027205ac080820f08ae2fd202bc04300ae02dc005803b1196014467c8cf308ae00d467b4057808602dc005803b119622f402acbdd00220032028c8e9001500be017800a8087003400c804300722362021c04d008d00e606b800a805f032c0a58438804b002c018804d03920362011c00b0062013407c8186803b002c018805f00f60ba432888090519003658780078046002c0268b030076001c0068b8508ae2e32006c0070032008c0068b6508ae2da2006c00b009a2c0c0128007005e003401d8b0d003a273c18482010002295200ec023005e0094586800d08ae133410080ce800f001c5848039005e003400580190046010c00e817f149500760058023005e00e402184c9117a007401a8a508087132400c856316de2d8401a88bc807300bc006800700160134581803b13a22d7c5bb800b007600645b580010496295a017c007005e014c1f18b20805f002c0268b03007600bc02983e3165900be01784cd04fe185401c8023162100e6005802f006a115c58b4035855a133421c8d110b8213ac68e83830a92076c028809b09620a64254402f8032014c1f18b22804b001c584401d9136003600c8b0b001a002c0268b03021e0074003800d02be008c5ad845716b90076113800a801b002c0268b03004600ec2668b8508ae0c22003c00b009a2c0c00a8007001a00ec00e8024801b002c00c8007001a0054011804d160600ec01a804308ae2dbc5c28b65005e2e0a01ac015001600ec22b8b85170629444e58b81098a01c2012c4391a22032c6a3800b0c9626f2011c00b009a2c0c088803b0046009407f8d6f00690096005804d160600ec0118111004a03a46b38035899a01d403c801500322d7c0148b6a804b06b4011c00b009a23a4581400b80ba2c3c02d800b00ba01ba005c00b08b60092005c01900ba016c0118057000a002c030803516462e6426a81e5148500d6012805b00aa00d4002801900ba008c45c8b1908be2c2c58b8b0d04a6019c2ea803880af016c005806500320174012802300c6015c030406380c601a45b08321155d01a614183230181019e585831d1619019602e802508be132c18488b91655018e2ec8b610bf2292a030cb6f16ca29440f589ca80bb003c02dc02d004b00945de404b809626aa027c23f1609009600c8bb900462eec0128bc306662c12012c02300c62eea011c05d009e0024008802500460f8c2f4805b0d2a0c5422380608047013c0118621178e13340088023185609fc001804f0032008c616821313dd018600c809f00ca087202dc43f08860f742f24025804600945de404f80462ef2012c05b004618845e384cd04fe0744027813f004a04ec24080d9045a1f14092404f8032013c0118621178e13342e084e1010617440de8bc300a60f241ea805f033a0354171834f035e029c24b405f86e6138c1df8364809f013c030402580462f0c02d8621178e13142e084e108f20e1409f813b0406017c17482f501da0dac0f6836709020f2428e84d9004a06ea02fc05f05c9018601180c480bf02cc09d405d80462c1202dc02303d21204615404f80460544009800b000a04e4007804f178e016c00c807d1786018461584c5011a09fa02dc023001e2d0a027c00f004618845a1402388b600b405780bf00460584240804e804700b402a81690045013e0168005029202c40be80f1024e03bc32f83250101012e00489c08087006404740398b2e279201ac1510162030a011c0ab00ce004c02a800b006a11840114035806a117c089403588b6004c5ca8019001e2c8c2578b24804707840d382e307de10040214017802e116c0114017817a005c3108bbc8047008c14b80bd00b5008e02580350c42005c01a855f0b160e34011804d007600e45d3836b009a18745d74039809a2ea201ac04b0072013c01a40398096029400b87e105d21f4418b805f00723252027c04d0145012e23080bf08be00b42c58343001e)) (q (ReplayFast.packedGroup 4 0xa7c010801f01fe0ea420b801904f216140634019800a24d200bc10f0bce17b40e88d111ace09fc00ac0ff035a1b8a009c2b10016022c019810f0b861e442f38d11002306b407f400f800a2f3a006c0051779001e5f580058032001c0368005001a088c003400d800e003c003806f0022003458982eb0a8a13340ac8b18801b004400b803f163100160068621000e004c00c8b0b16122c6400284cd02be26f2008cb01001b003c003c02d001a2e440068007002206e40db8d1480230034003816f02c5001e0038b92801b00640068b0b001a011c0088015001a002400c8a6117b6006c30385ed01c212045f44015801a001c020400d801a00540038ba4802b00540c4810f001a001c0b34015801a00b40038bb4801b00b400a8ba3160a013c00d8025002200340148457177d00963ff84788037359c2b68235035e00aa00ac16f002a00bc012801b000e2762012c015000e000c012402f82c606e40db8d0e804b2c0c583803b0079005600d802d000e00bc5da8031009627042eb85c71a8e1f7c5e18015006e221450083c907c600944008bba8063000c582402f965e000c4fd401b805e00b40038bb5005e00b400d8621177607a40228bb6805f035c013401b805a2e8c01680250266171c6a38b05005a013c3ef8bc3002a00dc00683e30036) (q (ReplayFast.packedGroup 2 0x1c002801b14c9003605e800b801a001405d4007800a22a40078007003a00144f04007801e002c04c800680170134013800b021e004424580a90bde17dc6a38d6f00290046005801300320ac400b828907ee10e42d586e309a2043c0498021066e16e400840198562002c00980170512043c69282bf1a22) (ReplayFast.packedGroup 1 0x11800b01ae00340038023000a000404a8a2d08f227242b68009041226c2000c001000a00340078479099a000c5bf400f8046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20409 : (runProg 6 (evenMask 217) (s20409,get4 s20409 0) p20409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h53 h55 h66 h75 h89 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have good : Claims4 f s20409 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5480,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1463,Z6808,Z1463,Z1463⟩,⟨(R u112 Z2376 112),(R (R (R Z7378 u11 11) u41 41) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3663⟩,⟨⟨Z405,Z5731,Z405,Z405⟩,⟨(R u96 Z1658 96),Z6973,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2748,Z7555,Z2748,Z2748⟩,Z4743⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6120,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1960,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z1960,Z1960⟩,⟨Z3052,(R Z7830 u41 41),Z3052,Z3052⟩,Z5029⟩,⟨⟨Z1195,Z6592,Z1195,Z1195⟩,⟨Z2172,(R Z7278 u10 10),Z2172,Z2172⟩,Z3380,Z5256⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5543,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1533 32),Z6857,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R Z7406 u13 13),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3765⟩,⟨⟨Z648,Z5784,Z648,Z648⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7022,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u55 Z2795 55),Z7649,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4812⟩,⟨⟨Z1036,(R (R (R Z6236 u11 11) u13 13) u75 75),Z1036,Z1036⟩,⟨(R u55 Z1993 55),(R (R Z7192 u10 10) u13 13),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3141,Z5072⟩,⟨⟨(R u96 Z1241 96),Z6704,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2239 u75 75),(R (R (R Z7306 u11 11) u13 13) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3460,Z5302⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5581,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u32 Z1578 32),(R (R (R Z6901 u10 10) u11 11) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2473 112),(R Z7431 u13 13),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3829⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5839,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1853,(R (R Z7058 u11 11) u75 75),Z1853,Z1853⟩,⟨(R Z2891 u119 119),Z7681,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z4881⟩,⟨⟨Z1101,(R (R Z6288 u11 11) u75 75),Z1101,Z1101⟩,⟨(R u48 Z2044 48),(R Z7218 u10 10),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3206,Z5130⟩,⟨⟨(R u25 Z1312 25),(R Z6751 u10 10),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2275 112),(R (R Z7327 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3512,Z5356⟩⟩,⟨⟨⟨Z346,Z5680,Z346,Z346⟩,⟨(R u32 Z1638 32),(R (R Z6923 u11 11) u75 75),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7482 u13 13),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3870⟩,⟨⟨Z894,(R Z5964 u10 10),Z894,Z894⟩,⟨(R (R Z1919 u69 69) u97 97),Z7129,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2995 u121 121),(R Z7776 u41 41),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4935⟩,⟨⟨Z1142,Z6432,Z1142,Z1142⟩,⟨Z2110,(R Z7257 u10 10),Z2110,Z2110⟩,(R u112 (R u96 Z3306 96) 112),Z5172⟩,⟨⟨(R Z1408 u89 89),(R (R (R Z6772 u11 11) u41 41) u75 75),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2338,(R (R Z7356 u11 11) u75 75),Z2338,Z2338⟩,Z3619,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5524,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1501,Z6821,Z1501,Z1501⟩,⟨(R u112 Z2387 112),(R (R Z7385 u11 11) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3708⟩,⟨⟨Z501,Z5751,Z501,Z501⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6977,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7569,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4752⟩,⟨⟨(R u115 Z980 115),Z6160,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1970,(R (R (R Z7178 u10 10) u11 11) u75 75),Z1970,Z1970⟩,⟨Z3080,Z7852,Z3080,Z3080⟩,Z5038⟩,⟨⟨Z1201,Z6600,Z1201,Z1201⟩,⟨Z2185,(R Z7290 u10 10),Z2185,Z2185⟩,Z3395,Z5271⟩⟩,⟨⟨⟨Z185,Z5549,Z185,Z185⟩,⟨(R u96 Z1547 96),(R Z6866 u41 41),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),(R Z7411 u13 13),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3773⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5801,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u115 Z1808 115),(R (R Z7038 u10 10) u13 13),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7653 u41 41),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z4824⟩,⟨⟨Z1040,(R (R Z6254 u11 11) u75 75),Z1040,Z1040⟩,⟨Z2014,(R (R Z7199 u10 10) u13 13),Z2014,Z2014⟩,(R Z3154 u121 121),Z5080⟩,⟨⟨(R u25 Z1255 25),(R Z6716 u13 13),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2243 48),(R (R Z7311 u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3488,Z5329⟩⟩,⟨⟨⟨Z289,Z5586,Z289,Z289⟩,⟨(R u32 Z1582 32),(R Z6907 u10 10),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2478 112),(R Z7448 u13 13),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3854⟩,⟨⟨(R Z773 u75 75),Z5852,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1860,(R (R Z7062 u11 11) u75 75),Z1860,Z1860⟩,⟨(R u49 Z2904 49),Z7740,(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z4888⟩,⟨⟨Z1122,(R Z6304 u13 13),Z1122,Z1122⟩,⟨(R u48 Z2050 48),(R Z7230 u10 10),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u55 Z3222 55),Z5137⟩,⟨⟨Z1349,(R (R Z6757 u10 10) u41 41),Z1349,Z1349⟩,⟨Z2295,(R (R Z7333 u11 11) u75 75),Z2295,Z2295⟩,Z3519,Z5362⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5687,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1644 96),(R (R Z6929 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2646,Z7492,Z2646,Z2646⟩,Z3877⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6008,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1924,Z7142,Z1924,Z1924⟩,⟨Z2999,Z7786,Z2999,Z2999⟩,Z4971⟩,⟨⟨Z1147,Z6472,Z1147,Z1147⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7263 u10 10),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3322,Z5181⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R (R Z6777 u11 11) u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2343,(R (R Z7362 u11 11) u75 75),Z2343,Z2343⟩,Z3635,Z5399⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5530,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1512,Z6840,Z1512,Z1512⟩,⟨Z2401,(R (R Z7390 u11 11) u75 75),Z2401,Z2401⟩,Z3733⟩,⟨⟨(R u66 Z505 66),Z5765,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u66 Z1753 66),(R Z7002 u41 41),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2775,(R Z7598 u41 41),Z2775,Z2775⟩,Z4764⟩,⟨⟨Z993,(R (R (R Z6172 u10 10) u11 11) u75 75),Z993,Z993⟩,⟨Z1974,(R (R (R Z7182 u10 10) u11 11) u75 75),Z1974,Z1974⟩,Z3099,Z5046⟩,⟨⟨(R u32 Z1216 32),(R Z6648 u41 41),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2217,(R (R (R Z7294 u11 11) u13 13) u75 75),Z2217,Z2217⟩,Z3434,Z5288⟩⟩,⟨⟨⟨Z247,Z5564,Z247,Z247⟩,⟨(R u96 Z1557 96),Z6883,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2435 112),(R Z7418 u13 13),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3799⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5817,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1822,(R Z7045 u10 10),Z1822,Z1822⟩,⟨Z2840,(R Z7660 u41 41),Z2840,Z2840⟩,Z4861⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z6265 u11 11) u41 41) u75 75),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2024 u119 119),(R Z7203 u10 10),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3163,Z5087⟩,⟨⟨(R u25 Z1261 25),(R Z6724 u41 41),(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R u48 Z2253 48),(R (R Z7318 u11 11) u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3496,Z5333⟩⟩,⟨⟨⟨Z293,Z5628,Z293,Z293⟩,⟨(R u96 Z1601 96),(R Z6911 u10 10),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2484 112),(R Z7455 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3861⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5869,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1870,Z7086,Z1870,Z1870⟩,⟨Z2956,Z7747,Z2956,Z2956⟩,Z4907⟩,⟨⟨Z1128,(R Z6340 u13 13),Z1128,Z1128⟩,⟨(R u112 Z2065 112),(R Z7235 u10 10),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3253,Z5153⟩,⟨⟨(R Z1355 u89 89),(R Z6763 u10 10),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2328,(R (R Z7337 u11 11) u75 75),Z2328,Z2328⟩,Z3561,Z5372⟩⟩,⟨⟨⟨Z378,Z5702,Z378,Z378⟩,⟨(R u96 Z1649 96),(R Z6936 u13 13),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7532 u41 41),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3881⟩,⟨⟨(R u66 Z921 66),(R Z6036 u10 10),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1943,Z7150,Z1943,Z1943⟩,⟨Z3018,Z7803,Z3018,Z3018⟩,Z4977⟩,⟨⟨(R u55 Z1164 55),Z6548,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2164,(R Z7267 u10 10),Z2164,Z2164⟩,Z3333,Z5200⟩,⟨⟨(R u32 Z1426 32),(R Z6783 u13 13),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2347,(R (R Z7369 u11 11) u75 75),Z2347,Z2347⟩,Z3644,Z5406⟩⟩⟩,⟨⟨⟨⟨Z159,Z5538,Z159,Z159⟩,⟨Z1516,(R Z6849 u41 41),Z1516,Z1516⟩,⟨(R u48 Z2407 48),(R Z7398 u13 13),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3759⟩,⟨⟨(R Z613 u75 75),Z5772,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1770,Z7010,Z1770,Z1770⟩,⟨(R (R Z2782 u114 114) u117 117),Z7643,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4774⟩,⟨⟨Z1015,(R Z6212 u10 10),Z1015,Z1015⟩,⟨Z1978,(R (R (R Z7187 u10 10) u11 11) u75 75),Z1978,Z1978⟩,Z3109,Z5061⟩,⟨⟨(R u96 Z1229 96),Z6668,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2229,(R (R (R Z7299 u11 11) u13 13) u75 75),Z2229,Z2229⟩,Z3451,Z5292⟩⟩,⟨⟨⟨Z267,Z5571,Z267,Z267⟩,⟨(R u96 Z1561 96),Z6892,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2465 48),(R Z7424 u13 13),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3821⟩,⟨⟨Z720,Z5832,Z720,Z720⟩,⟨Z1834,(R (R (R Z7053 u11 11) u13 13) u75 75),Z1834,Z1834⟩,⟨Z2879,(R Z7668 u41 41),Z2879,Z2879⟩,Z4875⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R Z6272 u11 11) u75 75),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z2030,(R Z7210 u10 10),Z2030,Z2030⟩,Z3189,Z5109⟩,⟨⟨(R u25 (R u9 Z1273 9) 25),(R Z6733 u13 13),(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u48 Z2261 48),(R (R Z7323 u11 11) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3505,Z5337⟩⟩,⟨⟨⟨Z309,Z5668,Z309,Z309⟩,⟨(R u96 Z1607 96),(R (R (R Z6917 u11 11) u13 13) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z7460 u13 13),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3865⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5874,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7109,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2965,Z7767,Z2965,Z2965⟩,Z4923⟩,⟨⟨Z1134,Z6384,Z1134,Z1134⟩,⟨(R u112 Z2073 112),(R (R Z7250 u10 10) u41 41),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5165⟩,⟨⟨Z1360,(R (R Z6767 u11 11) u75 75),Z1360,Z1360⟩,⟨Z2334,(R (R Z7342 u11 11) u75 75),Z2334,Z2334⟩,Z3608,Z5389⟩⟩,⟨⟨⟨Z389,Z5713,Z389,Z389⟩,⟨(R u96 Z1654 96),Z6950,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u115 Z2664 115),Z7537,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4733⟩,⟨⟨Z936,(R Z6104 u10 10),Z936,Z936⟩,⟨Z1956,Z7161,Z1956,Z1956⟩,⟨(R u115 Z3030 115),Z7816,(R u115 Z3030 115),(R u115 Z3030 115)⟩,Z5015⟩,⟨⟨Z1177,Z6568,Z1177,Z1177⟩,⟨Z2168,(R (R Z7273 u10 10) u41 41),Z2168,Z2168⟩,Z3352,Z5231⟩,⟨⟨(R u96 Z1440 96),(R Z6792 u13 13),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2360 48),(R (R Z7374 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3656,Z5414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5505,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1466,Z6816,Z1466,Z1466⟩,⟨(R u112 Z2377 112),(R (R (R Z7380 u11 11) u41 41) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3665⟩,⟨⟨(R u66 Z496 66),Z5743,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1712,Z6974,Z1712,Z1712⟩,⟨Z2749,Z7556,Z2749,Z2749⟩,Z4744⟩,⟨⟨Z967,(R Z6144 u41 41),Z967,Z967⟩,⟨Z1962,(R (R (R Z7174 u10 10) u11 11) u75 75),Z1962,Z1962⟩,⟨Z3054,(R Z7831 u41 41),Z3054,Z3054⟩,Z5032⟩,⟨⟨(R Z1196 u119 119),Z6596,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2182,(R Z7280 u10 10),Z2182,Z2182⟩,Z3385,Z5257⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5544,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u32 Z1534 32),Z6861,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R Z7408 u13 13),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3767⟩,⟨⟨Z654,Z5785,Z654,Z654⟩,⟨Z1796,Z7030,Z1796,Z1796⟩,⟨(R u55 Z2796 55),Z7650,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4816⟩,⟨⟨Z1037,(R (R Z6240 u11 11) u75 75),Z1037,Z1037⟩,⟨(R u55 Z1996 55),(R (R Z7193 u10 10) u13 13),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3147,Z5074⟩,⟨⟨(R u96 Z1242 96),Z6708,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2240 u75 75),(R (R Z7307 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3463,Z5309⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5582,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 Z1579 32),(R (R Z6902 u10 10) u13 13),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2474 112),(R Z7432 u13 13),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3831⟩,⟨⟨(R Z749 u11 11),Z5841,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1854,(R (R Z7059 u11 11) u75 75),Z1854,Z1854⟩,⟨(R u49 Z2895 49),(R Z7734 u41 41),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4882⟩,⟨⟨Z1102,(R (R Z6290 u11 11) u75 75),Z1102,Z1102⟩,⟨(R u48 Z2045 48),(R (R Z7220 u10 10) u41 41),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3207,Z5131⟩,⟨⟨(R u25 Z1316 25),(R Z6752 u10 10),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2280 112),(R (R Z7329 u11 11) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3514,Z5359⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5683,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1640 32),(R (R Z6924 u11 11) u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R u115 Z2626 115) u119 119),(R Z7486 u13 13),(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩,Z3873⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z5968 u11 11) u75 75),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7130 u41 41),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7779 u41 41),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4938⟩,⟨⟨Z1144,Z6440,Z1144,Z1144⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7258 u10 10) u41 41),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u112 (R u96 Z3309 96) 112),Z5174⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R Z6773 u11 11) u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2339,(R (R Z7357 u11 11) u75 75),Z2339,Z2339⟩,Z3620,Z5395⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5525,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1502,(R Z6822 u41 41),Z1502,Z1502⟩,⟨(R u112 Z2388 112),(R (R Z7386 u11 11) u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3715⟩,⟨⟨(R u66 Z502 66),Z5760,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6981,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7576,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4758⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6164,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1971,(R (R (R Z7179 u10 10) u11 11) u75 75),Z1971,Z1971⟩,Z3081,Z5040⟩,⟨⟨(R u32 Z1206 32),Z6608,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2188,(R Z7291 u10 10),Z2188,Z2188⟩,Z3399,Z5273⟩⟩,⟨⟨⟨Z186,Z5558,Z186,Z186⟩,⟨(R u96 Z1548 96),(R Z6867 u41 41),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),(R Z7413 u13 13),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3774⟩,⟨⟨(R Z667 u73 73),Z5813,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7041 u10 10),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7654,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z4830⟩,⟨⟨Z1041,(R (R Z6260 u11 11) u75 75),Z1041,Z1041⟩,⟨Z2016,(R (R Z7200 u10 10) u13 13),Z2016,Z2016⟩,(R (R Z3156 u117 117) u121 121),Z5081⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),Z6718,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u48 Z2247 48),(R (R Z7312 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3489,Z5330⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5597,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1598,(R Z6908 u10 10),Z1598,Z1598⟩,⟨(R u112 Z2479 112),(R Z7450 u13 13),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3855⟩,⟨⟨Z774,Z5857,Z774,Z774⟩,⟨Z1865,(R (R Z7065 u11 11) u75 75),Z1865,Z1865⟩,⟨(R u49 (R u25 Z2908 25) 49),Z7742,(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,Z4899⟩,⟨⟨Z1124,(R Z6316 u13 13),Z1124,Z1124⟩,⟨(R u112 Z2058 112),(R (R Z7231 u10 10) u41 41),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3234,Z5149⟩,⟨⟨Z1351,(R Z6758 u10 10),Z1351,Z1351⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z7334 u11 11) u75 75),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,Z3521,Z5363⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5691,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1645 96),(R (R Z6931 u11 11) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2647,Z7503,Z2647,Z2647⟩,Z3878⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6012,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1930,Z7143,Z1930,Z1930⟩,⟨Z3005,Z7794,Z3005,Z3005⟩,Z4972⟩,⟨⟨Z1148,Z6476,Z1148,Z1148⟩,⟨Z2136,(R Z7264 u10 10),Z2136,Z2136⟩,Z3326,Z5188⟩,⟨⟨(R u32 Z1418 32),(R (R Z6778 u11 11) u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2344,(R (R (R Z7363 u11 11) u41 41) u75 75),Z2344,Z2344⟩,Z3639,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5533,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1513 u89 89),(R Z6841 u41 41),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2403 48),(R (R Z7391 u11 11) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3741⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5766,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u66 Z1756 66),Z7003,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2776,Z7610,Z2776,Z2776⟩,Z4766⟩,⟨⟨Z999,(R Z6180 u10 10),Z999,Z999⟩,⟨Z1975,(R (R (R Z7183 u10 10) u11 11) u75 75),Z1975,Z1975⟩,Z3103,Z5052⟩,⟨⟨(R u32 Z1218 32),(R Z6652 u41 41),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2218,(R (R (R Z7295 u11 11) u13 13) u75 75),Z2218,Z2218⟩,Z3436,Z5289⟩⟩,⟨⟨⟨Z261,Z5565,Z261,Z261⟩,⟨(R u96 Z1558 96),(R Z6884 u10 10),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),(R Z7420 u13 13),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3810⟩,⟨⟨(R Z695 u13 13),Z5819,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1828,(R (R Z7046 u10 10) u41 41),Z1828,Z1828⟩,⟨(R u55 Z2841 55),Z7661,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z4862⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z6266 u11 11) u41 41) u75 75),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2026 u119 119),(R Z7206 u10 10),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3179,Z5101⟩,⟨⟨(R u25 (R u9 Z1264 9) 25),Z6726,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u48 Z2254 48),(R (R Z7319 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3498,Z5334⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5649,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1602 96),(R Z6912 u10 10),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2487 112),(R Z7456 u13 13),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3862⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5870,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R Z7100 u41 41),Z1871,Z1871⟩,⟨Z2958,Z7758,Z2958,Z2958⟩,Z4913⟩,⟨⟨Z1129,(R Z6344 u13 13),Z1129,Z1129⟩,⟨(R u112 Z2067 112),(R Z7236 u10 10),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3260,Z5155⟩,⟨⟨(R Z1357 u89 89),(R (R (R Z6764 u11 11) u13 13) u75 75),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2331,(R (R Z7338 u11 11) u75 75),Z2331,Z2331⟩,Z3564,Z5374⟩⟩,⟨⟨⟨Z379,Z5704,Z379,Z379⟩,⟨(R u96 Z1650 96),(R Z6937 u13 13),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u115 Z2659 115),Z7533,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3882⟩,⟨⟨(R u66 Z923 66),(R (R Z6038 u11 11) u75 75),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1951,Z7151,Z1951,Z1951⟩,⟨(R Z3020 u51 51),Z7805,(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z5001⟩,⟨⟨(R u55 Z1167 55),Z6552,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2165,(R Z7269 u10 10),Z2165,Z2165⟩,Z3335,Z5202⟩,⟨⟨(R u32 Z1430 32),(R Z6784 u13 13),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7370 u11 11) u41 41) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3645,Z5407⟩⟩⟩,⟨⟨⟨⟨Z160,Z5539,Z160,Z160⟩,⟨(R Z1517 u89 89),Z6850,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2408 48),(R Z7401 u13 13),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3760⟩,⟨⟨(R Z614 u75 75),Z5775,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7017 u41 41),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7644,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4780⟩,⟨⟨Z1017,(R Z6216 u10 10),Z1017,Z1017⟩,⟨Z1984,(R (R Z7188 u10 10) u13 13),Z1984,Z1984⟩,(R Z3127 u53 53),Z5066⟩,⟨⟨(R u96 Z1235 96),Z6672,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),Z2236,Z2236⟩,Z3452,Z5296⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5574,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1572,(R Z6894 u41 41),Z1572,Z1572⟩,⟨(R u48 Z2469 48),(R Z7425 u13 13),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3823⟩,⟨⟨Z721,Z5833,Z721,Z721⟩,⟨Z1843,(R (R Z7054 u11 11) u75 75),Z1843,Z1843⟩,⟨Z2882,(R Z7670 u41 41),Z2882,Z2882⟩,Z4876⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R Z6274 u11 11) u75 75),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u48 Z2035 48),(R Z7212 u10 10),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3190,Z5113⟩,⟨⟨(R u25 (R Z1276 u17 17) 25),Z6740,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u112 Z2269 112),(R (R Z7324 u11 11) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3506,Z5338⟩⟩,⟨⟨⟨Z310,Z5669,Z310,Z310⟩,⟨(R u96 Z1608 96),(R (R Z6918 u11 11) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7476 u13 13),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3866⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5930,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7110,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2970 u50 50),Z7768,(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z4929⟩,⟨⟨Z1137,Z6404,Z1137,Z1137⟩,⟨(R u112 Z2074 112),(R Z7251 u10 10),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5166⟩,⟨⟨(R u25 Z1375 25),(R (R Z6769 u11 11) u75 75),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2335,(R (R Z7353 u11 11) u75 75),Z2335,Z2335⟩,Z3613,Z5390⟩⟩,⟨⟨⟨Z400,Z5714,Z400,Z400⟩,⟨(R u96 Z1655 96),(R Z6952 u41 41),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2671,Z7538,Z2671,Z2671⟩,Z4734⟩,⟨⟨Z941,(R (R Z6108 u11 11) u75 75),Z941,Z941⟩,⟨Z1957,Z7165,Z1957,Z1957⟩,⟨(R u115 Z3033 115),Z7817,(R u115 Z3033 115),(R u115 Z3033 115)⟩,Z5017⟩,⟨⟨Z1185,Z6572,Z1185,Z1185⟩,⟨Z2169,(R (R Z7275 u10 10) u41 41),Z2169,Z2169⟩,Z3357,Z5234⟩,⟨⟨(R u96 Z1450 96),Z6793,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),(R (R Z7375 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3658,Z5416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5508,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u25 Z1484 25),Z6819,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u112 Z2385 112),(R (R (R Z7381 u11 11) u41 41) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3668⟩,⟨⟨Z497,Z5747,Z497,Z497⟩,⟨Z1723,(R Z6975 u41 41),Z1723,Z1723⟩,⟨Z2750,Z7566,Z2750,Z2750⟩,Z4745⟩,⟨⟨(R u115 Z969 115),Z6148,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1966,(R (R (R Z7175 u10 10) u11 11) u75 75),Z1966,Z1966⟩,⟨Z3077,Z7836,Z3077,Z3077⟩,Z5035⟩,⟨⟨(R Z1198 u119 119),Z6597,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2183,(R Z7282 u10 10),Z2183,Z2183⟩,Z3393,Z5269⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5547,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u32 Z1535 32),(R Z6863 u41 41),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),(R Z7409 u13 13),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3769⟩,⟨⟨Z660,Z5787,Z660,Z660⟩,⟨(R u115 Z1797 115),Z7036,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u55 Z2797 55),Z7651,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4819⟩,⟨⟨Z1038,(R (R Z6244 u11 11) u75 75),Z1038,Z1038⟩,⟨Z2007,(R (R Z7196 u10 10) u13 13),Z2007,Z2007⟩,(R (R Z3152 u117 117) u121 121),Z5076⟩,⟨⟨(R u96 Z1244 96),Z6712,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2241 u75 75),(R (R Z7308 u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3465,Z5312⟩⟩,⟨⟨⟨Z287,Z5583,Z287,Z287⟩,⟨(R u32 Z1580 32),(R Z6903 u10 10),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),(R Z7444 u13 13),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3832⟩,⟨⟨Z765,Z5848,Z765,Z765⟩,⟨Z1856,(R (R Z7060 u11 11) u75 75),Z1856,Z1856⟩,⟨(R u49 Z2898 49),Z7735,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z4885⟩,⟨⟨Z1105,(R (R Z6292 u11 11) u75 75),Z1105,Z1105⟩,⟨(R u48 Z2047 48),(R Z7228 u10 10),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3208,Z5134⟩,⟨⟨(R Z1333 u10 10),(R Z6755 u10 10),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2285 112),(R (R Z7330 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3515,Z5360⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5685,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1642 32),(R (R (R Z6925 u11 11) u41 41) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2628,(R Z7487 u13 13),Z2628,Z2628⟩,Z3874⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5992,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7136,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7780 u41 41),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4950⟩,⟨⟨Z1145,Z6444,Z1145,Z1145⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7259 u10 10),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R u112 (R u96 Z3310 96) 112),Z5177⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R (R Z6774 u11 11) u75 75),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2340,(R (R Z7359 u11 11) u75 75),Z2340,Z2340⟩,Z3632,Z5396⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5526,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1507,Z6824,Z1507,Z1507⟩,⟨(R u112 Z2389 112),(R (R Z7387 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3716⟩,⟨⟨(R u66 Z503 66),Z5761,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6992,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7588,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4760⟩,⟨⟨Z989,Z6168,Z989,Z989⟩,⟨Z1972,(R (R (R Z7180 u10 10) u11 11) u75 75),Z1972,Z1972⟩,Z3092,Z5041⟩,⟨⟨(R u32 Z1209 32),Z6624,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,(R Z7292 u10 10),Z2189,Z2189⟩,Z3432,Z5275⟩⟩,⟨⟨⟨Z187,Z5562,Z187,Z187⟩,⟨(R u96 Z1549 96),(R Z6868 u41 41),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),(R Z7414 u13 13),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3793⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5815,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1818,(R Z7043 u10 10),Z1818,Z1818⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7655,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z4848⟩,⟨⟨Z1042,(R (R Z6262 u11 11) u75 75),Z1042,Z1042⟩,⟨Z2018,(R (R Z7201 u10 10) u13 13),Z2018,Z2018⟩,(R (R Z3157 u117 117) u121 121),Z5082⟩,⟨⟨(R u25 Z1258 25),Z6719,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R u48 Z2248 48),(R (R (R Z7313 u11 11) u41 41) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3491,Z5331⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5616,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u96 Z1599 96),(R Z6909 u10 10),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),(R Z7451 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3859⟩,⟨⟨(R Z775 u75 75),Z5858,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1866,(R (R Z7066 u11 11) u75 75),Z1866,Z1866⟩,⟨(R u49 (R u25 Z2911 25) 49),Z7743,(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,Z4900⟩,⟨⟨Z1125,(R (R Z6324 u13 13) u41 41),Z1125,Z1125⟩,⟨(R u112 Z2061 112),(R Z7232 u10 10),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3249,Z5150⟩,⟨⟨Z1353,(R Z6759 u10 10),Z1353,Z1353⟩,⟨Z2326,(R (R Z7335 u11 11) u75 75),Z2326,Z2326⟩,Z3524,Z5369⟩⟩,⟨⟨⟨Z354,Z5692,Z354,Z354⟩,⟨(R u96 Z1647 96),(R Z6932 u13 13),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2648,Z7522,Z2648,Z2648⟩,Z3879⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z6020,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1931,(R Z7145 u41 41),Z1931,Z1931⟩,⟨Z3006,Z7796,Z3006,Z3006⟩,Z4973⟩,⟨⟨Z1160,Z6488,Z1160,Z1160⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R Z7265 u10 10) u41 41),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3328,Z5189⟩,⟨⟨(R u32 Z1419 32),(R Z6779 u13 13),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2345,(R (R Z7364 u11 11) u75 75),Z2345,Z2345⟩,Z3641,Z5404⟩⟩⟩,⟨⟨⟨⟨Z141,Z5534,Z141,Z141⟩,⟨(R Z1514 u89 89),Z6843,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7395 u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3756⟩,⟨⟨(R Z590 u11 11),Z5767,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7004,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2780,(R Z7612 u41 41),Z2780,Z2780⟩,Z4767⟩,⟨⟨Z1005,(R Z6196 u10 10),Z1005,Z1005⟩,⟨Z1976,(R (R (R Z7185 u10 10) u11 11) u75 75),Z1976,Z1976⟩,Z3105,Z5053⟩,⟨⟨(R u32 Z1219 32),Z6656,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2226,(R (R (R Z7297 u11 11) u13 13) u75 75),Z2226,Z2226⟩,Z3437,Z5290⟩⟩,⟨⟨⟨Z262,Z5566,Z262,Z262⟩,⟨(R u96 Z1559 96),(R (R Z6885 u11 11) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),(R Z7421 u13 13),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3813⟩,⟨⟨(R Z697 u10 10),Z5825,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1830,(R Z7047 u10 10),Z1830,Z1830⟩,⟨Z2866,Z7664,Z2866,Z2866⟩,Z4864⟩,⟨⟨Z1070,(R (R (R Z6267 u11 11) u41 41) u75 75),Z1070,Z1070⟩,⟨(R Z2028 u119 119),(R (R Z7208 u10 10) u41 41),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3182,Z5107⟩,⟨⟨(R u25 (R u9 Z1266 9) 25),(R Z6731 u10 10),(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u48 Z2255 48),(R (R Z7320 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3500,Z5335⟩⟩,⟨⟨⟨Z300,Z5652,Z300,Z300⟩,⟨(R u96 Z1605 96),(R Z6915 u10 10),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7458 u13 13),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3863⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5871,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7105,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2959,Z7761,Z2959,Z2959⟩,Z4914⟩,⟨⟨Z1130,(R Z6348 u13 13),Z1130,Z1130⟩,⟨(R u112 Z2070 112),(R Z7248 u10 10),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3262 u119 119),Z5156⟩,⟨⟨(R Z1358 u89 89),(R (R Z6765 u11 11) u75 75),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2332,(R (R Z7340 u11 11) u75 75),Z2332,Z2332⟩,Z3572,Z5376⟩⟩,⟨⟨⟨Z380,Z5706,Z380,Z380⟩,⟨(R u96 Z1651 96),(R Z6940 u13 13),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u115 Z2662 115),Z7534,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3883⟩,⟨⟨(R u66 Z926 66),Z6084,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1953,(R Z7152 u41 41),Z1953,Z1953⟩,⟨(R Z3021 u51 51),Z7807,(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z5013⟩,⟨⟨(R u55 Z1168 55),Z6560,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2166,(R Z7270 u10 10),Z2166,Z2166⟩,Z3337,Z5206⟩,⟨⟨(R u32 Z1431 32),(R Z6787 u13 13),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2350 48),(R (R Z7371 u11 11) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3649,Z5408⟩⟩⟩,⟨⟨⟨⟨Z161,Z5540,Z161,Z161⟩,⟨(R Z1518 u89 89),Z6854,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2409 48),(R Z7402 u13 13),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3761⟩,⟨⟨(R Z616 u75 75),Z5776,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7019 u41 41),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7645 u41 41),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4785⟩,⟨⟨Z1018,(R Z6224 u10 10),Z1018,Z1018⟩,⟨(R u55 Z1989 55),(R (R Z7189 u10 10) u13 13),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R Z3130 u53 53),Z5067⟩,⟨⟨(R u96 Z1236 96),Z6680,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2237 u75 75),(R (R (R Z7301 u11 11) u13 13) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3456,Z5299⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5575,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1575 32),Z6895,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2471 48),(R Z7428 u13 13),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3827⟩,⟨⟨Z723,Z5836,Z723,Z723⟩,⟨Z1844,(R (R Z7055 u11 11) u75 75),Z1844,Z1844⟩,⟨(R Z2887 u119 119),Z7673,(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z4879⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z6276 u11 11) u75 75),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u48 Z2038 48),(R Z7214 u10 10),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3192,Z5114⟩,⟨⟨Z1307,(R (R (R Z6748 u10 10) u11 11) u75 75),Z1307,Z1307⟩,⟨(R u112 Z2273 112),(R (R (R Z7325 u11 11) u41 41) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3509,Z5339⟩⟩,⟨⟨⟨Z320,Z5671,Z320,Z320⟩,⟨(R u32 Z1635 32),(R (R Z6919 u11 11) u75 75),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z7477 u13 13),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3868⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5934,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,(R Z7111 u41 41),Z1899,Z1899⟩,⟨(R (R Z2993 u114 114) u121 121),Z7773,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4931⟩,⟨⟨Z1140,Z6416,Z1140,Z1140⟩,⟨(R u112 Z2076 112),(R Z7255 u10 10),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5168⟩,⟨⟨(R Z1385 u11 11),(R (R Z6770 u11 11) u75 75),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2336,(R (R Z7354 u11 11) u75 75),Z2336,Z2336⟩,Z3616,Z5391⟩⟩,⟨⟨⟨Z403,Z5716,Z403,Z403⟩,⟨(R u96 Z1656 96),Z6962,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2680 u114 114),Z7545,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4737⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6112 u13 13),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1958,Z7170,Z1958,Z1958⟩,⟨(R u115 Z3042 115),(R Z7824 u41 41),(R u115 Z3042 115),(R u115 Z3042 115)⟩,Z5019⟩,⟨⟨Z1186,Z6580,Z1186,Z1186⟩,⟨Z2170,(R (R Z7276 u10 10) u41 41),Z2170,Z2170⟩,Z3372,Z5248⟩,⟨⟨(R u96 Z1452 96),Z6798,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R (R Z7376 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3660,Z5417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5521,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1500,Z6820,Z1500,Z1500⟩,⟨(R u112 Z2386 112),(R (R (R Z7382 u11 11) u41 41) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3670⟩,⟨⟨Z498,Z5748,Z498,Z498⟩,⟨(R (R Z1733 u33 33) u50 50),Z6976,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2754,Z7568,Z2754,Z2754⟩,Z4749⟩,⟨⟨(R u115 Z971 115),Z6152,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1967,(R (R (R Z7176 u10 10) u11 11) u75 75),Z1967,Z1967⟩,⟨Z3078,Z7842,Z3078,Z3078⟩,Z5036⟩,⟨⟨(R Z1199 u119 119),Z6599,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2184,(R Z7286 u10 10),Z2184,Z2184⟩,Z3394,Z5270⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5548,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1546 96),(R Z6864 u41 41),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),(R Z7410 u13 13),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3771⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5788,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u115 Z1799 115),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u55 Z2807 55),Z7652,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4822⟩,⟨⟨Z1039,(R (R Z6248 u11 11) u75 75),Z1039,Z1039⟩,⟨Z2010,(R (R Z7197 u10 10) u13 13),Z2010,Z2010⟩,(R (R Z3153 u117 117) u121 121),Z5078⟩,⟨⟨(R u96 Z1247 96),(R (R Z6715 u11 11) u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2242,(R (R Z7310 u11 11) u75 75),Z2242,Z2242⟩,Z3467,Z5328⟩⟩,⟨⟨⟨Z288,Z5585,Z288,Z288⟩,⟨(R u32 Z1581 32),(R Z6905 u10 10),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2477 112),(R Z7447 u13 13),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3842⟩,⟨⟨Z770,Z5849,Z770,Z770⟩,⟨Z1858,(R (R (R Z7061 u11 11) u41 41) u75 75),Z1858,Z1858⟩,⟨(R u49 (R u25 Z2902 25) 49),Z7736,(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,Z4887⟩,⟨⟨Z1114,(R Z6300 u13 13),Z1114,Z1114⟩,⟨(R u48 Z2048 48),(R Z7229 u10 10),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3210,Z5136⟩,⟨⟨Z1348,(R Z6756 u10 10),Z1348,Z1348⟩,⟨(R u112 Z2287 112),(R (R Z7331 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3517,Z5361⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5686,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1643 96),(R (R Z6926 u11 11) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,(R Z7488 u13 13),Z2645,Z2645⟩,Z3875⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5996,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7138 u41 41),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2998 u114 114),Z7784,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4951⟩,⟨⟨Z1146,Z6448,Z1146,Z1146⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7260 u10 10),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3318,Z5179⟩,⟨⟨(R Z1411 u75 75),(R (R Z6776 u11 11) u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2341,(R (R Z7360 u11 11) u75 75),Z2341,Z2341⟩,Z3633,Z5397⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5529,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1508,Z6827,Z1508,Z1508⟩,⟨(R u112 Z2390 112),(R (R Z7389 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3719⟩,⟨⟨Z504,Z5764,Z504,Z504⟩,⟨Z1749,(R Z6994 u41 41),Z1749,Z1749⟩,⟨Z2774,(R Z7590 u41 41),Z2774,Z2774⟩,Z4762⟩,⟨⟨Z992,(R (R (R Z6170 u10 10) u11 11) u75 75),Z992,Z992⟩,⟨Z1973,(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),Z1973,Z1973⟩,Z3094,Z5043⟩,⟨⟨(R u32 Z1210 32),(R Z6632 u41 41),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2214 u11 11),(R (R (R Z7293 u11 11) u13 13) u75 75),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3433,Z5286⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5563,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1556 96),Z6882,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),(R Z7417 u13 13),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3794⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5816,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1821,(R Z7044 u10 10),Z1821,Z1821⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7657,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z4860⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6264 u11 11) u75 75),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2021,(R Z7202 u10 10),Z2021,Z2021⟩,Z3158,Z5086⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),Z6722,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u48 Z2249 48),(R (R Z7314 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3495,Z5332⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5624,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u96 Z1600 96),(R (R Z6910 u10 10) u41 41),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),(R Z7452 u13 13),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5862,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1869,(R (R Z7067 u11 11) u75 75),Z1869,Z1869⟩,⟨Z2946,Z7746,Z2946,Z2946⟩,Z4903⟩,⟨⟨Z1127,(R Z6328 u13 13),Z1127,Z1127⟩,⟨(R u112 Z2064 112),(R Z7233 u10 10),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3250,Z5151⟩,⟨⟨(R Z1354 u89 89),(R Z6762 u10 10),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2327,(R (R (R Z7336 u11 11) u41 41) u75 75),Z2327,Z2327⟩,Z3525,Z5370⟩⟩,⟨⟨⟨Z377,Z5697,Z377,Z377⟩,⟨(R u96 Z1648 96),(R Z6933 u13 13),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7531,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3880⟩,⟨⟨Z920,Z6024,Z920,Z920⟩,⟨Z1934,Z7146,Z1934,Z1934⟩,⟨Z3009,(R Z7797 u41 41),Z3009,Z3009⟩,Z4975⟩,⟨⟨(R u55 Z1161 55),Z6536,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R Z2162 u10 10),(R Z7266 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3331,Z5192⟩,⟨⟨(R u32 Z1425 32),(R Z6780 u13 13),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2346,(R (R Z7368 u11 11) u75 75),Z2346,Z2346⟩,Z3642,Z5405⟩⟩⟩,⟨⟨⟨⟨Z158,Z5537,Z158,Z158⟩,⟨(R Z1515 u89 89),Z6847,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2406 48),(R (R Z7397 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3758⟩,⟨⟨(R Z591 u10 10),Z5770,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1765,Z7008,Z1765,Z1765⟩,⟨(R (R Z2781 u114 114) u117 117),Z7632,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4768⟩,⟨⟨Z1014,(R (R Z6208 u10 10) u41 41),Z1014,Z1014⟩,⟨Z1977,(R (R (R Z7186 u10 10) u11 11) u75 75),Z1977,Z1977⟩,Z3108,Z5056⟩,⟨⟨(R u32 Z1221 32),Z6664,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2227,(R (R (R Z7298 u11 11) u13 13) u75 75),Z2227,Z2227⟩,Z3439,Z5291⟩⟩,⟨⟨⟨Z263,Z5570,Z263,Z263⟩,⟨(R u96 Z1560 96),Z6889,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2462 48),(R Z7422 u13 13),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3820⟩,⟨⟨Z702,Z5827,Z702,Z702⟩,⟨Z1832,(R Z7051 u10 10),Z1832,Z1832⟩,⟨Z2878,Z7666,Z2878,Z2878⟩,Z4866⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R (R Z6268 u11 11) u41 41) u75 75),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z2029 u119 119),(R Z7209 u10 10),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3184,Z5108⟩,⟨⟨(R u25 (R u9 Z1270 9) 25),(R (R Z6732 u11 11) u75 75),(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u48 Z2259 48),(R (R Z7322 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3501,Z5336⟩⟩,⟨⟨⟨Z308,Z5659,Z308,Z308⟩,⟨(R u96 Z1606 96),(R Z6916 u10 10),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7459 u13 13),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3864⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5872,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7108,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2962,Z7762,Z2962,Z2962⟩,Z4920⟩,⟨⟨Z1131,Z6380,Z1131,Z1131⟩,⟨(R u112 Z2071 112),(R Z7249 u10 10),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3264,Z5164⟩,⟨⟨Z1359,(R (R Z6766 u11 11) u75 75),Z1359,Z1359⟩,⟨Z2333,(R (R Z7341 u11 11) u75 75),Z2333,Z2333⟩,Z3575,Z5381⟩⟩,⟨⟨⟨Z386,Z5707,Z386,Z386⟩,⟨(R u96 Z1652 96),(R Z6944 u13 13),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u115 Z2663 115),Z7536,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3885⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6092,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1955,(R Z7156 u41 41),Z1955,Z1955⟩,⟨(R Z3025 u51 51),Z7815,(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z5014⟩,⟨⟨Z1175,Z6564,Z1175,Z1175⟩,⟨Z2167,(R Z7271 u10 10),Z2167,Z2167⟩,Z3339,Z5225⟩,⟨⟨(R u32 Z1432 32),(R Z6791 u13 13),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2359 48),(R (R Z7372 u11 11) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3651,Z5413⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5541,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1532 32),(R Z6856 u41 41),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),(R Z7405 u13 13),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3763⟩,⟨⟨Z617,Z5777,Z617,Z617⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7020 u41 41),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2786 u114 114),Z7647,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4793⟩,⟨⟨Z1031,(R (R (R Z6234 u11 11) u13 13) u75 75),Z1031,Z1031⟩,⟨Z1990,(R (R Z7190 u10 10) u13 13),Z1990,Z1990⟩,(R Z3131 u53 53),Z5069⟩,⟨⟨(R u96 Z1238 96),Z6684,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2238 u75 75),(R (R (R Z7305 u11 11) u13 13) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3458,Z5301⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5576,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u32 Z1577 32),Z6898,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2472 112),(R Z7429 u13 13),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3828⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5837,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1848,(R (R Z7056 u11 11) u75 75),Z1848,Z1848⟩,⟨(R Z2888 u119 119),Z7679,(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z4880⟩,⟨⟨Z1095,(R (R Z6284 u11 11) u75 75),Z1095,Z1095⟩,⟨(R u48 Z2039 48),(R Z7217 u10 10),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3202,Z5128⟩,⟨⟨(R u25 Z1309 25),(R (R Z6749 u10 10) u13 13),(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u112 Z2274 112),(R (R Z7326 u11 11) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3510,Z5353⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5679,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1636 32),(R (R Z6920 u11 11) u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7481 u13 13),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3869⟩,⟨⟨Z883,Z5942,Z883,Z883⟩,⟨(R (R Z1918 u97 97) u117 117),Z7116,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7774,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4933⟩,⟨⟨Z1141,Z6428,Z1141,Z1141⟩,⟨Z2079,(R Z7256 u10 10),Z2079,Z2079⟩,(R u112 (R u96 Z3300 96) 112),Z5170⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R (R Z6771 u11 11) u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2337,(R (R (R Z7355 u11 11) u41 41) u75 75),Z2337,Z2337⟩,Z3618,Z5393⟩⟩,⟨⟨⟨Z404,Z5728,Z404,Z404⟩,⟨(R u96 Z1657 96),Z6972,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2734,(R Z7547 u41 41),Z2734,Z2734⟩,Z4741⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6116,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1959,Z7172,Z1959,Z1959⟩,⟨(R Z3048 u121 121),(R Z7826 u41 41),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z5028⟩,⟨⟨Z1188,Z6584,Z1188,Z1188⟩,⟨Z2171,(R (R Z7277 u10 10) u41 41),Z2171,Z2171⟩,Z3378,Z5250⟩,⟨⟨(R u96 Z1458 96),Z6805,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7377 u11 11) u41 41) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3661,Z5453⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20409 ok20409)
