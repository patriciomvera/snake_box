import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s31420 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3490125) (lf 1171593) (lf 1171593)) (node (lf 29140480991253) (lf 135250735906934) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 6125057704176870785044) (lf 5436448785) (lf 5436448785)) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 9371702673355143708688) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 1157554860700041298) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 1098976175948988466) (lf 52232641470487) (lf 52232641470487)) (lf 134705544077493)) (node (node (lf 86322065875085) (lf 8043591158634331406380) (lf 86322065875085) (lf 86322065875085)) (node (lf 1056825) (lf 891794099475628052) (lf 1056825) (lf 1056825)) (node (lf 122610245066907) (lf 1107996570953891890) (lf 122610245066907) (lf 122610245066907)) (lf 68727732084797)) (node (node (lf 11342766217) (lf 9372062994310682837068) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 134150754517108) (lf 120410416455883) (lf 120410416455883)) (lf 106390194915959185433296928) (lf 3424537))) (node (node (node (lf 1188989886728896521) (lf 3318163) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101716973625493) (lf 91270270894118) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033618231379) (lf 909834886801031188) (lf 50033618231379) (lf 50033618231379)) (lf 17114734767)) (node (node (lf 30238650343447) (lf 7822230218754297856024) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295844221082) (lf 801718808124735496) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804116164807) (lf 9002758795676143108132) (lf 135804116164807) (lf 135804116164807)) (lf 140204444672183)) (node (node (lf 87421577519247) (lf 9150666019036560490540) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 1098969577939697702) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 1126010970805583942) (lf 6241869901) (lf 6241869901)) (lf 9445872513899808129212)) (node (node (lf 103915460010125) (lf 9372081014206750490710) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 111061815640102) (lf 114912724082829) (lf 114912724082829)) (lf 1925349) (lf 3178789))) (node (node (node (lf 94568470151309) (lf 3178869) (lf 94568470151309) (lf 94568470151309)) (node (lf 93696104730989123407757334) (lf 1157562554194542628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 7231871356900223533078) (lf 46734814781461) (lf 46734814781461)) (lf 1974509)) (node (node (lf 1253401) (lf 9371702681051725103134) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 7305649318299359805448) (lf 16980091067) (lf 16980091067)) (node (lf 5973401625) (lf 9076599816266155704358) (lf 5973401625) (lf 5973401625)) (lf 13872528070710259286072)) (node (node (lf 1319065) (lf 8855337974269622157364) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 675621317495668756) (lf 1630279) (lf 1630279)) (lf 14832738461) (lf 1056895)) (node (node (lf 855780697969049742) (lf 10805690508) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8707800064226900869260) (lf 945863683417456708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 581671) (lf 3195187))) (node (node (node (lf 44533509398537) (lf 3244411) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651826838) (lf 1107993271278157892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 1107996569074843670) (lf 119311307415701) (lf 119311307415701)) (lf 68727597867093)) (node (node (lf 7969822190145161576584) (lf 9371729708147047514152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 1107996568135319560) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 1098989370893828134) (lf 16711884953) (lf 16711884953)) (lf 140204713140459)) (node (node (lf 3691323431) (lf 9371909859828724056118) (lf 3691323431) (lf 3691323431)) (node (lf 12101460473106039095304) (lf 882787999866716182) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 14967070879) (lf 3383707)) (node (node (lf 11879653521) (lf 10805788814) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 1062964970310697042) (lf 113813078204559) (lf 113813078204559)) (lf 1117024664285675688) (lf 3547567)))) (node (node (node (node (lf 1237135) (lf 3162451) (lf 1237135) (lf 1237135)) (node (lf 93091568025198314593337380) (lf 1157516373631746068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 7305658332095684329492) (lf 14027448525) (lf 14027448525)) (lf 132507057627309)) (node (node (lf 1243039680132481045) (lf 7379508356586416799760) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9150418326558640242840) (lf 1157560360003092588) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65427317907527) (lf 945864783734390854) (lf 65427317907527) (lf 65427317907527)) (lf 9150688575524852891828)) (node (node (lf 103914386137229) (lf 9371765739143089799212) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564857) (lf 747680010911137814) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 8707755023276515573828) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672121417788)) (node (node (lf 12416524453) (lf 9372062995410194464846) (lf 12416524453) (lf 12416524453)) (node (lf 119860593524939) (lf 801730903155294244) (lf 119860593524939) (lf 119860593524939)) (lf 2105567) (lf 3375389))) (node (node (node (lf 13490069641) (lf 3473761) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460773) (lf 17248632986) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505596499) (lf 8707754996888236507156) (lf 185823505596499) (lf 185823505596499)) (lf 17114456239)) (node (node (lf 1252047977422454807) (lf 9298113859841822457880) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004372998078618) (lf 945833996200853512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804653068439) (lf 909835987386417188) (lf 135804653068439) (lf 135804653068439)) (lf 135805995245751)) (node (node (lf 122606218076303) (lf 9372080991117006307372) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 891810592150044722) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 9224317901636362715206) (lf 6241820701) (lf 6241820701)) (lf 115457138711704186634616894)) (node (node (lf 846773498580074636) (lf 9372081028500401651824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629963) (lf 1107976777328672806) (lf 130306960629963) (lf 130306960629963)) (lf 1941733) (lf 3309861))) (node (node (node (lf 918828892453732493) (lf 3309941) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642841255) (lf 945847192018108454) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 9002758787979561713686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577896691)) (node (node (lf 48932092846101) (lf 8043555122140730982430) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 7748380183268449107976) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 8707745999584586399782) (lf 8120901705) (lf 8120901705)) (lf 16712130745)) (node (node (lf 160532187643941) (lf 7822347327737772490804) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757857351) (lf 882786900355088404) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 6376087631) (lf 2105599)) (node (node (lf 3288703017) (lf 17248239756) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1126007668512604228) (lf 1695823) (lf 1695823)) (lf 16711983305) (lf 3326259))) (node (node (node (lf 10035389090458612408328) (lf 3416479) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8120639543) (lf 141300801781830) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206549) (lf 1062939682348564516) (lf 134705007206549) (lf 134705007206549)) (lf 1675405039931916340)) (node (node (lf 120409073885339) (lf 9372026945722454507560) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 91268995711014) (lf 12819292335) (lf 12819292335)) (node (lf 67626341195859) (lf 9002956955159259398182) (lf 67626341195859) (lf 67626341195859)) (lf 139105067032763)) (node (node (lf 12282306727) (lf 9371864826031473524794) (lf 12282306727) (lf 12282306727)) (node (lf 13490512069) (lf 1062931984961863702) (lf 13490512069) (lf 13490512069)) (lf 17114587343) (lf 3408145)) (node (node (lf 168228903354419) (lf 97867340562482) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972615) (lf 1099008060980887660) (lf 14966972615) (lf 14966972615)) (lf 2056427) (lf 3260741)))) (node (node (node (node (lf 1630359) (lf 3293523) (lf 1630359) (lf 1630359)) (node (lf 101716973740181) (lf 1157516373765963798) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 9002758786880050085908) (lf 14027432137) (lf 14027432137)) (lf 8855504637150434525356)) (node (node (lf 117110136316053) (lf 9371864802941729341456) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751533025091634) (lf 1157562559697469558) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311441748167) (lf 1126008768829538374) (lf 119311441748167) (lf 119311441748167)) (lf 69827109511255)) (node (node (lf 8117414157133615939732) (lf 8043708252224643252268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548473) (lf 747687707492532260) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675210) (lf 1062960575888064580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067180221)) (node (node (lf 483373) (lf 9298140914424935563348) (lf 483373) (lf 483373)) (node (lf 1679437) (lf 945846091231412260) (lf 1679437) (lf 1679437)) (lf 2105565) (lf 3490077))) (node (node (node (lf 110511187435657) (lf 3244397) (lf 110511187435657) (lf 110511187435657)) (node (lf 9002839869819446395028) (lf 882795697723179044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119861130461395) (lf 1098989369685868564) (lf 119861130461395) (lf 119861130461395)) (lf 139654084542638)) (node (node (lf 118208171548823) (lf 9372062965723380514840) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 1125977981296001032) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 9076689887159191650340) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1117028513516011702)) (node (node (lf 8191210140627843104910) (lf 9298113871936450363438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 891820487754694724) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853205) (lf 9224471024023693590598) (lf 14832853205) (lf 14832853205)) (lf 17114816735)) (node (node (lf 1062952877763625100) (lf 141296774742024) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724033677) (lf 111062620946482) (lf 114912724033677) (lf 114912724033677)) (lf 16443613413) (lf 3424553))) (node (node (node (lf 96217938927759) (lf 3408249) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418967) (lf 111062621102130) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530389) (lf 909834886935248918) (lf 119311307530389) (lf 119311307530389)) (lf 16846348531)) (node (node (lf 84122774184073) (lf 9371765731446508404766) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341815) (lf 9224119709167897591816) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 909835987520634918) (lf 14564384969) (lf 14564384969)) (lf 69827377979483)) (node (node (lf 125906229502117) (lf 9298113875234985246772) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430101703) (lf 1062930885450235924) (lf 14430101703) (lf 14430101703)) (lf 8523604055) (lf 3187075)) (node (node (lf 7583703081) (lf 17248632972) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 1098987170259959878) (lf 114912858300615) (lf 114912858300615)) (lf 16712081577) (lf 3359035))) (node (node (node (lf 114908697043081) (lf 3359103) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 1098987171535028294) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406036) (lf 111061815738406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576213)) (node (node (lf 981886983952629915) (lf 9371729710346070769708) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 13557153932) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439179) (lf 9076861025044543668262) (lf 121510733439179) (lf 121510733439179)) (lf 9372081034555501134042)) (node (node (lf 22542605918217) (lf 9372062984415078187066) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 90170289405988) (lf 14027399365) (lf 14027399365)) (lf 778333) (lf 3178773)) (node (node (lf 133602945179827) (lf 13557153825) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 1126034056791670900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727060930637) (lf 3375433)))) (node (node (node (node (lf 22541666230281) (lf 3359063) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702859460787) (lf 1157540563022135318) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027399313) (lf 7305712375291212873748) (lf 14027399313) (lf 14027399313)) (lf 17114734827)) (node (node (lf 116560313385109) (lf 9372080975723843518480) (lf 116560313385109) (lf 116560313385109)) (node (lf 105015911276699) (lf 675618018558132232) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415255) (lf 7305658340891777351716) (lf 135804250415255) (lf 135804250415255)) (lf 140204444672243)) (node (node (lf 1288081172622204950) (lf 8855401020266358947884) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 1515697) (lf 891803995080278054) (lf 1515697) (lf 1515697)) (node (lf 9224362949183415074970) (lf 945866985710436422) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 139104664395965)) (node (node (lf 11068532865974057410596) (lf 9372062998708729348180) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1495254456089575501) (lf 1125990076326559780) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 1777825) (lf 3440927))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 1157554857613033508) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 891797398681600022) (lf 1744981) (lf 1744981)) (lf 1657395039200706608)) (node (node (lf 12282224791) (lf 9371864809538799108124) (lf 12282224791) (lf 12282224791)) (node (lf 8389107741) (lf 882790198487318536) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 7231925408891845099558) (lf 1777753) (lf 1777753)) (lf 66528305946681)) (node (node (lf 270361) (lf 7822239241346715402292) (lf 270361) (lf 270361)) (node (lf 116561924391109) (lf 1062958373106712646) (lf 116561924391109) (lf 116561924391109)) (node (lf 14832804045) (lf 9076861049233799479378) (lf 14832804045) (lf 14832804045)) (lf 140204310257855)) (node (node (lf 11879702671) (lf 141300801273864) (lf 11879702671) (lf 11879702671)) (node (lf 130305886822541) (lf 1107983374398439474) (lf 130305886822541) (lf 130305886822541)) (lf 16443547813) (lf 3391789))) (node (node (node (lf 13892837519) (lf 3506553) (lf 13892837519) (lf 13892837519)) (node (lf 7010591510958326464662) (lf 891820489163980868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 9002902903167637831702) (lf 134704470319301) (lf 134704470319301)) (lf 16846315699)) (node (node (lf 119309428007061) (lf 9372026940224896368670) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 8707754990291166740488) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 9076689888258703278118) (lf 16711885013) (lf 16711885013)) (lf 1702429936701104186)) (node (node (lf 125356406538405) (lf 9371783759039157452854) (lf 125356406538405) (lf 125356406538405)) (node (lf 40136939708425) (lf 84672462831638) (lf 40136939708425) (lf 40136939708425)) (lf 8523603999) (lf 3449251)) (node (node (lf 11879702673) (lf 135250735890550) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 129755929231468) (lf 114912858267791) (lf 114912858267791)) (lf 136355549839528) (lf 3440961))) (node (node (node (lf 7674638256168252850312) (lf 3473791) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 141301338685522) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 1107976778133979174) (lf 1761367) (lf 1761367)) (lf 136905641205941)) (node (node (lf 1279055281669775380) (lf 7527082324569524437036) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 516153) (lf 135249460822134) (lf 516153) (lf 516153)) (node (lf 121510733373595) (lf 909835988325941298) (lf 121510733373595) (lf 121510733373595)) (lf 9298289549712696230074)) (node (node (lf 101716168335525) (lf 9298113888429124780108) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 108861987078214) (lf 13490495625) (lf 13490495625)) (lf 761945) (lf 3162391)) (node (node (lf 133053122248883) (lf 115459526606930) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965263) (lf 747682210471264276) (lf 7583965263) (lf 7583965263)) (lf 1639378441600868428) (lf 3490121))))) (node (node (node (node (node (lf 1237129) (lf 3539277) (lf 1237129) (lf 1237129)) (node (lf 64324987412517) (lf 141303754113142) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 7305649324896429572116) (lf 7583965257) (lf 7583965257)) (lf 139104127639757)) (node (node (lf 46732801155093) (lf 6641602564839673528336) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 1157559258746617938) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 891820488694218820) (lf 65426781003847) (lf 65426781003847)) (lf 9298276040563618513108)) (node (node (lf 103914386186389) (lf 8855247897879028072492) (lf 103914386186389) (lf 103914386186389)) (node (lf 1056817) (lf 111060607664148) (lf 1056817) (lf 1056817)) (node (lf 138003676356811) (lf 9002956961756329164850) (lf 138003676356811) (lf 138003676356811)) (lf 68727329235005)) (node (node (lf 97318121808009) (lf 9372081008709192351820) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314784459) (lf 135250266144886) (lf 129207314784459) (lf 129207314784459)) (lf 1827037) (lf 3473689))) (node (node (node (lf 1188989886728962057) (lf 3375457) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134702591025317) (lf 108862456938566) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846528083) (lf 9076680871163843870740) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16174932143)) (node (node (lf 47830836387863) (lf 7896017195049270280216) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261234) (lf 882783601417551880) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 118211661586583) (lf 9076545771971115532324) (lf 118211661586583) (lf 118211661586583)) (lf 136905775308983)) (node (node (lf 105014032031895) (lf 9372026947921477763116) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105505) (lf 1107976777194455078) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 8707809067571555745862) (lf 8389369947) (lf 8389369947)) (lf 9445872510601273245884)) (node (node (lf 130304812884133) (lf 9372026973210245202010) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849541) (lf 945847190743040038) (lf 121509793849541) (lf 121509793849541)) (lf 1990885) (lf 3195173))) (node (node (node (lf 112160656195725) (lf 3195253) (lf 112160656195725) (lf 112160656195725)) (node (lf 101717107957927) (lf 1157532867514368038) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158293) (lf 7305658333195195957270) (lf 64327135158293) (lf 64327135158293)) (lf 1974481)) (node (node (lf 13745439023113) (lf 6420241643651337650206) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 7231871349203642138632) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 7305793449980110340134) (lf 5973385289) (lf 5973385289)) (lf 13872528070710125068344)) (node (node (lf 1319057) (lf 9150485879449511854132) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 738671712278970388) (lf 47834058006599) (lf 47834058006599)) (lf 16980353181) (lf 1056893)) (node (node (lf 3288719401) (lf 17248141452) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 1062957273729302596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16712081637) (lf 3227955))) (node (node (node (lf 1225005489071464456) (lf 3309947) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 9076653868811560468630) (lf 111063962533921) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 747687708432056356) (lf 134704738771093) (lf 134704738771093)) (lf 68727597867061)) (node (node (lf 7969822190145161560200) (lf 7379508369780556333096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325103) (lf 82472902688790) (lf 12819325103) (lf 12819325103)) (node (lf 9150562459341049888920) (lf 1107996570148585510) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204713140443)) (node (node (lf 1324087980348211239) (lf 9372026953419035902006) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12101460473106039078920) (lf 891795199121473558) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 14967038159) (lf 3178761)) (node (node (lf 16174686377) (lf 17248239758) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 1098993767329726546) (lf 14966972619) (lf 14966972619)) (lf 1941739) (lf 3178821)))) (node (node (node (node (lf 1368207) (lf 3195219) (lf 1368207) (lf 1368207)) (node (lf 93091568025198314593337364) (lf 1157533965818052628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 909818394126368788) (lf 14027448521) (lf 14027448521)) (lf 139104127393965)) (node (node (lf 1243039680132513813) (lf 7822230214356251344912) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1531963) (lf 1157562559026380908) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 1062958374046236742) (lf 65426780905495) (lf 65426780905495)) (lf 9298262528114529304756)) (node (node (lf 121506572181645) (lf 8043681230626878980140) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564849) (lf 891795198987255830) (lf 1564849) (lf 1564849)) (node (lf 120410684874907) (lf 9002902928456405270596) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792886373586534460)) (node (node (lf 11342749833) (lf 9372081009808703979598) (lf 11342749833) (lf 11342749833)) (node (lf 128656686547147) (lf 882795696448110628) (lf 128656686547147) (lf 128656686547147)) (lf 1826977) (lf 3391773))) (node (node (node (lf 11342651529) (lf 3490145) (lf 11342651529) (lf 11342651529)) (node (lf 134702322458773) (lf 115459526705234) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410953392339) (lf 9002902902068126203924) (lf 120410953392339) (lf 120410953392339)) (lf 139654084772046)) (node (node (lf 1252047979033067543) (lf 9371900836136794882072) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548349) (lf 1062927586512699400) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 7748524313849688014884) (lf 135804116066455) (lf 135804116066455)) (lf 140204310192311)) (node (node (lf 7010483411371519295630) (lf 7379508373079091216430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463857270853) (lf 111062620930098) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 9003074066341757288518) (lf 8389369933) (lf 8389369933)) (lf 14093889002893577273406)) (node (node (lf 1062952877965025444) (lf 9372081032898448162936) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849485) (lf 1125991175838187558) (lf 121509793849485) (lf 121509793849485)) (lf 2007269) (lf 3326245))) (node (node (node (lf 10671497359) (lf 3342709) (lf 10671497359) (lf 10671497359)) (node (lf 105015642841239) (lf 1157554857747251238) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400518164) (lf 9076545764274534137878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16846332147)) (node (node (lf 84628054252200188107210772) (lf 9371729702649489375262) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091053) (lf 8707610875103090622472) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 9002893904764476096550) (lf 5973286937) (lf 5973286937)) (lf 16712114393)) (node (node (lf 160532187676709) (lf 7896161325630509187124) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393167559) (lf 891794099609845780) (lf 118211393167559) (lf 118211393167559)) (lf 8523604059) (lf 2105597)) (node (node (lf 3288702993) (lf 107762945196100) (lf 3288702993) (lf 3288702993)) (node (lf 1504253957957607494) (lf 111063963123782) (lf 1504253957957607494) (lf 1504253957957607494)) (lf 16711983273) (lf 3391797))) (node (node (node (lf 97316511015053) (lf 3441021) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 945864784204152902) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 801732003472228390) (lf 134704470204565) (lf 134704470204565)) (lf 1675407238955171892)) (node (node (lf 120409073901723) (lf 9372080988917983051816) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 97866065477682) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154291458130) (lf 9076743931454231822374) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 140204578857179)) (node (node (lf 12282355879) (lf 9298113878533520130106) (lf 12282355879) (lf 12282355879)) (node (lf 14027399367) (lf 1098960781980893206) (lf 14027399367) (lf 14027399367)) (lf 14966972575) (lf 3440913)) (node (node (lf 168229171789875) (lf 107762945212484) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439662223) (lf 1108015260235645036) (lf 122609439662223) (lf 122609439662223)) (lf 1925323) (lf 3293509)))) (node (node (node (node (lf 1630375) (lf 3342675) (lf 1630375) (lf 1630375)) (node (lf 134702591025331) (lf 1157522970835828758) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 9076545763175022510100) (lf 16174948557) (lf 16174948557)) (lf 9298240007368015970476)) (node (node (lf 117110136348821) (lf 9371900831738748370960) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916399648923) (lf 78074721927176) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415315) (lf 129755929329772) (lf 135804250415315) (lf 135804250415315)) (lf 69827109511223)) (node (node (lf 8117414157133615939724) (lf 7896161321232462676012) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 891802895568650276) (lf 1548465) (lf 1548465)) (node (lf 8191345281055680184474) (lf 1098989372907094084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067049149)) (node (node (lf 163831125229612) (lf 9371927890719907987540) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928820162629) (lf 1062939681543258148) (lf 59928820162629) (lf 59928820162629)) (lf 1810593) (lf 3522845))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 9002857884217955877012) (lf 1157532867380150308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 133055269994707) (lf 1107996568940625940) (lf 133055269994707) (lf 133055269994707)) (lf 139653681889454)) (node (node (lf 12282175639) (lf 9372080980121890029592) (lf 12282175639) (lf 12282175639)) (node (lf 8389107765) (lf 6124985639985762959368) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 9224263839749136498724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1144050661371592886)) (node (node (lf 8191210140627843072142) (lf 9372026949020989390894) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 111063828889668) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 9224480031222948347974) (lf 14832853197) (lf 14832853197)) (lf 17114816703)) (node (node (lf 8707709976289488437388) (lf 1157506477221642248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 945853787812806706) (lf 130306155323533) (lf 130306155323533)) (lf 15906676933) (lf 3522857))) (node (node (node (lf 113810124972175) (lf 3424633) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 1157554858552557618) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785989) (lf 909835986446893078) (lf 121510330785989) (lf 121510330785989)) (lf 16577880275)) (node (node (lf 101715094462613) (lf 9371864810638310735902) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228341807) (lf 7305793433487435923464) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 7748524314949199642662) (lf 16711885015) (lf 16711885015)) (lf 68727731871803)) (node (node (lf 98967590600869) (lf 9371900851529957670964) (lf 98967590600869) (lf 98967590600869)) (node (lf 117661570236615) (lf 1098959682469265428) (lf 117661570236615) (lf 117661570236615)) (lf 6376054815) (lf 3318163)) (node (node (lf 7583703057) (lf 141303083008108) (lf 7583703057) (lf 7583703057)) (node (lf 14027448523) (lf 1107994369514717254) (lf 14027448523) (lf 14027448523)) (lf 16174882985) (lf 3350935))) (node (node (node (lf 114910844559501) (lf 3383707) (lf 114910844559501) (lf 114910844559501)) (node (lf 8120639513) (lf 1098987169387544646) (lf 8120639513) (lf 8120639513)) (node (lf 9002984002601856041108) (lf 945847191548346406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134706483601589)) (node (node (lf 119859250954395) (lf 6715425585324827770924) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325151) (lf 115458251522130) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139091) (lf 9076897053841562697766) (lf 138003542139091) (lf 138003542139091)) (lf 9372081034555501134010)) (node (node (lf 10920724719606218145800) (lf 9371864833728054919240) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455598217) (lf 91269801033766) (lf 114912455598217) (lf 114912455598217)) (lf 778329) (lf 3277077)) (node (node (lf 133603213615283) (lf 13557309582) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 1126035156303298678) (lf 1712209) (lf 1712209)) (lf 68727060930605) (lf 3408201)))) (node (node (node (node (lf 40133852274697) (lf 3424599) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517816152213) (lf 1157554856673509398) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948497) (lf 7748434233061047418900) (lf 16174948497) (lf 16174948497)) (lf 16175161551)) (node (node (lf 116560313417877) (lf 6641602569237720039448) (lf 116560313417877) (lf 116560313417877)) (node (lf 138001528610995) (lf 84671925911560) (lf 138001528610995) (lf 138001528610995)) (node (lf 122609976631495) (lf 909818395200110628) (lf 122609976631495) (lf 122609976631495)) (lf 136905775538391)) (node (node (lf 10551960982613844549654) (lf 9298122878036193493036) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1515681) (lf 111061815623718) (lf 1515681) (lf 1515681)) (node (lf 9224371956382669815962) (lf 1062960576022282310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513900345131228)) (node (node (lf 97318390243469) (lf 9372026971011221946454) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802504260) (lf 801732002666922022) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 2105553) (lf 3473695))) (node (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258023) (lf 1157559255659610148) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972369477) (lf 945840594210144278) (lf 48933972369477) (lf 48933972369477)) (lf 13577380161132188794928)) (node (node (lf 14429708439) (lf 9371900838335818137628) (lf 14429708439) (lf 14429708439)) (node (lf 12685107381) (lf 891797397742075912) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 7305712385186817523750) (lf 5973401685) (lf 5973401685)) (lf 13872528070710259515480)) (node (node (lf 270353) (lf 7896026217641687826484) (lf 270353) (lf 270353)) (node (lf 125358017413317) (lf 1098987170125742150) (lf 125358017413317) (lf 125358017413317)) (lf 16980353237) (lf 17114587327)) (node (node (lf 12819226791) (lf 1157554855733985288) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629901) (lf 1125997772907954226) (lf 130306960629901) (lf 130306960629901)) (lf 15369543845) (lf 3457325))) (node (node (node (lf 13892968591) (lf 3539321) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 1157533969039278148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 9076689879462610255894) (lf 117112149942421) (lf 117112149942421)) (lf 16309182643)) (node (node (lf 6789122479188201341064) (lf 9372062969021915398174) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309023) (lf 9002902895471056437256) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 9224263840848648126502) (lf 14564368537) (lf 14564368537)) (lf 1702428837122097210)) (node (node (lf 125356406571173) (lf 9371846809433940754486) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535120437257) (lf 738672811790598166) (lf 44535120437257) (lf 44535120437257)) (lf 14967070935) (lf 3482023)) (node (node (lf 11879686313) (lf 88520619311124) (lf 11879686313) (lf 11879686313)) (node (lf 14027448463) (lf 134153975742580) (lf 14027448463) (lf 14027448463)) (lf 131956697792680) (lf 3473729))) (node (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 141303083516012) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587207) (lf 1125991176643493926) (lf 48934106587207) (lf 48934106587207)) (lf 136905641074869)) (node (node (lf 10478164998020239958036) (lf 7600869300864496861228) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516145) (lf 137448484077690) (lf 516145) (lf 516145)) (node (lf 138003542139035) (lf 7748524321546269409330) (lf 138003542139035) (lf 138003542139035)) (lf 9372076526007534436538)) (node (node (lf 11342766245) (lf 9371900864724097204300) (lf 11342766245) (lf 11342766245)) (node (lf 14027399305) (lf 13557252238) (lf 14027399305) (lf 14027399305)) (lf 761937) (lf 3211543)) (node (node (lf 133053390684339) (lf 141301338194002) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465169) (lf 891797398547382292) (lf 5436465169) (lf 5436465169)) (lf 1639378441600868396) (lf 3539273))))) (node (node (node (node (node (lf 1368201) (lf 3359055) (lf 1368201) (lf 1368201)) (node (lf 64324987412501) (lf 1157507577538592788) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 6567788569145960087572) (lf 5436416017) (lf 5436416017)) (lf 139104396091621)) (node (node (lf 46732801187861) (lf 8043555114444149587984) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 1157560358258262098) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 945863684222763076) (lf 47834326425623) (lf 47834326425623)) (lf 9298276040563618513076)) (node (node (lf 103914386186381) (lf 9150395803058917769260) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 945837295004172308) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245001371) (lf 909835989533900868) (lf 122610245001371) (lf 122610245001371)) (lf 114852675792889672658419772)) (node (node (lf 11879653541) (lf 9298113889528636407886) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 137449289400442) (lf 129207314800843) (lf 129207314800843)) (lf 1827033) (lf 3490073))) (node (node (node (lf 10268844169) (lf 3408225) (lf 10268844169) (lf 10268844169)) (node (lf 134702591025301) (lf 108861986971718) (lf 134702591025301) (lf 134702591025301)) (node (lf 185823237144659) (lf 909835986312675348) (lf 185823237144659) (lf 185823237144659)) (lf 17114685647)) (node (node (lf 47832447000599) (lf 9371765728147973521432) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 891790800672309256) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164759) (lf 7305712384087305895972) (lf 135804116164759) (lf 135804116164759)) (lf 140204310421719)) (node (node (lf 122606218076311) (lf 9298276000423524368428) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 1125991175703969830) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 9002956972751445442630) (lf 6241869853) (lf 6241869853)) (lf 2089087)) (node (node (lf 130303739076749) (lf 9372063002007264231514) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1062940781054885926) (lf 130305886871749) (lf 130305886871749)) (lf 1990891) (lf 3227941))) (node (node (node (lf 112161729937549) (lf 3228021) (lf 112161729937549) (lf 112161729937549)) (node (lf 135802102669491) (lf 111061815795750) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 909818394260586518) (lf 64327135043605) (lf 64327135043605)) (lf 1974449)) (node (node (lf 31337759301653) (lf 6641602572536254922782) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 7305658325498614562824) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 909834888008990758) (lf 8120901717) (lf 8120901717)) (lf 16712130805)) (node (node (lf 1351717) (lf 7822338320538517733428) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 747678911533727764) (lf 5302198343) (lf 5302198343)) (lf 1826911) (lf 1056889)) (node (node (lf 3288719377) (lf 81373256753172) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 1098986070748332100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175112393) (lf 3277107))) (node (node (node (lf 1225023082331373585) (lf 3342715) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 3825655849) (lf 111063963279430) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206597) (lf 891802896508174372) (lf 134705007206597) (lf 134705007206597)) (lf 68727329169461)) (node (node (lf 102815008792731) (lf 9371765736944066543656) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 10335928460) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 1126010968658100262) (lf 1794139) (lf 1794139)) (lf 139105067229403)) (node (node (lf 100617059377319) (lf 9372062982216054931510) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 111060741898262) (lf 114912455614661) (lf 114912455614661)) (lf 17114587351) (lf 3211529)) (node (node (lf 16174686353) (lf 90170759168036) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 1108000966584483922) (lf 122609439694991) (lf 122609439694991)) (lf 16846266603) (lf 3195205)))) (node (node (node (node (lf 1630351) (lf 3227987) (lf 1630351) (lf 1630351)) (node (lf 93091568025198314593222676) (lf 1157554856539291668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 7748380189865518874644) (lf 16174948559) (lf 16174948559)) (lf 9298240007368016167116)) (node (node (lf 99516339658901) (lf 9371756716550672252944) (lf 99516339658901) (lf 99516339658901)) (node (lf 67624193450035) (lf 1157560360539963508) (lf 67624193450035) (lf 67624193450035)) (node (lf 103367511432038939215151174) (lf 1098987171065266246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9298276040562678857908)) (node (node (lf 121508719730829) (lf 7896125292435443646508) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564833) (lf 91269801017382) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 9076689904751377694788) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245805)) (node (node (lf 6789194545579406164104) (lf 9298122900026426048596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128657491853515) (lf 891802895702868004) (lf 128657491853515) (lf 128657491853515)) (lf 1810649) (lf 3440925))) (node (node (node (lf 13490135177) (lf 3514795) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759972) (lf 141303619993716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605361361107) (lf 9076689878363098628116) (lf 133605361361107) (lf 133605361361107)) (lf 139654084772014)) (node (node (lf 10671562903) (lf 9371909843336049639448) (lf 10671562903) (lf 10671562903)) (node (lf 4094124085) (lf 1098956383531728904) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 8707755005684329529380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144050661371822294)) (node (node (lf 8191075032088930599054) (lf 9371756733043346669614) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 178125984563269) (lf 1098976175009464370) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241755165) (lf 9076861042636729712710) (lf 6241755165) (lf 6241755165)) (lf 14093889002893308837950)) (node (node (lf 1062946280693858444) (lf 141303082745889) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 882803393029505074) (lf 130305886871693) (lf 130305886871693)) (lf 1876165) (lf 3211559))) (node (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 135802505322675) (lf 1098969579348983846) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311307530437) (lf 9224119716864478986262) (lf 119311307530437) (lf 119311307530437)) (lf 16443662547)) (node (node (lf 84628054252200188107210760) (lf 7822230222052832739358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 9002758780282980319240) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 9076680881059448520742) (lf 8120901657) (lf 8120901657)) (lf 9445854497302812229816)) (node (node (lf 99517413531813) (lf 8855392017465150701620) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 111060607680532) (lf 13893181639) (lf 13893181639)) (lf 6376087583) (lf 2105593)) (node (node (lf 7583703085) (lf 107761535819844) (lf 7583703085) (lf 7583703085)) (node (lf 183624750727247) (lf 945864782929084486) (lf 183624750727247) (lf 183624750727247)) (lf 15369576617) (lf 3424565))) (node (node (node (lf 114908697059469) (lf 3473789) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639541) (lf 1157540566243360838) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 882796796765044774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028083)) (node (node (lf 102265185861787) (lf 6641611587432091074604) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325175) (lf 107761670127684) (lf 17114325175) (lf 17114325175)) (node (lf 12765696389844770185298) (lf 9224317884044176670758) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 140204578660539)) (node (node (lf 100067236446375) (lf 9371900854828492554298) (lf 100067236446375) (lf 100067236446375)) (node (lf 14564270279) (lf 1107967981235650582) (lf 14564270279) (lf 14564270279)) (lf 17114587295) (lf 3457297)) (node (node (lf 168229171806259) (lf 141300398669892) (lf 168229171806259) (lf 168229171806259)) (node (lf 13893165199) (lf 1126029658745159788) (lf 13893165199) (lf 13893165199)) (lf 16846250187) (lf 3342661)))) (node (node (node (node (lf 891803995751956616) (lf 3391829) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 103915996995749) (lf 1157533965952270358) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432081) (lf 9224119715764967358484) (lf 14027432081) (lf 14027432081)) (lf 9298226494919463764140)) (node (node (lf 98966516727957) (lf 9372026932528314974224) (lf 98966516727957) (lf 98966516727957)) (node (lf 138001394393267) (lf 747674513084563464) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441748119) (lf 6567788577942053109796) (lf 119311441748119) (lf 119311441748119)) (lf 8121147447)) (node (node (lf 8117414157133615890572) (lf 9298113870836938735660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548449) (lf 801732002532704294) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675162) (lf 1107996572161851460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527069)) (node (node (lf 1417261) (lf 9298239993616737894484) (lf 1417261) (lf 1417261)) (node (lf 59929625468997) (lf 1098968478562287652) (lf 59929625468997) (lf 59929625468997)) (lf 1777873) (lf 3359007))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 9002857885867424645268) (lf 1157533966891794468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133055538430163) (lf 747682210605482006) (lf 133055538430163) (lf 133055538430163)) (lf 1974385)) (node (node (lf 14429659287) (lf 6641602571436743295004) (lf 14429659287) (lf 14429659287)) (node (lf 4094009373) (lf 7305577260705321746440) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 1098989370759610404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1144050111280234678)) (node (node (lf 270367) (lf 9372062977818008420398) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 111063963107398) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353243) (lf 1108000970611015762) (lf 16980353243) (lf 16980353243)) (lf 17114783967)) (node (node (lf 1433647) (lf 1157516372826439688) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1062947378124652594) (lf 130306960629957) (lf 130306960629957)) (lf 15906676901) (lf 3244331))) (node (node (node (lf 113811198713999) (lf 3449251) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505322647) (lf 1157559256599134258) (lf 135802505322647) (lf 135802505322647)) (node (lf 134705007206611) (lf 7748524306153106620438) (lf 134705007206611) (lf 134705007206611)) (lf 16577880243)) (node (node (lf 119307280507029) (lf 9371900839435329765406) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228341791) (lf 909834885995724808) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 8707755006783841157158) (lf 14564384921) (lf 14564384921)) (lf 69827243499579)) (node (node (lf 1026919682631073957) (lf 9372026952319524274228) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 1107966881724022804) (lf 1646665) (lf 1646665)) (lf 8523604047) (lf 3350935)) (node (node (lf 11879702701) (lf 134151224262772) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 1126008768024232006) (lf 114912858300559) (lf 114912858300559)) (lf 16711753897) (lf 3375425))) (node (node (node (lf 7674566190327676371080) (lf 3408255) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 1157559257941311558) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 1062940781860192294) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104933028053)) (node (node (lf 119859250970779) (lf 6862999537914772619308) (lf 119859250970779) (lf 119859250970779)) (node (lf 9371806279240076607646) (lf 129751902683244) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 121510733439131) (lf 7305793456577180106802) (lf 121510733439131) (lf 121510733439131)) (lf 9372081034555501002938)) (node (node (lf 10920724719606218129416) (lf 9372026963314640552008) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270277) (lf 97866870800434) (lf 14564270277) (lf 14564270277)) (lf 778321) (lf 3293461)) (node (node (lf 102266796671155) (lf 13557153921) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465229) (lf 6124994653782087483412) (lf 5436465229) (lf 5436465229)) (lf 62129722466349) (lf 3424585)))) (node (node (node (node (lf 40134926016521) (lf 3359067) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702322573477) (lf 1157559254720086038) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855378520966094717072) (lf 9002812830075578630164) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16175161519)) (node (node (lf 954862087519273109) (lf 7822194189957278826520) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001528610971) (lf 738668413341433864) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068499) (lf 7748380198661611896868) (lf 135804653068499) (lf 135804653068499)) (lf 136905775538359)) (node (node (lf 1288081174635479071) (lf 9371909854331165917228) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 2105529) (lf 945847190608822310) (lf 2105529) (lf 2105529)) (node (lf 1810525) (lf 1098989373041311814) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 130304007577765) (lf 9298276023513268551766) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 882796795959738406) (lf 114912724082885) (lf 114912724082885)) (lf 1712289) (lf 3490079))) (node (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 1157560355171254308) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995625029) (lf 7305649325995941199894) (lf 51132995625029) (lf 51132995625029)) (lf 1657395039200477232)) (node (node (lf 118209782210711) (lf 9372026939125384740892) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 945840593270620168) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 909824992404193318) (lf 5973401673) (lf 5973401673)) (lf 13872528070710259515448)) (node (node (lf 1319071) (lf 9371765743541136310324) (lf 1319071) (lf 1319071)) (node (lf 125358554284229) (lf 1107994369380499526) (lf 125358554284229) (lf 125358554284229)) (lf 14832803997) (lf 9445881521099733975230)) (node (node (lf 11745419407) (lf 1157559253780561928) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132676) (lf 891820487888912452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974919) (lf 3506477))) (node (node (node (lf 927837191354318991) (lf 3187075) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651925142) (lf 141300801765444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319253) (lf 9224263832052555104278) (lf 134704470319253) (lf 134704470319253)) (lf 9224480056519836713138)) (node (node (lf 7969714099905612644488) (lf 9372080983420424912926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228243487) (lf 9076689871766028861448) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 945866983562952742) (lf 16711885001) (lf 16711885001)) (lf 1702429936633724986)) (node (node (lf 1368103) (lf 9371864823832450269238) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095364) (lf 747680011045355542) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 14967070927) (lf 3514795)) (node (node (lf 11879686289) (lf 141297177444372) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 135253487370358) (lf 122609439695047) (lf 122609439695047)) (lf 136354744303784) (lf 3506497))) (node (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 141303620386932) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 891810593089568818) (lf 65426915254355) (lf 65426915254355)) (lf 139104664461525)) (node (node (lf 1279072875734892573) (lf 7822230229749414133804) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 499769) (lf 84672328597524) (lf 499769) (lf 499769)) (node (lf 122610245066955) (lf 9002902918560800620594) (lf 122610245066955) (lf 122610245066955)) (lf 2072701)) (node (node (lf 11879653543) (lf 9371927886321861476428) (lf 11879653543) (lf 11879653543)) (node (lf 14564270217) (lf 115459056844882) (lf 14564270217) (lf 14564270217)) (lf 729169) (lf 3326231)) (node (node (lf 133053390700723) (lf 141303083024492) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436448841) (lf 945840594075926548) (lf 5436448841) (lf 5436448841)) (lf 1639371844329504812) (lf 3391821))))) (node (node (node (node (node (lf 1630345) (lf 3457359) (lf 1630345) (lf 1630345)) (node (lf 64324987297813) (lf 84672328507412) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 7231871355800711905300) (lf 7583965201) (lf 7583965201)) (lf 139104396091597)) (node (node (lf 1243039678521868309) (lf 9371720687753653223440) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622809) (lf 1157559260491448428) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 111063963222086) (lf 65426781003799) (lf 65426781003799)) (lf 9298276040563618382004)) (node (node (lf 121506572230797) (lf 9371756731943835041836) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564861) (lf 1125981280099319828) (lf 1564861) (lf 1564861)) (node (lf 138003676356763) (lf 7748524331441874059332) (lf 138003676356763) (lf 138003676356763)) (lf 114852675792889672658288700)) (node (node (lf 101716168319113) (lf 9372026966613175435342) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398221003) (lf 747687707626749988) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1827025) (lf 3522841))) (node (node (node (lf 11342585993) (lf 3440993) (lf 11342585993) (lf 11342585993)) (node (lf 103915996881045) (lf 13557309594) (lf 103915996881045) (lf 103915996881045)) (node (lf 185823505580115) (lf 7748524305053594992660) (lf 185823505580115) (lf 185823505580115)) (lf 17114685615)) (node (node (lf 1252030385236410391) (lf 9371864807339775852568) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126003273486450842) (lf 111060204978184) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135804653068487) (lf 7305793448880598712356) (lf 135804653068487) (lf 135804653068487)) (lf 140204310421687)) (node (node (lf 105014032031887) (lf 9372062976718496792620) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 882803392895287346) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 9076743949046417866822) (lf 8389369941) (lf 8389369941)) (lf 14093889002893577470014)) (node (node (lf 130304812884109) (lf 9372063014101892137072) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 1098969578073915430) (lf 112713566560397) (lf 112713566560397)) (lf 16242262244) (lf 3260709))) (node (node (node (lf 112161730035853) (lf 3277173) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802102669479) (lf 141300801519654) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 7748380190965030502422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16174948529)) (node (node (lf 48929945329673) (lf 7600833264370896437278) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091061) (lf 909818393321062408) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 7748515307749944885286) (lf 5973385241) (lf 5973385241)) (lf 16712130777)) (node (node (lf 160531650773029) (lf 9371864822732938641460) (lf 160531650773029) (lf 160531650773029)) (node (lf 5839069255) (lf 801722107062272020) (lf 5839069255) (lf 5839069255)) (lf 6376087639) (lf 1056881)) (node (node (lf 7583703087) (lf 141297177427988) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 1107993270003089476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175112361) (lf 3309875))) (node (node (node (lf 10035389090458612408328) (lf 3391869) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3825655833) (lf 111063963017286) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 945846092036718628) (lf 121510330671253) (lf 121510330671253)) (lf 1675407239156768852)) (node (node (lf 120407194837147) (lf 9371864816135868874792) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 90169484083236) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978131) (lf 8707809049979369701414) (lf 67626206978131) (lf 67626206978131)) (lf 139105067163867)) (node (node (lf 11745435815) (lf 9372080996614564446262) (lf 11745435815) (lf 11745435815)) (node (lf 119310502125765) (lf 945838394650017814) (lf 119310502125765) (lf 119310502125765)) (lf 14967038111) (lf 3293449)) (node (node (lf 1466419) (lf 91270270795814) (lf 1466419) (lf 1466419)) (node (lf 13893197967) (lf 1126015365093998674) (lf 13893197967) (lf 13893197967)) (lf 15906726091) (lf 3227973)))) (node (node (node (node (lf 1368215) (lf 3277139) (lf 1368215) (lf 1368215)) (node (lf 101716973740197) (lf 1157559254585868308) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 8707610881700160389140) (lf 14027448465) (lf 14027448465)) (lf 9298240007368016167084)) (node (node (lf 117108525703317) (lf 9371765723749927010320) (lf 117108525703317) (lf 117108525703317)) (node (lf 8254873651) (lf 1157562559563251828) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215052822) (lf 1107994370320023622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023543)) (node (node (lf 8117288054694580748428) (lf 9371864818334892130348) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2105535) (lf 108861987061830) (lf 2105535) (lf 2105535)) (node (lf 138003407790235) (lf 9224263857341322543172) (lf 138003407790235) (lf 138003407790235)) (lf 139105067245757)) (node (node (lf 385069) (lf 9371909876321398472788) (lf 385069) (lf 385069)) (node (lf 128657491869899) (lf 111061681422372) (lf 128657491869899) (lf 128657491869899)) (lf 1810641) (lf 3473693))) (node (node (node (lf 13490266249) (lf 3539297) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759956) (lf 1157516374705487908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133605361377491) (lf 9224263830953043476500) (lf 133605361377491) (lf 133605361377491)) (lf 131957100495022)) (node (node (lf 100615985504407) (lf 9372026936926361485336) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 1107963582786486280) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 9002902910864219226148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1144050661371822262)) (node (node (lf 8191210140627843104918) (lf 9371864819434403758126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178126521434181) (lf 1107983374264221746) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 9076897071433748742214) (lf 8389369885) (lf 8389369885)) (lf 17114816759)) (node (node (lf 1062952877965025420) (lf 141296640524296) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 891810592284262450) (lf 130306155323589) (lf 130306155323589)) (lf 1876133) (lf 3309863))) (node (node (node (lf 13892722831) (lf 3375481) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 1157560355305472038) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771155) (lf 7305793441184017317910) (lf 134704738771155) (lf 134704738771155)) (lf 16443662515)) (node (node (lf 84628054252200188107194376) (lf 9371756724247253647390) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9298010295745849426076) (lf 9076545756577952743432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384981) (lf 9224254833649393369126) (lf 14564384981) (lf 14564384981)) (lf 2056315)) (node (node (lf 125905692598437) (lf 9150539922645040398388) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430052551) (lf 945837295138390036) (lf 14430052551) (lf 14430052551)) (lf 6376054863) (lf 2105585)) (node (node (lf 3288670225) (lf 108862456823878) (lf 3288670225) (lf 3288670225)) (node (lf 1504253957957607494) (lf 1062958373240930374) (lf 1504253957957607494) (lf 1504253957957607494)) (lf 16712081609) (lf 3522871))) (node (node (node (lf 97316510998665) (lf 3506557) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 1157554859894734918) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 891803996019802150) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641320629)) (node (node (lf 119857371906203) (lf 7600842279266732589100) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819226783) (lf 108861181755462) (lf 12819226783) (lf 12819226783)) (node (lf 1558312547588472923) (lf 9003074048749571244070) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 138005018534075)) (node (node (lf 1384489) (lf 9372026955618059157562) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 1125982379745165334) (lf 13490512009) (lf 13490512009)) (lf 9371950412022486253726) (lf 3490065)) (node (node (lf 102816619602099) (lf 108862456840262) (lf 102816619602099) (lf 102816619602099)) (node (lf 14966972559) (lf 1108019658282156148) (lf 14966972559) (lf 14966972559)) (lf 1941613) (lf 3211591)))) (node (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 103915996995733) (lf 111061480161302) (lf 103915996995733) (lf 103915996995733)) (node (lf 16174948553) (lf 7231925398996240449556) (lf 16174948553) (lf 16174948553)) (lf 9298240007367613317292)) (node (node (lf 116558702772373) (lf 9372062961325334003728) (lf 116558702772373) (lf 116558702772373)) (node (lf 138001394393243) (lf 666610819303374856) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415303) (lf 7231871364596804927524) (lf 135804250415303) (lf 135804250415303)) (lf 66528440148023)) (node (node (lf 1302559) (lf 8043744281021662281772) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 882796795825520678) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029609626) (lf 1126010970671366212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664527037)) (node (node (lf 7315234853) (lf 9372026969911710318676) (lf 7315234853) (lf 7315234853)) (node (lf 1495245659191222340) (lf 1107975677817045028) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 2105561) (lf 3408159))) (node (node (node (lf 900812294652559497) (lf 3408241) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1499191) (lf 141300801503268) (lf 1499191) (lf 1499191)) (node (lf 133055538446547) (lf 882790199426842646) (lf 133055538446547) (lf 133055538446547)) (lf 1657395039200706640)) (node (node (lf 118209782161559) (lf 9371765730346996776988) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 747682209665957896) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 9076743930354720194596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 270365) (lf 9372080992216517935150) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 945864782794866758) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832853149) (lf 1108019662308687988) (lf 14832853149) (lf 14832853149)) (lf 17114783935)) (node (node (lf 11879702695) (lf 1157533965012746248) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 1098976175143682098) (lf 121509793800333) (lf 121509793800333)) (lf 16443547845) (lf 3375405))) (node (node (node (lf 11745353871) (lf 3473785) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 1157560356110778418) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330785941) (lf 8707754997987748134934) (lf 121510330785941) (lf 121510330785941)) (lf 16846315731)) (node (node (lf 119307280490633) (lf 9371909846634584522782) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341883) (lf 909835985507368968) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 9002902911963730853926) (lf 14564368585) (lf 14564368585)) (lf 1702429936701104218)) (node (node (lf 125355869667493) (lf 9372062981116543303732) (lf 125355869667493) (lf 125355869667493)) (node (lf 44535120453701) (lf 1125981280233537556) (lf 44535120453701) (lf 44535120453701)) (lf 6375989279) (lf 3416479)) (node (node (lf 11879702697) (lf 141303619879028) (lf 11879702697) (lf 11879702697)) (node (lf 14027448519) (lf 115462278070354) (lf 14027448519) (lf 14027448519)) (lf 136355549839560) (lf 3408193))) (node (node (node (lf 7674638256168252850316) (lf 3441023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 1157560357452955718) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834291348) (lf 1098969578879221798) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104933028021)) (node (node (lf 1286173) (lf 7379508371979579588652) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 134149949194356) (lf 516157) (lf 516157)) (node (lf 138003542139083) (lf 7748515314347014651954) (lf 138003542139083) (lf 138003542139083)) (lf 9372081034554964132026)) (node (node (lf 97318121824421) (lf 9372081006510169096264) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 107762475450436) (lf 119310502109321) (lf 119310502109321)) (lf 1056863) (lf 3326229)) (node (node (lf 1089973376620331187) (lf 17248632974) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436465225) (lf 9076473705580984451092) (lf 5436465225) (lf 5436465225)) (lf 68726792233005) (lf 3457353)))) (node (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322573461) (lf 1157560354231730198) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 7305793440084505690132) (lf 1728595) (lf 1728595)) (lf 17114734799)) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 747675612596191240) (lf 138001260109979) (lf 138001260109979)) (node (lf 122609976631447) (lf 8707610890496253411364) (lf 122609976631447) (lf 122609976631447)) (lf 140204444672215)) (node (node (lf 10551960982613844549654) (lf 8855419034664868462636) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1450145) (lf 1062940780920668198) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 1107996572296069190) (lf 6241869909) (lf 6241869909)) (lf 9445872513900345000124)) (node (node (lf 130304007577741) (lf 9372062999808240975958) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 891803995214495782) (lf 130306155323595) (lf 130306155323595)) (lf 9445732885817342951584) (lf 3522847))) (node (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 1125990077601628196) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 7748371183765775745046) (lf 64327135158341) (lf 64327135158341)) (lf 13577380161132188794928)) (node (node (lf 963870386419859607) (lf 9372062967922403770396) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107357) (lf 6125057697579801018376) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 7748434242956652068902) (lf 8120901719) (lf 8120901719)) (lf 113643749955258445950812216)) (node (node (lf 1319069) (lf 7822257255745224917044) (lf 1319069) (lf 1319069)) (node (lf 125358554316997) (lf 1126008767890014278) (lf 125358554316997) (lf 125358554316997)) (lf 16980353229) (lf 2105473)) (node (node (lf 12819226767) (lf 1157560353292206088) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 111063828906052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974887) (lf 3162419))) (node (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1157554859760517188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 1098989369820086294) (lf 134704738771141) (lf 134704738771141)) (lf 2007157)) (node (node (lf 7969822190145161576596) (lf 6641602578033813061672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341855) (lf 9224263824355973709832) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 1062960573874798630) (lf 14564270233) (lf 14564270233)) (lf 140204713140467)) (node (node (lf 3154452519) (lf 9371900852629469298742) (lf 3154452519) (lf 3154452519)) (node (lf 99135164195684672269221896) (lf 801723206573899798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 17114587355) (lf 3547567)) (node (node (lf 16174686381) (lf 141297311662102) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 137452510625914) (lf 13893198023) (lf 13893198023)) (lf 136355549610152) (lf 3522881))) (node (node (node (lf 29139004497941) (lf 9371657637358869921808) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 141303754604662) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 945853788618113074) (lf 48934106587159) (lf 48934106587159)) (lf 139104664330421)) (node (node (lf 10478164998020239958036) (lf 7896017206044386557996) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 466993) (lf 747678911399510036) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 9076689894855773044786) (lf 138003676356819) (lf 138003676356819)) (lf 68727732084845)) (node (node (lf 12416524455) (lf 9372026965513663807564) (lf 12416524455) (lf 12416524455)) (node (lf 7969930299079227113608) (lf 129752708005996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1056857) (lf 3408153)) (node (node (lf 1482805) (lf 134151224279156) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1098962981406801940) (lf 7583965261) (lf 7583965261)) (lf 1639378441399271468) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p31420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38f4718895f0cc213143614e318e921d344b282ff137638f41b7874f12c638ec31c88390eb21ec45378e31099a229401a88e50b8205ca71ec27104e6239401a88a49c630bfc4dd83790e921d3c4b18e3b0c7220e43ac88530f0226b43a689650e96259c39f85970b221b0c360865f0cc638c423b893d019a024445246398e921d3c4b1873f0c7138ee0e881d311ca00cc4474e3780220dfa718c09f0d1e0bfc3a485970b120dbc53784b5091625824acc2ff0e921d3c4b1874b12ce0ccc4ae85f106f226ea1aec40700d10bfe2d485e30bde1d243a689650e9e258c3a589670e7e165c2c885890c1e18344ac82ff0af215f425f84c5099213344b0895f12b62294199846d08de197c0478091116e1a1415c86490e1612c443380d10eae38b441b888f03a618fa17fc9590e9e1d2c2f1860d0e921d344b289670b2e164417f807d1c62197c330866312be24f4236809101260c9c19988a5116e256c09c852f05720d743ab878b01f50d763a4874f12c6100c3a6896504e604e439f85970b121dfc3f9885101960d74360809f09161a3c25889609c630bfc03e85ef0e921d2c4b3873f1c6222dc09b852f05721c2c437875d0f2203fa718c2ff00fa1d3c3a585e30c1a183c2f787490e9a25944b1873f1c621b0c428885310b21d5c3ac875d10ce20e43c28e37114a04e406780171c5a223c71cc1d3080e18fa71bc74b0e92259c39f808f011a257c49e85271c6b0acc3854e3184e609b4452808d12790bfe4ac874f0e96178c306860f0e92164419183171c620bfc719c8b7007e045217fc5ef0e921d344b2874f12c61d2c4b3873f0b2e0c8c18e852f05721c2c717886705fe09c4139875711ca229441b80e30c7e00d4201895a9c631d243a689650e96259c2cb85910cbe1984238895e9c5f0ae429786c30e16214443488669c5b166c1918321007a01ea6dfc661098a149c3618449889236fc428495992b238ae3a6874f0bb10cae1958e298fda1d540a54a558f521fae41087ea92b31d3c3a585e30c1e1d243a6896512ce0c7418b830f1c4e169c32d86571b5a24f43318a5512b1389e32685a69c4b21544354e238ebe1e1a4acc2a312b12a3e0048d8a94ab2a3c1478a549c430a940fe4e1f8cb607f270ec59706460c7406f800301c5386e32c829f03f934fe2dc864f1a7d38661478d4e9c2f1d3c3a585e30c19385614f80ec9bb71d3c3a687491bb618aa3b1c85d0ec5384e190830f002600340e04e1186420c3c00780090381383e103814a9c1b1d3c3a485a10c55382e3a485690b3d382629285471b8d381e0ed814d031938163a284bf0a8e1602701c3050d8237243ec4ded882237b26e3cdc701fd374e2c487491ba538061878589026137fe2d6833e9bf719540fe451f8e82147c36a85811bf61ca26fec5811aee37ee6dd88229bd304fc29b8de89bf31f2c10648718ec221c46bb4df7827e0afc17083249beb16ec0ac4df38b5e05626f8c65903f137be0ea81ae9bdb0ccc1bf4deb83ae03b41718dc49bd315742cf4de789ae11c26eac40b0aba377c6ea859f0702379626b833e9bc7059c0c64de1866614e41df4ddf8a6214cc19f4ddd87020fc26edc5a50d5937660d0815a9bab102c6ea859e9baf05340224dd586ce0fc26e9c3f10bd618b26e8c25904c2373e32a81fa9b9b19443564dcb851e07b26a5c75f105d1dee6a5877a9b931d644294dc78b021e2c43488249b83147c6e040f99b4603e26e0c5471b8137160b381c09b8704fc2a0803f0225370625d84210b02111c4128dbf90d22052415c75d105616026dec58507e120061a680148f7b14ac2fb819907361ef441688008fab0c146bb87d51b7721cc4384a3390be1dea518ca3314620c926dcc5ad067936de14d82490cb207f26dac5bb02b529060ed82c3029a06a251fca3f14820c926d9c1411b16165c1924db181fe08343c688550f9936be32885a69b5b05346d5c2c3045936a62f28da78b52169a6d2c5b50b760ef206dc14101b504ae09e812a9b471e44182875d0fb936862f481bb0e6618ca6cfc7330c5936762f685a69b3706d40b64d9984f202526cbc2e105413656110817902b1364604a8d910135356e6ad877a9b2719143174d9189b6362a6c7c6590b4d36360a084df01c1362e0a080e09b1304f4172812a9aff19446bf47d785721f5a6c3c5ed071d361625084369b0719646be47d190e61f426c0c5eb071d35fe2dd8d7d8bd2169a6bdc72f0d6935e639785e90c551cb63a085550e5935de3a0872c8faf1d0c297830501fe1f5c6bac8690f1535ce3a3863d060a20ec41e87da9ae3116c21a4d6f8ca610da6b6c869106d35ae4068861909a21826b4c36906a5359e2dc85a69acb19542d34d638caa07e240cc8731031201643988049023109c3a9c8110cd61d4c4244d618456056a6a4c6531a91357e15086f29abb195c2d34d5b90be202a3d5c7e310ba1efa3aac7550f5535463a7874b1aa135661d3833e9aaf34f4404477190ba1dc26aac1eb1a9a109a6a9c8211021203e419880e9aa30e943064d4f885207b46a6c81110421f1a6a5c85f0f8135263a68749063a0c3c35686af094a09626a3c239143d35163df87a190ba1e826a1c20303d51f1641987c49a8300a403c4d3f8e9a1d2c10e86849a7b21743f14d3b8e9a1d2425086ac8fdf217c3f747b5909a1ed23d6c85f0f59) (ReplayFast.packedGroup 6 0x1624191830f080610141fb88d9112a261c029813285ff165c2c8847708e2099c3a787490b3616241918321061e0bfc1ff813311b207440e988c110fe009c03c43ff8e9e1d241ff88d9038e074c465804d10fd0ffe2cb859108ee0c9c3a7874d0e920d8c3fb875b10ae0ffc4d381c703a624d4028889687ff165c2c4874f0e921cfc36186c10d1e0d744cd839b801a12d21aec74b0e92071c0e681d103a60d74331889900a224da1aec749063a0c5c1ae8051111a221c468888086bb1d2418e8317125a23c446888e085ff0c9c2c48323061e0d7417f813286bb1d3c3a4873f11b20d8c31f87f510aa20e217fc41f064e099c09c874f0e9a1d2c3a4873f06c61fc43fa87f70ec21d643ad881d0ed620e442b80670c7e22544d489a713360bfc02986c308561c0438189871346152427642ff84ce04e43a787490e7e1dac3ec8067060a225416c8051126505d63a4874f12c60ffc4ad84030e9a25943a5896702ea24242f9873f039a18fc41b87570f721e2c71d82ff150e198c49e82b712be229409c8751063a0c5c0cc8145046a024c4ac88b682eb1d244af88a51c761d443a6896507fe256c17f874b12ce166c1918321063a0c5c7198663127a05d44ae839b046a06cc049835d0086005c00f807911ca002c703439b8e9e1d340a8814d0bc10d763a4874f12c61d2c4b385f10e9a25941ff895b0a56257c45282731c761d4426484030e7e18dc09c85970b2220dc41c87570eb21ff43c0839b019e0c9c03e847682eb1d244af88a502721d3c4b18df902ea00fc01e88b7111e074c1ae87690eae1e2c4ac41759bf21d243a689650e96259c7198663127a257c45282730e9e258c1ff895b0992100c17f859b0b220c8418b83c703660c9c0a2814d06c623943fd81d102ea1d7c3d94e338e921d344b2895f114a09cc71d874f12c60ffc4ad84c908060bfc3a589670e7e166c2c88a870d8617c442b895d0eb61fdc6fc83631c660c9c1e34df98e92257c45283ff12b6005c00d8e2d111d257e3a887490e9a25941ff895b09920bfc3a589670e7e0c8418b8e3f1c82387403e8091011e24f445b82b304da1b0c4af885103661d5c0a28df89c831d443a4874d12ca1d2c4b38663127a024470e4e3f9c761d443a4874f12c61d344b282ff0e96259c2cb859106460c7418b89090be62a1c331893d012211dc11a80e30b5a38f60c581569c771d3c3a683ff0fc538ce3a4874f12c61d344b283ff12b61324201873f04e61b0c429875912be04e43b588b70072223c0e9806892bf1d243a789630e9a25941ff895b09921d2c4b3873f1c5e38cc2f8888f007a25723a8c3ff1b721d2c3a489670e9a25944af86610e9e258c1ff895b05fe166c2cb8591063a1d444ae83c71c6e2a1c2f98909007a00fc44788b71c7e09c4139826d11ca229449e802b1c7538de3a7874d0fc716ac2eb47518be20ca452f46398b6e0cfa1ffc7490e9e258c3a8895d07fe1d2c4b385f10a561cfc3f183270c72223c0e9863f106e1d5c3fe839a8c731d243a78639002e38c62cd8323064201e44b0c04d009e18c2468c14d04691f8e31c80170b36165c1bf87490e9e258c3a589670ea225742f88639002e0bfc2c4832306420c7418b830f001a00441a781331b66286c4b088d1014622923a8c639002e1d242cd859706460c8418e8317061e1f8c47287511bda003400880791b66223c00c88a48ea31d243a789630e9a25943f188e504e218e400b874b12ce1cfc2cd859706460c744af8661098a149c36188510eae20543a885f3121238b44478019114a038c6c5807d08960c9c71b47518e961d244b3874d12ca257c330839105fe2a1c2d587508fc738c417f8e3d150e0e442e68e410ea30d5417f87490e9a1d2c2cb85890d1a1a0c0ff86490c9a193c5448a8114a607a43df87510fc60cb452f836914de12b424189609c8338c431c80170b2e37b417f800d13f938f631c801705fe1d243a689650e96259c2cd85970b220c8c190831d0cbe1984331895f127a0ccc6f6847701260f1c006801300f2381c0204e318c72005c17f87490e9a25943a789630e96259c2cd85970b220c742f98e3d121238b44478e31078e0dfc01f88b71c8238cc331893d0026381a720c7490e9a259425f834f12c138ce3a5874912ce0ae4297813b0e9a259439f8e329c7f1d2c3a48967057214bc09d874d12ca1cfc33084c51c671b0c71f88509c631d243a789630e96259c2f989091c7a18e400b874d12ca1cfc2cb859106460c7418b83270666257c33084c50a4e1b0c4288757102a112c03e80e3114a020471949598e961d244b3852f057203f231cc2ff0e921d3c4b1874b12ce166c2c886390be617c4484895d1c7a38c44ac83c7007a00fc44788b70276074c29782b906ba1da471fc7570f1603f271ec7490e9e258c3a589670be624243a689650b2e0c74138827304da38f447288a5127a38ee703800f1b1538c63a4874d12ca257c262874b12ce19843a789630c7217c44ae85f312120bfc39f8321062e1b0c42987590ed638c471689bd111e16ac0e9868d06ba06cc0a685d89c631d243a6896512be13143a589670cc21cfc36188530eb21dac3a789630c7217c44ae85f312120bfc2cd85911c760d741bc83c686bb00f4447813b06b918e617f87490e9a25943a789630e96259c39f89bb1c7618e441c875910a6)) (q (ReplayFast.packedGroup 6 0x22b2443c74f0e92224446b899b0142221a448c74f0e9a1d2434b80a5134e221e2f88a1a90db1d2c3a485970b120c8c18e830f0f72003400881331b1623744598e37069e26843fbc0a313bd1ee62cd85970f71046601c874d0e92165c2c4831d061e0014003800310da168c2d8888704b205d435781190f9612d43f1411982321d3c3a687490fee17c44d348878e9a1d2c3a485970b120c74187821f03f21784130845d110312bc35647f78006001c002874f0e9a1d242cb8589063a0c3c12c811902ea1abc2f887cb096a1fda436c003000e001417f80390e9e1d343a587490b2e162418e830f0ea21694324864d0c9e18342568261023205d43e587e30be2269c3fbc69713351f8e3a6874b0e9226ac34b89a08ea31d343a5868501261a0a17fc5ab05fe38aa383c5f512510bfe17f874f0e9a00bc3f14681845616e404a802b02b10bfe34081210e9e1d342cd8597063a1c1c11585b91b22004417f470780721fdc02187070ea11fde3a4874f1c611d463a587490e9e26a41908317036624a42fa89d28d0304842cd859706420c7418b830f0d02025c04d822b043e1d446d980110f730dfc71b475180720c8418b802500861c1c08c81b30c711c1e3a7874b06420c5c0d486128d03048401c874d0e92165c2c48321063a0c5c187845d0d021d4404a87b90fee001c001802b004a12bc02187070b4616e40d986390d5a046413081f88c731d3c3a486388e0f1d3c3a6874b0e920c8418b868502b2193c38347f78e9e1d342cd859706420c7418b830f1b6600441bf87e28f730c8418e8317061e00140078db28d03048411586810f721fdc00985f28fef1d3c3a68321063a06342ec47b98e9e1d343dc85d68f97295c6a38a4e8f771d3c3a685de8f731d3c3a687b7805e1762383c119036618e62f885f7124517ce3a7874d0b36165c17fc37f0bad04862358638807300e434687490e9e25fc3a58983024217cc4878317064206aa105c6630566082c146c6c30f9621a4428425b9a9212d2104c37906750736198819994aa05220c0c74f0e9a06042ec41218332048400581cc82431a344dd803914721d24190831d0241073634689fc83331a3400089fc829f00e434687490e96260c3a7897f06420c5c0d9890f0be6274a090c18d149605c4473411994a60c7418780050006292c12c8a1b047205d201cc039023216bc0ab4119823200e43a6874f0fed04666f98039828a1d243a6874b13061d3c4bf873f007225cc2018119121e053c2eb4119839a17cc15b81990c7e35b43dc4039828a1d243a589830e9e25fc01c80170066224409d81d3080e01a43b487570f7204644a3814d121e17cc15b819882331d2401c8035114e00cc448874d13021d2c4c18663041100e612d868d0e921d344c0874b13061d3c4bf859b0b2e0c8c190831d0072198c330894712f6053448785f31376011c04980e3141a229c06180451436002403c403984b605143a6874913021d2c4c1859706460c741468891007222e4023852f057205344a3826d023201f403f8880823304dc6d840398b360c84191807904b6051434687490e96260c3a7897f0e7e165c2c8831d062e00e448781cd0be60adc4d68a87137606642dc87b70f76056c3b0875b04561e5443680e3141a044438588a7018615c450d81190242234a146c25b00be375c3a7874912fe101c0e9813b028a1d344c0874b1306165c191831d128e0acc1368209114e038c03e82fe84131d343a4898104da1d2c4c182b30e9e25fc0e9813b028a1cfc2c88323062e1334443807d00fe22e408888a50eae1f2c4338209051a0c143ec875910a61b0a146c1e70e921d2c4c1873f116e234c07280e712d225f414685230e0d22de3a4831d061e0b7416d892f02ea059c7088258914b1d343a4898104da223e39f888d90a21b0a443c74d0e922604136874b13060acc3a7897f080e074c09d814505ff08343e587570ed2019212dc68d0e9a1d244c0874b13061d3c4bf859106460c5c12d8947110e22340a682ff121e22e42f98115150e024c330897a911b16bc71548878e92096c4a385af0e9a1d3c2c88323062e08ac08a88b905fe1762440c0e3114d0bfe3a4825b128e1a343a589830e9e25fc2cd8323064205340c5890f00f60bfa43fc5af0e9e1d340bd85d884b716bc346874d0e9226043a589830e9e0c7418781ff0cc621fc5438d3f0d0a294c32485d9151205ec12d8a4a90ff0c5c34683210e921d3c4bf874b130617cc0d7890e84b7096c11d81748fef05442ec47f1865a1ece52a81468ea31d3c3a6874b0b621a142d2860c8e031e2c434877e8d1b16a470b46178eb620ea309c6170b42184a17fc0f7032a17cc02489d284cf0bfc1334687907a1fda2f0c68d0b461a1a17fc3551c6d099e04f817501420ffc052807d0b120c8c18782ff0bc2099c09945e186aa01f43a7874d0e961d2418e831711ba236c46a866101062a1c4de88cf0b5217840c5823484cf05d403e874d0e920c7418b8267045e000400589b5047e26fc1aec6550d5d099e0ba807d013e028405283ff05fe1c04133874d0e920d744cc808312ad0d761aa809f00fa1d2439f85970b121d441ae863f10721d643fa885306c60d84360844506821a3c25a898e8ea31d3c3a68a870e0716a42eb47018e9e1d343a587491352269c4cb8661000226f21ffc74f0e92) (ReplayFast.packedGroup 6 0xbf4224c7f713350bf63a4874f0b1201f43a689a700c222bc13984cd0e7e165c37784af096a107c34782fd0cbe117435f8449132d0bf62c485970e921d3c03088af061e0c8c09988d90dde12d434784af0ca601f43a689a704e6133409c874b13521cfc2cd86bd014205d435484351b02374c0b58015002e033c17e877f0cc61ae2377c74f0e92166c1918321000e0d3c03c8975112a006c4d846bd80fa1d243a6874f134e01844578273099a04e43a589a9143a032c33086630efe265c35cc9550eae024c3c5842f11791aa63a4874f0b121d2c4d4874d134e165c257842b0a16265c3308a2c8d1b01f43a4874d0e9e269c03088af04e6133409c874b13521cfc2cd85970b120c8c190831d013e003c00180090022032c3bf87810eae1d643c587fd104e10bc45e81011c02236404785810a9a155c4d1898707e20e0401c8397064e0dfc3dd80e7831a16bc2eb408f8e921d3c2cd8321064601e444a85970b120fec2028401130e25d401c83f1074e0dfa030c74b0e921d3c4d4874d134e1cfc2cd83230642039c70e84bb000602cc05a8009011e01f446c81750d66266c03c88bd026a09a416d84bf0aa61a5c44a852f05721f5c6e38061137d18fe3a587490e9e26a43a689a70cc2198c4cb809112a9090642d82410ebe1f3a047c74b0e921d3c4d4874d134e387404782ff132e198431f40e786420c7418b830f01ce36ca31fc7490e9a1d3c4d380b3016a05d4359899b0d2e2a32291ca75143a1d3c3a485970b122a0c257848513350bf613986bf019e2164156c82d0f0902363a7874d0b36165c046837f0e0503462f1862a811b16cc3a7874d0bae16cc068874d0e92165c04686a913310236068874f0e921cfc2cd859706460c8418e82ad0d1a0ee46f6807b132e263c449813b080e074c31f8837107220ec3ab87590eb6219c3c088530fb6148c4a982fd0d7202341398269115605d405b8d8a811b01f43a4873f0b2e1624360868f096a027c065808d11551ae63a4873f0b2e0c7426686b91156362c046c08d016202dc45d88d502ea0ae416d830485fb1d2439f852312a61bbc38582fd05721b0c45d84cd0d791bbe3a4873f0af214bc36188bb04e61af604688aa8a47198c13688970af21b0a156c0d10f6e0ab42d985970a461aa66f68e168a4711e403e874f0e961d2439f859b0b2216241918321132e22441d283b900f6224c09d840703a618fc41b883b0eae1d6c3c588290f72264c21985110a26179437980e9117614bc217c2b901f50ab62d9874f0e9a1d2c3a4873f0b2e0c742d285d90c1a183c6a88ded1c5a265c449813b080e074c31f8837107220ec3ab87590eb6219c4298829085e263c3dc886b13261b3c32c86ef1b5a25b44a982ad0cc61c12217c7490e7e165c2c4831d085e12b434786550d5236b40ba895304d2198c35e442f8e921cfc18e842f0cb6264c6d6852312a6225e3318e3490d71d2439f85910b120c7425f87b91326144432d8dad12a6198c13686c28f73148c70247b781a21d3c3a6874b0e921cfc2cd85970b2216241918321023216c43dc846b074a0ee44cb89990d0601ec324864b0c9a224c25685110276101c0e9863f131e264c41d85230eb620a470240d18e9e1d3406885a90f6e175a068c0d10b2e166c1bf86658e9e1d34381457d8eb61db225dc5970b120c8c18e830f015a362c000813281cf1d343a7802d0056177a068c68d08721d343a4859b06460c842d983b9067a21ac0688139027622c444b803100f503463a6874910d610e42d9833d0d1a0ee42cb831d01ce15cc2be84bb098e267c45880d1005a362a223c795023903463a4874d0e9e269c39f859b06460c8404f80d1016e02c403d817511b6225c16d81d30c7e046c41a82f790e61e52073c74d0e9221ac3a789a70d1a0e94193852700fa1cfc2cd858905ee199407388a70b01039e03e868d064e0e9443582f7087216cc19e83b90b220c8c18b857501ce044c22340e78e9a1d243a7859b0b1222b44d280e711b6155c4c483f10bc6016c31640e78b2e0c740738097116f00b40568d8a915b1d343a4859b0b1215242a6898911b601641f844478a4e01f43a687490e7e16442c488ad134a144c28b841f0d9e111c3848e25102d22b621c807d0e9a1d2439f858906460c3c6e0854d133e236c09780b1012d229e1fc84071312225c1f88055114b178c31646658a4e01f43a687490e7e165c2c885891046209441387610eae1d643ca878b102a219c3c0844b088e1c24332841f0d9e255c28889a50da61084274897101f628a44cf88bf01ca12bc04688db013e22c408d82f901950bde3a687490a4e1cfc2cb8589062e0bdc15c82b1056e22fc4b889271b8603a407289a511b6153445285811b82208c412899f0ec21d5c3ca88150236111c04f841f095d22963a4874d0e9e269c2cd858907f2101c4c48897009e0fc2435c3270a4e01f439f8661098a112c40a88170eae1d64428886b0e160bf436148918b660cfa380c0cf0e0203fa443c4251a9a07a2383ca6f1502120c54446398e9e1d2c3a486390e0e26a2436ca55065d1f2e2d286828ea316e40ac42ff8e9a1d2c047808d0bc1046609082ff023221b401c874f0e9a1d2c3a4859b0b2e1624191831d061e16ac71b875106fe0d3c2d286490c9e003400980110c1a09840998d8b02ea1f2c44388b10d2e))) (q (q (ReplayFast.packedGroup 6 0x142c2cb8589051a12bc25d899b014623621cdc061135d05d605b809f0e921d3c2c48323061e05d42a4854d130e111c46c417589ca0d7407b80f309ca0d7405b809f01ee1d3c3a485970b120c8c18e830f080a112407781330a4e037c21788af00fe25540f781f302ea02944cd874d0e92165c2c486af0735149e272835d01ee03bc05b874b0e921d3c4d482b90a5e04dc03e80fb0f121d8440e84eb083e149c2d284bb8b12027c187832302661d3c3a687490b2e12ec006800b115e12bc35686b88a4f162405b809f061e0c8c1ae80f701de04cc02c838e88930c5c18782a2888f0164099408d8bde0232217c061138d1016272835d016e027c3a587490e9e26a415c852f026e165c2c48323063a0c3c367829f0bda13bc378881d0ca2195c3b0825d09621e240ba899b01f6029403e80df115d0d7603089c885fb18e44e942fb8b760cfa17cc5bb067909b61e186390071083600080611385072e331826d041902de3a4874f016e1d5c3c5874b13520ae4297811f826e03f205bc74b0e921d3c4d482b9026e01843a689a70e7e166c2cb859106460c843bf8851016e255408f88af099a09cc06680cb002e01f4040807b132e225400c801b11d225d417d8145029a248c0e582f908ed072e0e58327066600e420087bc85f71cfc18e8317046a0be632f86c2823f1d243a780b712aa21443a689a70b2e0c8c190831d062e0c3c08f80df1b6602444cb84c505f209c401588e885f30c8c18e859701be18fc3a4874d0e9e269c16dc73f0d85047e3a4874d0e9e269c05a899b0f2e04dc16d82f904d205d405788d90aa6047a16dc8510e921d3c3a689a7016a266c25f873f1c3a18fc35f8697016605d205bc7970efe1d243a781370e9a269c17d88af05fa15cc25f84c9133625d41ae80b1016e23640ba82db023d0d76190831d062e0c3c0168db285fb1d243a6874f134e09b43a589a90cc6223a17dc26d026e133403f80ca85bb1d343a4824f06b9082e09c8700811f1d2c3a4874f135214bc29388bd0126265a041c8550f0101a62d685d680c31d243a7806112c2018e3a6874f0b360c8c19080790052009c2ef406184161d243a78061115e1d342cb8591063a0c5c047806900c600bc0c585d70b5616b404142d98e9e1d242cd8dd30c61018e0348063056f1d3c3a6874906420c742eb85a10b5e378c316406380d21d243a788950e9a269c03088af04e6133409c874b13521cfc18e82fd0012002c031898707f60b64499805711b2155c15b82fb0396248c70389550cc61b0c4278761088d0ade3a4874d0e9e269c03088af04e6133409c873f063a0c3c032876b056e1d6416d82dc85b31d243a6874f134e01844578273099a04e439f831d061e0714032876b056e1d6416c82dd90a605d4360868f04c1018e17e800b00d21d243a78061115e2254146808f0e9a269c13984cd02721d2c4d4873f0b2e016402d88d912660b740e282b700ca018c2ba8401018600e408f8ded0f2a265c3b08661109e1b0a15bc7490e9a1d3c4d38273099a04e43a589a90e7e0c743b5876d0eb21d6c42987db0d860c1433182b712aa381c49142fd8e921d3c03088af00d20a342cd8321061e0bf46e28dd285fb01a43a4874f0c620ace190830f1b890a363a787490b120c8c1878011001a04cc46c86ef089101a63a4874f112a0184457813911d200640e78069051a1d643b58062851b073c00c87490e9a1d3c4d38273099a04e439f87810f62214c066809f051a05cc360815d0d1e1ae2146c00d136101a63a4874f112a23a40e78061115e0064047820b0e9a269c13984cd02721cfc0008003000e001414680690ed61d643c0885305fa0332146c7490e9e0184457874d0b36165c2c88589063a0c5c20083fb0072261c1f883a70bb216ac2d78083846a11dc4aa8083132d023e3a4874f112a082c3a689a700c222bc13984cd02721cfc14682b308020fec2028039130e25d41a6808f11d2006406789b30f0a000c002842e811f1d3c3a4834d04161d2c4d4874d134e165c017808f1bda173402d89970cc218b43e58a0e851b082c3a4874d0e9e269c03088af04e6133409c873f038a073c0e5893311d2248c0b3828d019e26cc3c28003000e10be3ae8a0510b20bf635c868f0d810ace3a4874f112a082c3a689a700c222bc13984cd0e9626a42cb8591085e006c4ba828d008a0acc32f8661132e0ccc23b42b38e921d3c3a689a700c222bc13984cd0e7e0bf2146c017063a0c843a4874f003223a4295818d028a1d344d38273099a1d2c4d4873f0566381c4aa8663051a0832159c74b0e921d3c4d4831d05662554703852b80162772105c7490e9a1d3c4d38061115e09cc266874b13521cfc105857b0a5e149c29588bd132e00e4049803f0076255449188950cc6072c17ec2fd0d8510be09c80cf00d21e0442a876a85fb04e442987590ed60192105c7490e9a1d3c4d38061115e09cc266873f0d1a0bf4006800b04161b04361868f0cbe1ae435e420b80fa1d243a6874f134e01844578273099a04e43a589a90e7e165c2c48323063a0c3c42888590eae1d743c58785085e032c45e8101025e236405180a1133605d42578259083e079c6df820b0e07265c04989548d731d3c3a485970b120c7418784b504c21aa64cd80a502e90bf64fb87490e9e1624346830f064604cc46c8061115e) (ReplayFast.packedGroup 6 0x9bc0674063819e0d8403187868a4719c433e85a681c3077403b402b80560382260c41b03ca01e225dc4091bb9112e20885330b3d11263a3863c888f106403b442f8cfe14ec38f4115827e0452104c5ad04110ffe2d9833a877f160c2c383c286bb13442b1840b0b3d0abe2f1863281f704dc15780fa8647182c44840cb8982028c06542b9827614b407f425b8406081c60c41198c9a117421a40e789aa037a017c119005e1d3c3a6859b0b2e0c8418e8001001a002c1bf80e70bbd046608c87490e960c8c18e802f0012165c00080e11166002c17e825b0572170450880c313690ae650a80c3136d096e50485c114150466191831d005e00242cb800101c2002c17e85ad0e9e1d342c48321061e01f412d811904c219542ec82b9031a12bc10d845b013104663a4874b06460c7401780090b2e000407088b305fa1d344b381190e9a1d242cb8589095e12d432d86ae84b71d243a58323063a00bc004859700020384459800b05fa1d344d58589061e09644b3835d014a268412d84ae86bb133413981390e7e032c5098a110f0a08ec41688590d810bf63a7874d00d30da403442db8f660cba15bc6531a750ace1d3804280c71f843fd4039810214a4105402f8e961d242c4830f06460acc001813311ba04d4003801700721d34017897708061d3c39f80630bbe226401581d3116618f43a587490e9a26ac13984c90072100c39f85970b1220ec41f883d105a215c3c187f90d8203341b0868f09160b6a159c02f0e9e1d3415b85de805f1d3c2cd82b3069a00bc1df8dd2805f0acc1a680390e921d2c1ae8899080e074c09d874d13561cfc19185970b120c3c00b8003005e00b409988eb1166237413884cd0c7a20ec41e88570f061b04066868f05f90efe3a7874d0b36165c190830f06fe16b46e285d885670acc70887490e9e18c2159c74b0e92262c1df835d11321d3c1918597063a038445989b1003218c415988ea877f00e41fc87490e960d7444c81d302761cfc00b863d00ce0e6e41f8397905a1dba1aec3230b360c846a042ff83a6101c03242fd81460b6e25a89a085731d343a486ac851b14841cb426d8a160e32133c46b067904663598118841b19240e5c5ab0b4d06ce2dc8d6082331d2c3a487e3023226820bac82d0f21053e32485a68233029450f40fd8c9e169a05bc5b70b4d023e3af879e811b16c430740618e9e1d243154039841a02dc03089d701fa01843a4874f007222f418b8591064604543a589a90e9a166c17f808f0bc211ac1e381190119023e3a4874f007222f418b80610b220c8c08a82ff011e04663a4874f051a22ba047c74f0e920c5c0308591064600e445e81150126265c047874d134e0bfc4578273099a03f405b807d0e9626a439f859b011a0f1c193844b085e205207ec31700c2164419187490e9e00e445e81150232275c05bc31700c2164419187490e9e00e445e81150e9626a43a689a70cc2198c381403980c21d2c3a4874f13521d344d3859b06460c8418e8317061e02dc04f80fd00f636cc44a88af029e00e44d780c30032271c474811913ae198c4aa8a410c260bf20a7c7490e9a1d3c4d38321061e0c5c18e80b7013e03f46d988af0b360c8c030807b112a05d43a589a9029e19844cb8de112ea006c4d7414f8b3601840ba8591078617bc3a4874d0e9e269c190830f062e0c7405b809f01fa36cc4578273099a1d2c4d4873f1c5d03f609b874b0e921d3c4d4852f057203f43a4874f002e0d744cb81b3115e1d2c4d4852f05721d344d384cd04e6082c03f895500fa05d405b809f00c21cfc2cd85970b220c7418b878b0f221d5c3ae87f310de072c32f847108ee08bc193826d029e0ccc1e189750bde099c38481ef12de1b4c4d1842b1336028c1ff836284db1d2c3a4874f135214bc15c801706ba265c0d988af0e9a269c2668273041601f42cb85910396197c03f8955063a0c5c11a84770b76018413683911c2e274a136c31700c20c842f781af0c71072e3c5875710a21d243a7801706ba265c0d988af0e9a269c266827305b506ce0ba80b7013e1d2c3a4874f13520ae4297813700c21d344d3873f0b36165c2c8832306420c7418b80df0c7e024403e895501f61e343c887590eba1f3443781cb0e1605142f781b304d90d763a4874d0e9e269c262874b135219840ba80b7013e0ae4297813700c2166c2cb859106460c7420288af01be01f407d878d0eb2205c2258327077e04644eb4175816e027c3a587490e9e26a415c852f0e9a269c2cb8323063a0e6c00b8175132e1014457835d01bd1016262813704e60204380435d8e921d343a789a702ea265c262874b135219841cd82b90a5e04dc07b873f00fa03ec04b878b00561d5c474885104e21b0a0bac39b06ba1d3c3a481751346142c05b874b13520ae4297813700c21cfc2cd85970b221014237846d00fa197c08c80fb078e1e442f7875d10de1c2a202c09f0e9e1d242cb858906460c741878001000e04cc25788d91336028c45780df0c7e11ac291439b87361d3c3a4835d080a1d344d38321061e0c5c18e80b7013e36cc4578273099a05d44d1850b0a1e1d2c4d482b90a5e04dc39f85970b12030c07d878b0eae214436186c10cbe198c34789550cba12c40f886a8885f1d5c44644058e921d3c190830f062e0c7405b809f1b6622bc1ae81751346)) (q (ReplayFast.packedGroup 6 0xbe2d0874f0e9218b42d186c30b42235412b85f305ba00bc36185a30b42235412b81970b7a16bc51e402f8b12165c36185a30b42235412b84ad005e23a43a787490c560f9c2978483140514be3a485a10e9e18ac2d1874b1232247429785f1121a0e0437889170da218f2297c5f305bb16f4544402f8b421d3c3a4862d0e961d3c16e874d124a00bc36185a30b421d242cb858911aa095c256891b0d2218ac1f38a0285bb16bc2d0874f0e9216b42d5862d0b22165c361846d11d2168c2d085f30e96162446a82dd14be2a1c21f8257095a1c1c4c642578e9a1d242cb858904ad0b762d088d50b22165c361846d11d2168c3a7874b0e920c8418e8317061e065c51d8a310c5610fc4ca85f512f20e0437889910cca14bc4b582a305ba16f451e48e98d8616843a4874f0c560f9c4fd48e783fe1df2472c7210bf91b0e2d086c304da38341f389e28d8738341f3859b0b4638341c084370d8616843a7874d0e92165c2c48351096a374c357816b11a91b0e2d086c300c123861d3838a8d8716843a7859b00221b0c00788d51ba51b0e2d0874f0e92002c46a862c8ccb17cc190831d062e0c3c5458197147d17ce2f983550cc917ce19085f305fa0c5c3a7874b0b66178c307860d077206a443f86c311b922962e08a688fe3081c0a445f38e9e1d343a5859b0b2e16a42ec85d702de22942f9837f0316178c70b860f0722065447087f1145e170451a48e18be6296c2e08a42914b384c45248dd94d21704523405b80b60fc246dc5e311b3192446048d78bc6169a46ac74f0e920c8418781c107ce18aa469c47708652346714832c919f080c0e648cb8e9e1d241ef862a8d87232c1ef86c29197179c03048c18b62169a45fc34b0bad22f621f84228e0716d42d3439b8e060e6c17f48bb8702144245cc5e7075a0e2a361c6c30bce1d3c3a6874b0b36165c19083170b52175c307860d0bb20dfc1d6818b03511b0e2d986c2914b1d3c3a488a49167179c1c5410f821e044c1628098916314c428b488f8cb2223a457c2c9035d22b601a828301c522ae26b84cf06a5229e1b3833c913327ac4f6859e912f195c2868434912b121c21248938baa1a22447c21b03f522362d785a691031434414487380f20112437c3c90c6521ae16181d5064921a637d86f30a6a2102433c5e90376367a33fc64b0cfe1be242fc43f0cd5217621f8c1090b72eb41ac8aa084470624111875081c310540704855802600345c34853802600345d1484d8fd60cc2423c6fb0de20b0435f4841858e1afa13dc27b0d7920f641e804284c708f40f6425f84c60c2412f483d859206aa41dc5ad06d20cea41cc457086920de2db8459067d20ce2f487f2850b0a1435e48318b7a16fc66944ff89e613fc2cf482f8b6e0cea416c459086520a632b8436904f01ac02048258bd22052411c30b063206dc0be882184ba05b205bc5e9016d207e60f84431a152076077813f020e167a40dc6bd0bbd205e2218424902b192c0e546f786f236e2330c2730cc11bd637b85a50de9201e0b881468fff102419d47fd9b9221da3afc75f0e351fe6101814a8fef16b46dc833b099e14e42cf47f589a61af23f9c5ad0b4d1f8e10181e88fc3065c0a5478b8f161c9a3edc2970fb51f7e11181790ea11f7620a80788fb70a7419247d989c202623ebc22702b51f4e38e87be8f9f16ec3e6c3b7067d1f2e3b681e88f930bac09947bd9aa61ea23ddc2cb0d7d1ee6100879e8f6f110c10288868f6711043c247b184061e7e0f4879d9a8a052a3cac7e70e4217fa05bc64b016d1e4e2f487808f230af40d7478b905621ea3c3c659053e07ea3c2c4250f07355c19847818c96359a3bfc10101e51dee0f4877b01551df6080809a80c7132c0314777826e371a07cc13701f11cae09b8e088a3f0b5c28f4039898e00e2202c5290809149e263852680570a0c01540cb8272032a360c7450d811aee3a286ba81ff04dc07f47298e821ca2393c7410e5504ee3a0872680cb04ec03246378e8e18da067c139019d033609c80cc8c771d1c31d47758fc21e4a3b9c82d0ff11dbe416879c8edb1f4c3e4476b8fa61df23b3c7d30eed1d9641087748ec320843b3475f907a201a3aec83d0ffd1d6e42a881a8eb321543fa475790d2207a39fc87310391cf641988468e4720cc3b94721909a20c238fc85f0ec91c7642e88408b0320bc2c0471b90521602385c8270b011c2641285808e0b208c2c043058fba0c1208dc1350235047609a811c80cf04ec03344bb8aba12ea217c74b085d03860a180e0888f050c22340e78282039a17fc13b05fd03ee29280fa8e071d1c71c470189ae37b2377c27d1c0d1b3613e8dac80f7050c03d4075828601d203cc14300f1044609f811080ef050c03b410f827e043a089c13f022504ce09e8132825f04f409740e38282038a06ec14101b9037e0a080de8d87179c6a846bf8e961c8a35ec74d0d9904b609e812c826304f409846b98e921cf2354c74b0e411a5e3a5871e8d1b1d2c38e46638e961c6a260c143098105ce0b983050fb221543d84661860a16046a587de8c7f0c143f087de8be706042f942578d5e095c440463d8b7a2a4231cc4e50719184e285838e8aeb15d431c8a768aeb184c2ba463994da121c50a46138906122c50c4575950a121450f452f8daa1b4c017452b8436026a293c1370102) (ReplayFast.packedGroup 6 0x56c49b87509053102432b874d0cae20a44898434935b11346dc49ab8882109a391c65309fa128415388ab0865125622884950861166639187a68b17109c6b586da8a2722cc2ae838c870313942c9858b135a107c1c085130a22166409f813d1c2a26aa4dec3690b5a176a4d5c009142e04fc09e80ed051600344d5848514c926e62ce8593077a26e22ccc9f3070316641c089b913820f9c2ccc5eb0b31248e14581ea8b3316642c589ad083e16ac2c988150b4e145432789229133121c6a745999132166400489c08b3326b44de889907160e4420f85990b16139425889bf06a60da44ea896d139526fe4de889913b216f44e74899937a0e2c1c889ad028604fc27282b31132003400589bf14c216f452c49bf92da29c42e08a4c937b0e2c4df89bb8b4e26ec2d785a9063f0c5418f81ab1379226644c896d13fd22662cc858b0b3a164c44c49bf935a164c2c5841f0ca226fc28a49c384061bfc40849bf8ca21954491c13d027e0c541868922937716742c987f30b4e16a41e349b58dfe1114103866a935b24644dd800b001a26d44d68a2a936b142c4da49bd828604fc02049bb923227e428589e0923324644f949b9828604fc02149b78f3a07aa4daca211367170451149b18d8a1a124d7c6530b4d2466005800d123126b628589f90016003452485c114d526ae4f98a510012353c50b8239001629124d4c0ff02360bdc3c442df8ab20b7c08e49a7832a052a4d2c64f03f1268e1698304856f0adc3e349a18cb20a54379499f834a056a4cdc21b1be52666119829304b912de0768537022906c62ec85db09ba0a0433786bd0caa08ba0d6c1ad062606c2203c1d3080e1122259c4b70b0a12ca4cbc40b07e126562b681328263196c4cb81fd1b120b94098849f1329265e32d82eb126a04c44cac561086d264e0d1819d046526460cd81a10465263e0ec8044931710944c4cd57065d261e38686f2930717b46d74323864617824c0c5eb12ff0f9c1c5497d8c4205b24bdc485084925e63b387ec80eb05ec00284c100ea10642ed497782f600140ab84c10336176c20c807892eb0eb40d2804492e714d4354497182f616bc1408158878b16bc1e2496f8b72053a4b6c43f12491bb62af86ed0d710be626e84d905f125ae2b4896985da1ae24b3c2e70d71258e4b1838a92cb0d742b182f9099e0a9a4b1c5bb05f60e3419d84d70aba14c420582a6927b156c49e49618a8204524afc53d022925760ad827d02ad256e0c3815892b300244148435099e12d24abc539054d2556113886a92a7055c1618158878b05ec0ab43c1878a163c1e049478186008a49ec4d108950d9e1d18367054d24de13b892e926b0bac05e89338ace04ca497c1db057a08ca496c445065d24a60bd85dc86970d2c1f84925924a0cc2493c46d036611ba492cd57084d248e15180ec923b04fc0a080969237196c219491994ca1704522442f858e181c21782fa922f183c30882c7122b14fc34b4913899e243e2b182a6921b1cbc35649098cb207ea478c2e50ac203ac09748eb85920442474c5ed07191a8e351827a91bb133c21584b091ab12943298432919702bc06f48bf8aca0bb435586b891670e94459460b8596182c35448a589c2037a43fc5c50c3a169a435c1090129207606f80e3041211cc23b84a50ca614c421b47f786ea17723edc50907191f161dc833a8f7b19043d782f10c551ebe320862e8e9f163c2c685830016004c25a84af0ca61d343a585370a7a10d23a6c5330a7210d23a5c0470086077403c47498b1a042c22b87078136025c13f8d8a8da3190430846c38bd60eac1c54021804221aa332c0210fed18f6010881c89ff008427f45f580421f6a225c02108950d76010835c8b3f00846ea4325804237a2154c0211bed0a9e010859e846700841924231854e0c1c154402f84660c441184021804217d42d2874f0e9218b446a874d005e059c2ec4639872218e22fac021005e17ce2f585a68be31fac424459b888624522c4c14b09571ef4213419983320cba1cbc65b086d0c8621f8784863b14340774317823e0c3e17f857d0f1d0bf613984cd0d82112430b885685b3196c0fd418190c21b6a032c23903d1016e22d833e804301944e8802f00b606044dc887f146e1d3c3a685d706aa17640b785f314f6065c0a387a30e3e008402f8317064206ac0224065805e016c0c089b910fe28dc3a7874d0bae0d542ec816f0be629ec0cb81470f461c7c01087a50e420e442fe840703a6112441f839700c90ade3f5832e80c319446be405b805e1d3c3a6874906420c741878a4700b60b640da88dd0b7e29fc1f68ddb056e12ac2ec85d705fa0dbc0308a7902de06341aa8a5d0b4a1abc11b825902c634fc3d78a7d0fd615d216cc05b148e1d3c3a4863107da229202dc321061e07043a787490c5a291c190830f03821d3c3a485a505b218c4017874f0e9a1d242df8a7f117e1ab2017c5a10e9e1d24316862b005e166c2c48e1300b5165e3d081488b2337243854575887e0cba297c7c503d10b760808046805f00bc2f98321062e16bc0d5402f8b42232c01742578f42052a017c6c30b4616843a787490c5a235412b802f0aea16843a787491c2218b2017c5890b2e1b0c2d185a10e9e1d24017862d11aa095c25685f314de23a42c885ad0b5616bc52d846d14ea28d421f81971225)))) (q (q (q (ReplayFast.packedGroup 6 0x1922cbc239154e07a40b885970f7d11d6101801116ca08e40f487b10f8e1efc3f5871d14d60cc21b7c35506de06640b88aa688e711d42c6847294db081c3d0871d1c1e29ae2fb885e94d312842194a658302290a3fccbb314ba1fe252cc0c10ef5295e0a58a5193b619aa521c5c11741276e39e87a68b1317045d341818b4606042c489db14b2290c5288a5714ca270c5e683df002222e45b38a5d04721ec2532c5a914b2295c10185a114be0f7c003838b0722298421c844502821c8c5f38a5b17c1298619881cd0fda05c43aa87e11555297e5ea8bcf14b70a3c4e84a5797a227fc3918be294a327a45d98723175d290e4f38b9f0e462e8a4edc589030217042d18b87174e2e6c5d1820313862eac14789d10b522e920a0c141027e02744ed4a3d8b46168431585c30d5d270e3978a508b1316244e1872f126e13942878a3d087e2e0251ec5a1084e202469e833107220e2c1ef8b78938716240c085a1147a29144e1843f176e2f445f883df00220a3c45c8b6b17d208e4003819703da2ab46a288069387290c2d489c2948716845db8a43175d270e2d089c309ca0e341c7839107be0cc45e88bd5179e1fa410186ff0e7a217a4e1c5a1084e202469e833107220e2c1ef8bd117aa270c5e745898302295c39785c10b1124de50289368b132e1c5d38b9b087e080c2c48a050a1e2dca2c4cba5126e065c272858894af06042d085c1147b2e1c5d38b9b175610fc101828f03d635543e384e50fd60e341c88330926f168c2d0893707191e561d582a683031e5451e85c10b4607e46e7824d14be060452b8a5a94bf168c397878714a22df252ec19717c10606145824d0b42296c51f8be3179a2f9c1ef838b11720e3c1c88be109ca0cc437f81810fcd296e2d082a506260c5452981c107562de41ef8723071e18cc39a851494b32e344f287231721295e21c8a3f17c611143be8b4e94ab2d3c2228be294a70c4c15e82bf00ef16841c6838b00ee0122528c5090fb6281449bc3ab126d293e6c58d8d149b13541a94a4987be22e2522c5a114911e5651e85a30b4217043ca872f0f0e07e41268b7907be35e4319864503811e562d08a2d0b82292420f85a3148a07e46e7824505161e5421c843f148e2f441ef809901361b0c1c780071b1604042c285148f2b16843ca83df124b0e2c1c7839109ca24923cac5a117a216a45e781970dfe162c272838d07221e541984a4b8e421f9a524cb8d14862e52523c43f08822d4a522c5c10b422fc45218bd4947b168c51e8ba303f228fc5b947238b420f7c250835307161b0c1c784110e4528fe2d185a10a16184c30a843707c624d4249863c947b2e9c5c38a2d16ba1a3c51e8bab0b4228fc5cf8a4387be29061c589fb071d28fe21f85a3090a10942d4880b101a20245d28a330e421e8469e871d03f2065c37f832f0662199c11b85fb028e0ff405581d105f928f63c38b7293f713941c8896c8cc304e433049d98cb227ea4ebc13913b12666170899892b300344ac481d89b62072031c13900c5147e2a5851e8b2304e42c8497787ee275a489c5b9122501d64bb807486cf0d941b34a2f881228ba416c64d1059144e1d285128fef16b43fb474f801e1d3a146c3f5051928762668a1c93a7179c4e942678b6e099a4d6c37513591ebe2f187ae919709e446548dd8ab623723dec5e30f7924a62d789288fb717b43ed4a3b8ca235ea486c651121900ae0a0802a944716d451149d5859227524cfc5b5133d265617989948d47134c35147c58b661f12452c28711491bb617386ec8c1714fc30548ad89be22b251cc5bb067528de1658a358a761aa2518c6410bb105562dc822902a928be2c7859508160cec19c85b708e1146e185831904b1146628d85830a3128b632a825103f128ae3278688945313243604a278a6a1a5a0eac1d50381288e0d281569443071c2244077881e01e403b8047143f001c25d4a1d84e61b0250bc6d5142d286e3288da89433192446b4a1785ae1ca23a9c2030ea6109250ac71d0cd5284e2d486410bad278639786fa837b1ae45084143837a04f409f80f10286278402e83e7144d28462f186410c59283e3298d84941b19546d34a0b8bc6369a4d9c3e71b0106f609e813f01e2278409e813f01e206f44d94661899a1982504c5b111ad28162f383ad071926a605089a89367288400689b2940716ac36285d693fb16ac36285d893b309cc2668e02934301f407f491d8e4e21e430b84488cf3276435e46778c2e101a2c8c74504e613342c886c08b27093c32a81f90caa093c2f4872f13421abc6bd82810b2627f4378829b1406156c14084d302da004c00781b70b4e12bc1198679085624742d782348b2717a4397824f0caa27f414d89a10d5e19dc501816d036e36a411985931081280e12786550e5e1abc2f485cb0b4d27f61278dfa93430a544d082c703ed27ee379865903fa242417689f984ea09824fbcb8d13e717045c349ed8a6e23aa4f5c29303f5278e2ad84ae93bf09fc04884db01c5277629b811293b3209435c49d7897a153c2c049d5807e2582232c4db08d9117e22f8465054d274e1d2838c93a3065c4db49cf8596272e0ea81a88c2b0e34204838e885f06942da899f07721844217861480b716ec02d49c98c26142c4e3c5a5086d27060fd827503f926fe1d38388926f17b4423491385c2) (ReplayFast.packedGroup 6 0x22e4502826d09e20d5c0e4839b000a1d2c0888313034e21ca1cdc595081e103423b894d0736222a414c1a7033e08ca1abc7db0b4209b42d182d903f2294c12482a4856f1b642d0800510520d5c3e98475056d0d5e2d189c3056f0d5c5e78bb517da2aac1478359056e350a414c5a305b207e41218a8b049205ac3e987f910aa252c11986ed8b421914317862d07c61bb435c882907190d5e0e4895107220cc43f687e90eaa1cf433583570dfe2d5a4a8c5a104da2dd44e8828f1709252e529839106620e643f64855979e16f45f547f9969616f45aa47d3940216f44f746d98b462e342de8b9715162e245c782b18b7a2e5c2d48b93172a168c4e18b99000a1bfc54e8359065e1f9c3f488610e7a199c35b828f16e21b6451f87250d5d02960c08013014907261018207168d04b61ac8aaa814b060442a80a517ae2f342d48be10b7a2f945f183270b4616840968a8b001e2ecc10181c90bf611b426784d9121a0ac45f382370dfe07a40fbc7d30cd507263be8b7c825b2f342d485bd17ca2f8c19385a3169e11cc103812d0ff21ea43f58bcd065e0d640028aa8825b2f845f18593049e2f9c0fb86ff12a20b0434640a583022154052812d0391229639786ae83932f2c5ed85a30b7a229400785bd0b5207245d88203072a1f1c42481e90cd208dc35b894b0563168c35886af099e26720e4c5bd0b520e543d487c710922ec41018d430292052c334885f03d20ac40e486b70e8a08dc16889d7114229b44a5cbeb12960e4a536c5a30d621abc26a899d8aca12ba452ca8b17b90d163f4880f12f504b642a83270b4616842d4812d17a22f3c4528baf068a07e40fd85fb048605a423684db09b2135c04a85df0c8a0aa2452c2031147095c19887538fda1d0e3aa87e084af16841c8838d09ca109c40888090bee095a1c9c203084a1d4c40487a11a7a052c2fb8330868b003c5b185a3151602640fc8b5d018208dc2128d5b015504b600780c50b7a003c19385a30b4204b42fd846d099e136c26c84d7068a0e4c10183950f521f1c4248149029607a40f5866910be072411b82d105621d1435889d71296228a1cac7eb1aa62a1a1c9c5a90b462d7c5da8bb9090a25ec48686b10d5a202c40688091776198c11b87251466218469e86ff01560cc44ce86d707260e542748590868b168c0fc81fb012a090c154816902e719142ef412d8b7a003c3be812d090a2d62096c00f0efa05742d084251012204c3d08d3d0eda0cc4197839106b20e341c5855d025a22941a282030ea607a40f58149029623343a182d1056209940e4813502e522962d18a8b0ebb00145574345864e001442d40a5830221541938473014a2d341a28bda8e3b003c5b54345801e2f2c10385a915121d547078195068a1d7460c434595121d9c04580f7011216f43d98425072214b440480491a7a1c741978669068a0ff42c889490a8a103c1f840a58302215400780a516962d042428425101234f41978359000a2a5a052c32708e602945e880c596d6121421288091a7a0cbc1ac8005155902962d485a3040e031423c8b5d18321d745b18a8b175e29b43df81e9046e029435888a5114129b669e8a6d066130665e7848516d12d764a58b63090e2f4a4a5c5bd090a2db23aeca8907331d541abc1971c1d031610385a90b421ecc212894b07222024259838d0ee234f438e8a6d0d1e278c0458089065e19a45e78b69097214b406283570d820e643ae885690ab2d740ae885496bb2e34542ca8517212a463978936950b2a143f4880f084a003c2428b5a951b1bfc2c54a8b849e07e2544c8130fda2a1e2128347065d2a161978359000a2a72541cb95087e2e42540c40f008929fe1ac832e94f7136c04a45fb8a6214e41c64181830217ec53ccbdd131b16fc5d045fb8bf606044c689ff94f216fc53d45c58b4217120a0c43913fe11140a04a7d8872168c5e8843f088a2f345a58433013210d426a80b509fa12d253dc4390b4227d42d189e7174e2e7c21f83df17461b0c1c7843309fa29ea53cc5a113ea28045f78bd314f210fc1ef8be50d86126c53dc491054d26362fd818114e2263423c85bf14f316844fa8a0117a629261ef86c3071e0d4c2e2c36d0b8a0a9c2af862a931b29c453c85bf0b4227d45008bef17a60f7c52486c3071e2fac27e8509054e26345f94a798b4229de2df8bd317ca0f7c1c7838b09ca0e4453ac783084529c62d089f51752279c5cf83df14921b0c1c7838b07220cc400887e916ba203c5388479090e0d4c5d1836d09fa0a9a538c4e5174a2e9c4f38423174613f428482a717562636331849111561bfc4c645fb830217ea534c0c1013129962ad84b493eb0f4c1d0838a93e310e42d18bef17ca11145aa8433013210d42ad84d5016a12d22fdc5c108ff16f45d444758a121f6c192c829071d06062d48a650302168c5c7847514d211d45ed8ba10b462f2c5ec8bd7032e12840038aa702e2201c16d87a906aa1d943f5835306620f5c1c8874b086610dc07b832508a22d34103808a88eb29ac5ed8ba10b4627d45e589f117b211d40cb8bb1145a2d945388427084a151c23f8007154e05c440382db0f461ea43d2835b0f5a1fac3908331072a2dec0fc871b0f0e08dc30b8bdf02c61bfc51085fa94e320243d0880714df001c5534a6988722f2c5348bd694d710fc5ed40658406)) (q (ReplayFast.packedGroup 6 0x6044718b8d17a22f2c4f781ff0b4211d42d4892b97aa22945e748e3948606042d480a103fe27cc2e08ba5174e168c2de8ba91386234e5d588a58dfe19ac3a1884a8303060440d88a50b822e8a452c43f0b11219e2d188a4830316a40c041cd872207323a7cd4d08490606050886713ee06045e581ff0e9d227e397886890cf219c5d385c117a1219e05089f703fe219c0c0488b8b822f4a433c74f11462f3a3a7c5c1072a2e943d487e08393168c2d0838d0df20eac4204181974605062e08bcc81bb17045c640a1830202842d481410872168c06e877d10ce10cc21a809b0132004c0e481090d7e13542ad82a70b46003c25a8a8b0e9d219e0098a83087203743be886717b610fc5be48678872026440d877d001e001443387b9170210fc101888b046e21cc3d8488b96ce22242598be5047a122c49d488994da1b1c3648d8a90cf206c2d18a8b10cd21ce0cb885a90cf219c2de886f887e2fba42dcbe1087e2fa240dcbd1087e2f323dccbb3087e2eda06ec01301b90436086854102e706ac43940dd91a6206c3e58327028210e42d18433086a05cc06e82890b7a0b3e5e8844516950a265f7844516a907661de874a81bb1f2c21c85a30866199c44584390b461f2c21984a5092604b421a855b02820a9c0ec8005112e216c06e8a5f06b21ee41f9868f0c860b3c34f873710de05b44a485df051206dc20c8233020a010a437c5cd02ce227c4a1892b1282071c17e42cf8b461abc51e85cb0b92103c16747b988f2168411b86ab02d607a43e087ef10de0d220ecc4390b461f2c2198435025a222c0a084930ab60a9c2528517000a2de442d80dd06b207642d086430e5e28f4316840b081e059c167c89f11c6006444441d9846e091c35582cf0f3e0c4c3dc8195121d05ce2d182d9001e07e41218a8b03b21a8c2c684d102e524e607487b4921f011c20a804091d70b8411948d38026234a3cac3a10f29234e3e584390b4610d4278850b0866156c523814110ce168424982a7119b0e841c5840f00862286475804491172edc2228b4690cf27c42de8a7c90b72a5c2228aac90372e542228b428f97291c52a47b5857e04423a9c38f0c2a243a3a7c5a30b4227d432185170e5e219c6af46f18b1e165423b46d98e5e1bc2052c433014a10da0b9c6d902fa05ca36cc2e10466266414a88d28ccf00143a743578b4604cc4ca82ef0d5e172c0b6432585de04ca0ecc5a3001e2a2c532894a8143060400980a08393115c085809a8327076403c412d83922d4c1008bb6814b14c423b40a18b5202940c086d90b4602845e88be90b7a2fbc5458bb7000a2ab41ac832f0fce1ed40cb82db170205bc5ed85a313862fc41478193147e366a050c181014a1b6400280a114020c944a7820310aa1d4c09640a1814202940c086d9064e00140078749064a168c1ab87cb0cce26e440d87ed0fd21d5439e814b029219a40ca816f0d6e05b435886af093a124c426c7db054e1064208804490370c943e5866717620c9c4dc800f0b460cbc1aa888b0cd21adc35886af09261f6c0b6817d02fe00ac435873704651f6e0b386210bbd1f2e002823702d2199c4a286690d6e2ec43e58331065e0e441aa85df0f3e13040ca80448ccf080c5d843578db200140078749064a168c2d083570cce080c18f812d0fd21cf433486b70d6212743e9c49313ea0a9a333c3270b4616845d789e9176a216c4fa89c3065e2eec3f486ff0e7a199c35b86b1093a1a5624982a686af0014192823706ae080c3e5812d84060cc419783910fb6297c4a8812c86af28fc5ba43258b462a2c42a8a010b421f4c0cb835707220cc43f387210bfe1bfc15b850906490ade5f985bd17a9028615b8bdb0b520adc0c080a50db20c9c40d81c9014221544a7888b0cd619a4426869517b921360f4879f0f8e17dc426488b909604ae3aa876d1116052a050c12b064e206c0e480a103921adc45086688143001400785a30d62028424980dc9143212c3aa876d02962ec4445c19103d50286002800f064e168c35886af09261d3c4ca84771142233449c80a116c904ae193881b039208dc0b58169128a19a435b812b0b4224344cb872f093a190c1f8863282570c9c40d81c9046e251433486b702d205ac12382530d1e168c4cb86430c8a04ac3a683bc825705ac002800f111626e409549978b4218bc31685df0e6a265a095c12b020a08ca445c5a100861d2c260840f0c5d206e002800f0b460b640fc82431516252c17081690fa6206c4458787052a13cc119811114a5206e3a683bd0b2a1044209881a91170b844458313054a03a4529c04703ba010a500cbcb13af16f45ee494f975e25362de8bb88a5f052429787a68f971f2c3f649498c8610442ef494590961db44a647b98b46168416682a90de50b3e2d185a10d7e365c379412b825608dc0e485a30462251421a84370286133c11984770a7614f43dc82ce928b234c28e85830b1a163c29880df07e2251421988a1119a252435183f50aae16444a7499d8a6a198a3dcc7b916a22d5c52d8b46929b07a45d848d38a2e16142ad88d28f7306543dc8b7492970e5c21a84cf08ee160c25a488b93320aa411982bd009201e42c785870a2d0ade0c080a50db2168c15b8bd116a616f42d48bef17d2270c5458bf1176e0e6e1008a5a856f060405286d9064e168415b85ef075a) (ReplayFast.packedGroup 6 0x8cc0c682890216210414d85c906a605cc20483bc82e706ac54081728ccf0c7c03985a113ea29221a8c33114c21fb43a18ba4839b07fc0b781cd10b50a6e00381ff0b460d3c02283910cce07f4358829b06a1199e0ff85a103de09344ec8351865629845d388d317490d3e260807906d6177a195c32b0b7e1bb2086c32700e607fc2d184730f9600bc3fc831906220c6c13f828104ea06ac0fe86b1069e043470d8ba10b7e2fac5f78b97114a2fca1a7c1ab000e0d3c2d08011051203a41c7838d1002138c167434f83560432039c3270cce1ed4008800706a20d3c3ee82b70d56042c0808073063209f414081ab0bbe13043d980448d57025c455846d083b163c29c874a80e71ed43ee822d0cce004400382b706a20c9c4dc85a30b4201cc21c832b012e16fc0858bdd092e129c15386430c5e18ac6bc86ab05e23882039c7b50fba199c0088007171e0d3c1a88327137211e40ff87db07221ee440d823310b621bc2ef84d30d7a129c20e8073054e042c3a5441d8086107408582a690df077c0f2804490b71bbc0f0804490ab16846c9484d83aa263a40dc5a105c6203e17386328f7308b42d185a103fa1a8c3dc830b04c21aac322862a8f7306ac0c68173008a106c2ef47b5864e199c4dc847903fe168c3e5802f171e1ed44078235063209f414081ab174216fc3dc8bdd065e125c25383550bbe190c1538007020e0a22407c2c5057607f449a80ec8f6b00bc2d187f906320c4413a81ab03fa043600382890f6a163c08647f9846a1f7600383928ccf11e41a085a1063e0d441c7838b0ab6199a3edc3310f731fb43f48755101e052c2128a5c8f67104c1de46ed90de2f92333c795092e27fc2d08a7714e116765228b9086af0e3c1c5855b0a661452195cba7087e2e8a167c3dd0f290a2602087dd008d066616181aa830308b4162809680ef028403b8180818b040428b40778b5201dc2d180c5087210cc0cc800f000a0adc04b810105122de215bc27f059d0a260cc8077000a0e4c2d180c5087210cc333831f001e10d42ad85a10b7a0a2415b822d061205fc13f828104ea025c0b681010a2e0a844338869096a13443ed42b784220adc0808097059f13546c542b78ab6145c6db82330b42164c0db8645096a18bc2ca83f08513066403b85a3018a10e42198667063e10d42ad81ff0b4214241ab89f5054e124c4a78855056e296c5cb419980ee168c0628439086610d416781990b7a0a220ccc02f0ab6168c249824f1c3e0aec11a8319063605fc14081ab02da1abc333884c818b16a40628bcb018a2f6c3fc80c5064e01dc0ff800f000a1d241c98b8f0b3a0664116828104ea1ecc4338a00833300141c981ff0422206c37688551556093c1ac8e1f03321ee40b7832b046516762ce813f03b1211615d8e1e8ff3031401787f91037164c50047f983fe03145c787b397b21bb64528bde87270b14161890f072517c62f889b4872b1cf433540c580ee07fc2d080c5072a2f444f7847512550e5603b8395000a16f406281ff0b46168418f847513ea0e4c1ab822d063205cc0d580790082024c21984350ab61e54249894f10aa296c5f94357800a16844fa83930422168423a800f0f66387c3dc82a50466142c309810101de06dc1f183570dd91ee62d081bb05ce05b42e3862c8f671684124816b049e08cc322862f0c5a0f8c35c439580ee0c9c2d185a1063e001423a83950b1e185428588cc872b00bc1c9823506120c6412181731c3e0eac152850b086a0ac421b439386260b14161807900810ac62678476818b01dc0ff85a1172a27945c68b9308ea2e6437f866b108a21842d089e508ea2e645ca85a30b7a0ac45cb8b89049e387c145894b09ca0e3c1c68435086e0f8c267879480ef16a403b80c514d62f5a062c077018a216c541881b03fe168c2d085bd17ca0e4c3dc89d114b60a2c44f8be68727206c2de8be517c61f2c007885b087207fc2d0824f0b262f9c00286ff10e622244a080970722042c080838d0716157428a40c580ee10fc42d8a83103607fc2d185a10b7a2fbc06287b913a2296c145889f17e1095e0bf816c818b10fc40d85bd17de1f2c0078439049e0014444809702022e0203bc5a900ee2f2c03b81ff171e003c5eb8bdb018a2ec45b2848507262f62062c0c516c90726127816c818b16f42d1897b072a20243d488491a7a0524334832f17ba05bc35b8355049e1abc4be85de80ef16a403b8be317a2003c062407780ee2f345e78b8d03fe228a03bca8504ae01dc007831f03921fe43d9872f10a91ece2de872f0f662f923fcc5a30b4221a449b82bb0a1e08b418482a08f67253c5ae83928393085c1088db7046605f40e4832b836e05b20e4c5bd049e07bc0e4850f170501de12b802f001e16f403b82350486386c2c98b8284af2a140ff800f000a095c5f08b690fa62aaa12bc25717ce297437f8a5684af095c37f866b10921fac6a9832f12f60d6454c42579562065c1ac8257065501de2d18313058a0b0c15d807703fa0e441278be50ff22d743d948e38dfe22a23e9c97b06b226220c0c18111c61f4c5e585c11289252e37f86da928b1f4c5d049438216025a4a0c14b0bfe24ee39087a48fa7168c21c8433086a156c2d084f112762e7c4f785bf0fa62f4a49dc4390b4610cc21a855b09e217042d089e70b7a1f4c5d448e38142))) (q (q (ReplayFast.packedGroup 6 0x11e470c80ab16ad353e5c0814f1705306602c80f494f70f9c4924a5982020a22032c15d0b8201920d8c5a30361256632b895888eb17b423a40758b5e01d24d8c5ab136129162d58a449463194c54543f987f228824fac5a91461144e2f38512938717ac4fa497f84fa0632032ca5900ca17ac1ef800d071e0e2c4d584e5072225b453d40658bd62964032801712fe027c00a497f98ca08e44bf83e707220e3c35584e519660a3c2df81ed19621f1c4b687eb108232bc4e1833095bf293404b4a7b972a2d0c10680ab090e2e5a3b5c10114f61df2167c76b0a0a0b3a52cc23900ca2b7c52c85eb0fda204c1ef838f071613941c8832d183210a2526c4df1499306623c835506a52b7e0328017013e00542f5823902e214bc100820303fe0f9c1c784e514b2204c42d8429090e2b0621c8d4915820834616877d16792b0621c815f0efa2cea52cc7550eda201c0c881ec80cb019452c8007001a2a7a52ccac5113300045cf406580ca2264003800d1539226656080011719019644c8007001a0f7c2f5838f071626ac03284e50722306454b8487015522662f5806514b200041f38abb15b60e3c355820d09ca2b7c56e828f113129660328d41090e29623c2c36d089502ae2148785102610e40554d4d8b7e32c260ccc191a9708345574d49991a351e1068c8e9a8b04040764d4197a208345e94d3984fe08b2534c5bf16791dae16784f9021902ae11c876b0eda02ac53481e894b308e469c843908822bbc5a58b7902021df404b81ff14b134fe21c877c9a77143c3bf4d3990b6262c3c2876b0eda0ff405581e904d608040314d018c9617944604cb583b60b2c0d748e586aa2392651c43f1a5d30660038aac97db362c04c4bbb8b7a328a5dac5eb04192e6620b84d106fd29a60ff8a68972717b440a4065887e01925c4c5af0be52d9e5b38258921b125c363890c96cf09dc2ef4b5d87c6360242dc8130fda18e2032c85b00c92d460c58df2938710e44e14b41801a2f6a54cc7c70fd60cb24e1c649138629140ff86fd03d60d4436d4a8783fe0562542c01317a126c632489b09507120c4c54a81871e1bac315489f8bda227a355c5ed0d5529f62df8d1e94ef19b43074a718b7a312a536c5c118e129ae26786b094cb05640ad8179132104d609a8139014d29865248bd290b7216c3e34a5f87ce1eba52ec3e717a9295e2728a0494ab17ac0a74a538bce0832524c3e71355291632486c50d05290e2df8cfe913308f444c4a3f8b7e17046164a3d834a06ca51bc1e100f1280632085da93ff16fc69c49ab88820e2c1c7839109ca26aa3c0c5ed0f0126ae3c189aa93ef030c05549e78c92279a4f9c5350c1927c6352862a8b9b17340a349ef86aa05c416d49e98bd235724f3c6c513861a1429d846e8e9f083463c4263890e1d3c13149e58bd233924ecc64913871b1434449b9820e1d2a1f6c3ed17b926662df8d00932f19244c7c6c50d592626362815b0d1228dc342497d8bda363a4bcc5bf186525460ac8953045d21be2f6886e929f17b46ae49458b52348a4a1c5af195521062d788409277081465749378852355c1964931857608ba1d9c35508720cba050c3b3014124ae0618088921f16a42d58be891cb0e4419643eb8b5216ac69543d987d60f6415348d38b563492466c50f140922960398af691470c2c0d5489f8a1e0e3218dc0c30635222614d833090e70b2c379486f859e140c27b810c90cb16ac5a942cf871e0b3c1c6485f85d2070242dc7eb1aa618e61988639084d21566d182b887971d7c1e5484d8b563472420c5ab195d206e22184268ff30b9409747f18b0a04ca3edc5af0fb51f762d487dc8fc3372450e47dd8b5633ba3edc5ab19691ee621f897a8f6b1dc43df47b39a8a07aa3a1c5a9163d1c8e221897a8ddb110454446ab8a1e0e3a333c201029117f610087e0856b0ad408f4187830e08840a945f98dfe217a2fbc0c10155126624c890c8b9b24ec2fe459d8e4217e21a7c20708860d3a2ccc20501110eee2de8bc686df252c0f583518eda21921a7c0890b321fc21a6c35912590d161ac843f063d0cae1ac8441063f0d14197431b840e1114044897906610a6e47287e682bf10fc2208c2a8217133c2374077808201142a0811080e701dc009807281430eec153407380ee02842d480730b46042c21c84330942057c53c41cd8202025a0b9c5bf17b9057e2d184330922126c25184350b4213c400382b7021a0c5409f831b012e08d2086c795054e0f441c5410b80e604345c781ff000e07342df8bdd0942042c1a8835307221f740b9831902be08d20e6cba1021b01cc0ff810d000e16841ef838b07220d42086cb8713ca16fc3918b9682170d5419787ed0eaa052c1b7874280e70d040ff85a300e6001c1c9810b063209f4140827503560d3c358804506560e441a8859d171d042e086831f00220c9c039800703fe199c5c7829b02be10e4439832b02961ea43f58645021607341a985df07ae0fa43638d8b12860a9a0e6c30b06aa0d34196885507222132085c0070b9a1bbc0f0885b06a60104204810b0779057e18581ff039a0d441c8884d10de1aac2ef86b70dda052c0a48195008e024c08588410e86057c0b889310bee2aaa3a1c19717491bb63d3873d0cd22f6a355c34d10a90a6e0868011064e01cc0038667171e0e4c116831f0356) (ReplayFast.packedGroup 6 0x28c06649218ca6127421b491f85760b8c11949118caa235a485c64101a123be45985b313a6167c6fc48c9889a0a9a463c38b0b3e0e32461c5eb074e258a442c44d09be369c2d1833c90db116464048598b522802395c4dd08160a9a345c42b0d15120e6218c4b0906311a2a9cdc506791226228843287af0f5c15343cd90da052a180c3f507990ab603c82ad00a6015446142ad918e0144477426b838e268a031c4b90272018c03f89011206151c3a380cf8b0203063ba811e80c712e42ca8063019e005c060891f110a1d1c03c87770aa6153c46480531221030625c872b01821d1c49084d9013a03cc50340cf897204e41568547019e1604180820a819f1dd471180fb019e09ac47a42ad89722404135820a80c712e409c874504e638bc06782ad010621643858547121628a424480629c5f1d1425c8595002e1ddc39585530a9e2324442891100a601e2442c90b00362212716c313063208ba715c27f01b538a622d87508fff143470d81ef0f0d0f662ae8531089a0f64153859f0ffd37ee6a884a51bf603ac1cb4e2581de0afc1514e218ac2159c1cb49e18ca217a44f04e1d881238661b8833a9c2f158c19d8409087919962d6833b0762199265bccb70b7e3272443c095012e07fc21c88868ea31d442194913938613dc153413d827a244a3a8c13d0ea110f609e843c9b8b04f46e24d9f827a367a453c13d114d2a6609e8a988ea704f43a94c81827a32026afc13d1abd29ce09e8a7291d704f4475493d827a24f26d6c13d1b591e1609e8784859f04f41674a65827a2992050c13d01410f6609e83d890df04f44374475827a11d23cac13d0f29171609e85c4905304f4414445f827a117a4c8c13d1321264e09e8992925f04f44974965827a25921b3c13d06cd258e09e8962804304f40104665827a199227fc13d09fd17d609e85f4889704f4225435d827a0d722cfc13d0b3d382e09e8e0a854f04f41534233827a08ca34ac13d0ca60e3c30a843707c61a52709c13d1c2a384c6b44e15873a0e2a709ca73071d37ee1288dfa9c23363c2d78a390c12176a706c5b7029d382625088809c0f19543f94e05874a179c3064e038ca617ca6fbc5eb1ac926ee21c897a9317195c6d4493f8cb6117410f868a92331b3401b48e98bd60e2a1c0c445127d0c566fb8426861b16dc2f942a18a120e9447441438882262a09ec13d123104fe2d78d82827b0e040a1813d027e0c5418682a101de0a9432c85ed13760e32150c381028604f409f8315061a03bc1504e018bd61fca6fcc3a507fd37de27280ee9bdb08dc23c88869bd30da46dc4de38d5e378630c85d69baf19446eb4ddd82f605b26edc5e30e05375e2f287028db3194436c4dd5885a169a6e9c0d508c6025a453cdc50f9a229c1534dc588c2119c153424184821b026e1c2e70549370629c84709b6f05e41078db702b136fe2d685dc9b5b16bc6d6431f88720c7a6dbc5a303f1350632d82e51a8136ce3b8892a9af716bc0c28d7a9b63369c06f4dad9be624bc0ad4845849e211451844f38d1a1afc279853b1aad05ae346897302d61aa26d3c4d509b610ca6aec4db1ab92a2e32a8a8a9b4716bc71e4d9f899e14ec15347d58aaa1d040e987d492131ac435c482f88de20bc2384295852a24226cdc7090eae13ba1e7c343079d0b2616481a89b270b841304d8f8b76055a6c4c003026536162d485dc9afb060c0ab48af83b622ba6bdc1dd02ad35b629e847083df07bc6ab809301e50456162811488ab0b144af416b88aa05aa475c27511d535ae122821103f11d863b087eb00460cbc06084390131359e32781fa9ac316b41b885da9abf14c42af82a682fb06dc0be816c9abb024406f4d578cb610d254cc5fb1531354646a84a504a228b400189df017d353e32a824f0d6927e670f89f905b1217642e8cc71996110c603485d9a9e21746064d4f888a11046744d4981da350617581fc9a63196c0fc45438a86044a489c64f043a07e448981fa9903193421985b70ea105ae326843482cf1b14324816b02ce1abc31089fc985b05ec6f94b5782f618740b64adf8086103c027874a8d2f16a432086110c1a0b2c29d8696958316b40304a99899e1d4a36cc5e90db129ce29884cf0ab60a9a3a8c75106791f663ec8688942b0b94151496f85460b940774957820203ba49ec93d07460d741c74751867e24f421a46dd887e262a21ec33d0676133c4ab435b874e0cea086c35b0b7e01941ef892513560e3c21c843f07020f7c006810d001a10f41068bb8821b0434240cbef01fb16ac07e410d87be0e3c36189c30caa169c2e28353092e129c086443d99023074167810115bd10ee11b816286b716fc1ef800d124a10fc57c820d15ed0b7e0c5899a826b16bc03040ab887e216a053c22b0ea101962e085eb00ca08e40ae8b57014e16fc21f809f124a0f9c5e98aef0b5e36bc00a8bd503160a3c0ac8a2303da07fc5e787bf0dfe2852053cb5700ca08e42df8d4107ce0e3c1c589ab09ca0e4409a80ab0902249421d843d08720e2c1c8838f09ca26ac6a48ac10d5607fc0538a9903d104d6616896f1855029e0ff81e90f8228cc09a87c310c208ac0008a731a622cec56d828f02020d6c36e80970e0a030417b82df014d2d5e1ef8a4100ca0f7c1c58391071e0e0427289ab0b7e003411c85af1a9e1aac282878506a6)) (q (ReplayFast.packedGroup 6 0x1a9447f8353068633d4029c28f1a1d00e616582c7003223dc01a8907006200cc48280510a76367c15388ff09b6226c139853b059a0b2c16388b5026e0b0447a82ab0c32188430f87af0a4623b447d866305a625dc36f863f0b4e070c2e388de806b0b2c1638033120a00c416088f505ae00e415380351b3e136c47f889b0aa21a446bb87fd143900d616582c700a623e4303803100720a9c01a82c111ea0b5c00c88f7006624142648311060e021447f84e30aa21a446bb88771b921b0435d826904e2197c47988df0cc6171c6c180b304b9021616582c7058223d416b82cd116a0c44155830709aa226c03f80850d2623cc04e88c50ab2046c08e409d926a02f40058260810b2874041c8511aea03fa029c03100720a9c01a82cb058e00cc482801911ee0b3445a82ab0722020c2ac85550aa2231447d88ff1b3e135447e889b00fe0274194805311e61a4c61185ad066d014e49a80531106006c202408385960b1c00c88f707fa00c401c82a7058223d416b8033120a132402882cd116a04dc15585810e0a1dd46dd8d770d2223fc6cf84d500fe03fa03dc1370a96021201cc2cb05820b1c47a82d7003223dc0198905099200c402882cd116a04dc29f853511f224041fe86d50a961e2a01ac2cb058e006447b8033120a132401882cd116a04dc16088f50d1e00d4153853f0a7614d401c40358e4a00cc0188019058e00d42d589d90c92367c35640358b1a1a3c16582c1058e23d416b8725120a284c33186cf1b9a04ec26a88770fc2226a019c5c300620b2c163801911ee174446f8033120e01ec2d386010c3617a447d8083006a1c6436582a68107155416582c1058e23d416b868f0d8a1cb44ce887512021d5c36a84ee80f70b2c16380310066241c2e888df003223dc16688b5026e0b0447a866d006a1a3c363869b054e23fc29f853b0a6a12f401cc8f911fa24041fe851e806b0b2c16382cd116a0c4415586bd140e136444d88fd003e09bc01c40338b860c1c01a803280a30b1c16583070e8e1d043a28903120e241401985c3006b1b1c35c86df0dc2169a019c307054e1c4c35c86190d32170c2d34031858e0b2c16088f5059a22d42c285450b06006447b8137055600c446282d5006621f401a80510b020fdc47d8e0b0aba241c3b7890080a30b1c16582c1059a16142c188f70e82241c705855f0aca23ec07888ff06860d4c51240358b0a151416582c1058e23d418884c3099212f447e890511fe38dc2ad85650d1e240448386d50e5100ce15580c0806304dc2b6856b0ace241c47d88ff0e8203044bb401985560b1c16582c1059a22d401980311106006408f82a70f121cfc17b8dbb0eea23d445a8545026e00d447f889d118a15842b6856b1202241c47d874105ae1b5439483fb09da11f42c04019858e0b2c0188883059a22d415584b909ba137c0668905113609cc10582c705960b3445a82ab09be226c00c88df019a03fc3c7857d05fe174c4814031859a0b2c16388b5026e0b0447a82ab062600c444d807b0972137426880cd120a23fc3a282730802005c03c80ff0f1a05d404180cb118a014447682d304d60c1448181c30ba6237a200c273041501ee189840100f60004223448f8e7e13b2200c02900660a9c2a282c7059600c444d82cd116a0b0447a831105560c4c18380790012002c025800d008e3744462870111e60b5403f89a8806b151447a8567113a2312018c311062600c46c6800900f100ce16682cb058e22d418882ab0626163429f87130a7614d408f878d0f1e35d4041857d006a00cc0188578806722d447e889b0066011c03d4033802e00cc29388de806b22d447c848f120223f409b80491106100401a809d11362bf458389c5098e1c242748b05160617ac1364035806a15e604d80e2806b005c01a8067039e237a247c07d00fe038c45680170062237c4418401039e019a08dc0a305960b1c1668e331169033626b84df00fd028e16582c7098a123c47d82c111ea0b5416688b5062614742bc85290a4a23f4480855d14e60a9c47f84db09ae226c47b80a304e6046c3cc8083019a005c00d8883009e01e2262c2cb05820b1c47a82d5059a22d4262852d11f2105420988831206047433b879a898b0fcc16582c1058e0b3445a8745026e0c441558e310f2e0bdc6ba870501fe132425f84cd00fa23dc47f889b0822039c71a88f8811f1d1409b88fd098a16040478e30891f123c71c476f8daa1c9a247c2c70596123c47f82cd116a14a43b784cf11f938e616382cb05820b3445a8e331c61123e16582c1058e23d416a82cd116a0aac08e87971aea047c16382cb059a22d416088f505aa04743cc875b097e0c1c294852511fa24043b7858509b6135c44d88f701460d0c247868f0d22241c37186b88edf0b2c16382cd116a1494480851d054e0b2c16082c711ea0b542ad855f11fe241c348872d10f61dbc08e4e378cea1af271ac09f05960b0416388f505aa046c3cb8d75059a22d4155852d023d38ce15580810f2d38c647a889d85aa0472042c3fd019d02066ba811e80ff01fc44d808111f901fe042807f113938be14384e11b15388e1728132805b00b46c64c81815a2652625c53908220a9a503c4e1050e1af21e7c54f079d04e609c84cd1055280653985310856104c1c5851093471a7c3fa46798d3e134c2b28678819b) (ReplayFast.packedGroup 6 0xfcc2ca87470062240426288c5007200cc48385250b1e04dc20c840f11ee23ec264882b0e0a20fc39f83f909d623b420f86270a4611c201cc525026e01f407d8d750e12132426688f7116e226a01ac2cb058e23e40198907058223d416688b5006224042928747003216541f9858f026e0c4418386751c6e19e434c88ff006a01f407d8d750e1212f447b8371086e11b201ac5950b1e10dc238403385960b0416388f5059a22d401889010a4a00642ca858f06220b5c36a854b0066241433a8e370d1e1ca443a8d750eae03ec276807d083e11c2019c54b05960b0416388f50daa0b5c16688b50a4a1d1c00c83f3026e0c441558307098a2314019807d0e4e21ec4158139097e226c06688fe8067152c36a82d70a4a0fcc09b80fb00a21e246ba87290fa21c2434786930522133447981e7113602bc12e40318e8e00642ca858f059a0b2c16388b5058223d4018890500661b3c38786e3120e0b5c01c88f90a5a00d447f842b08da11c403e80550aaa23ec20585ad0675015616582c1058e23d416b8019059a22d415584c5118a0144394868f0d26237405e88f280a314b41f9813710ea21ec6ba882b05721324441841911ed00e61f984150812220c47d81d30aaa2472019c2cb058e00c448280190b0e0fcc2c78307006610542088409110623dc47d81d3099200e433185ef073e18ec2888835083e10ac40c88ff0686153c246868f0d221ae448340398596006401984150b0e163c16687170072144422c8041078100e601983830a4500ce16582c70062241400c85950b0e163c16688b506220c1c47c852d006619c433e803908561444028890700aa15cc26484cd098a23dc44d88b71189015621582cd05960b1c45a88f90a5a1d1c00c85950b0e0fcc09b8055095a0d041e888fb0aaa0f2a02ac2cb05820b1c47a82d7059a22d447c852d0e8e00641f981370d1e148c1c288fb0aaa37f2028ca550d7100e616582c7120a1d1c00c85950b0e0fcc16688b5026e0b0447a82ab060e23fc25f8035120e242435c814f0c4a189c47d88ed0a9e0b4c0e384c50b0219844628775113626844654035897e1d1c00c83f3059a0b2c16388b5026e0b0403d88f480670b2c31a80190b1e198c2d4803480631d1c31a80190b1e0b2c33a80310cc616a401980358bc61842019c5870b1e0e7c3018dd50a2100c618880190b2a38dc347867507e6163c16682cb058e22d409b82c111ea1b3c37186e70dca36bc48387f30b920b5c23688f7083e10ac47f84bd0aa21ca443b887b0eb620ac246852d068623e420488fa80330b1c16582cd116a0b0447a8311003215c42bd85290a5a149447e88f9120200c448382d70066241426c86751c6e1a3c01a89031aee21e430b8637089217bc0e8899d11be1b9c2e58dae806b181c2e18061133900ce16582c1058e00c448382cd116a006429289010a5223f453985710a3a028c4628561054e135c26d889b04e623dc47f869111ea0b5c5148871109d00c616582c7059a22d400c8525120214b447c852911fa0c1c2af8d5f09ae136426d88f7120a226c01889030c0e1864065403184e60c1c16582c7059a22d429289010abe1b8c35c868f0a5223f42bd8a2905fa215c0e3861711da18dc31385ef0a46267200cc2cb058e006447b80331206100c0188051060e018c29a82a7010a226c02a8039006a241c47e8d9f09b223fc48285510d22164202ac4b905960b1c47b8403059a22d409b83070bde1c4450986370d8e134c41f86b911fe20ac2a88906806b0b1c16580190062014401980630a6a0a9c042889b097200d447b890308060b3445a8137058223d41558313060e00e448382d700aa1b2c269866311fe1b3c2a8878a80ab241c16b88f71206100c09b89050bae09cc2d08d730c5a074c441805500f2005c202408589720b2c16388f71206100c16688b5026e0b0447a830709c213544828a1311fe00e4483807b85ae15443488dfc80c700d41e480330062014400c82cb058e0b0416682ab0626240403d8085011e018c2708a1280f70b2c163801911ee00cc48184030062014416688b5058223d418882ab054e14fc29d88f911fa0ca4261807b120e18a44768a21107e05d43b980fb06c601f403f801701c5023e16582c1058e0b3445a8901006a0f2400c88f70066240c201803100a204dc15583130b1a12e404288fd00c6138426a85d711fe16ac21085470cc61c14367848e80c723f425c88f5116a240447b8903080604dc44d807f00c603ec47f878f1aea134c30b8709120a101c510854d080a220c00b82ac810b0b2c163801911ee00cc481840300620b3445a82c105560c4c6cf809c806b0b2c163801911ee00cc48184030062014416688b505820aac189830711f6023c0428901006a14ec6cf82a7013b23fc26d80631135021629a8085054d023e18387111216282c50986990d71021629a80390c5616842f485d70d96198a01cc5350dc61ae45018662806b23f42618403026e152406740338062014416582c7003223dc16688b5026e0b0447a8311060e00cc48284c9006a241c30c861f11f60fdc01c8085013a23fc06589010a92023c2c088c50eea03ec03e807f019b02c407340cb8a6a1b8c35c820d0cc502761fb854f0e0a20141e7408585960b1c47e88fb11ee0b0447a83070e22181c30286b911f20cdc2d38d650652))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13646f4436787ba0f446e280e306ce0cfa046c70d0119123632988d685df0bbc499447d8b0a163445d446f9836307421f8c1688bf14fc30186a88893161c2ca84ae888f16bc4f4442186ba0cea20dc88f0436053c6f844178d8a168450184078bba078c0c6440587a23852201c51308be0f5445944018b5a38a21fdc21705290256080809487f3114c15343f78b76086c0a781f887e7010c4f6804487b317ac1a98c4b07150f5e32686e90d150f3e04580f7124603ca1e5c3090622084415143c1882610f21b1c5671c450d862d0838a86bf168c21943438a1626ca18bc50112410c3e042838a860b0fa41eb4303843e28b217fc21f13490bf63b1877885ef254c0d742f18436373a16bc21b14590b5610f8a8a85a71b340b642bf8f82221c51985f6857336940ab42b78ab6145a156c2e105d603b2155c91f05de03b2148c1011b210a36113823284e705ec07c8991037605b2138c179048e05b2137c5e30b6a22e41d681a512ea0f9c260861084d708cc4c88265830a055a105c25d060e08ba0e9c2431b6d07462ca8dbc839f194c25080a481d30afc0748542838f0aec47541c58aba102415341c389ba1af20c0c3690b5a128432983531bd20f6421b41758d8a19244ec853b0d09053e170815b02b209dc497413b89b229aa09cc1e90f6a24aa09bc30706260702098c653086a10cc2788493054d046e22d8d710b4a168c1c6811b0679047628583a7073a0e8c22d844d054e047408fc5670ad6272208ec0f501de0afc4b0411b866610d421885a51279043e32785b70d12099c04c81f9050e02cc01640ff940a22e42ae83ad1bf216cc517889109ae377c15340fb83ae063418481c081f3091c129899081cf0e944c040e386760cf42048dc480470d5401140df83020262067c0ef1c4603ca066c62f00aa18aa065c313063208b204ec5a30a16027421b40c980da010a060c4f5107102f605e8c610946347a05ec4a1094a314a058c45d112d02be087809681470adc04b409d8b4616842858a990869023e26a8096810b040456f40838bd602061c686530e9a1a5203fcdfb0262354203dc72f0bd218b2033c419005201e2031c0b90f91017e0048e2e80ab0bc435c404988a6012419f40518c1a273c308404988a600e62d18434806b0b844974033858208ca018c64d08ba10ca00ec3751b71006e001899480330b2c16382cd06220aac45a813700320fcc2ca801b11fa14a400e80311106106c20c840f082a240c47b88fb11f21d1c194803500fa01fc06f80e30066005c38d868706c500d616582c7003200c4441801b11fa106c481874705560b3445a801d0a520fcc09b8dc705960b1c00c80311106103c47d841911ee0b3445a801b11fa14a42c3831105560c1c2aa854f0a92241c47f89010dc619e445f86b9120a23cc3478269010628a2018c30705560c4416682c705960b0447a8019003600c401a857707e622d409b803911f615542a78549120e23fc48086e30cf222fc48288f304d20b4402489030c4223b40e280f88093074c6b940398812103447c8903061e0ae201ac8b5003a23f429483f3006a240c3a38776806b017c45a88fd0a520fcc20b841311ee23e402483290eee0ce44e6403180be0aac18888b5003a23f4294859507e604dc03e807f01be00c44818417081a104c47b833911f623e4024832900662734067403180fe0c442ca807d01c6005c15580308067153c2ab88ff01622312018c1d311fa14a41f9806701021da200ec8fd0a52130c47b8419082e220c18b8902803700642ca82cd05960b1c45a8137058223d418882ab0062240c20b841b082623dc44188f9003615fc26484bd0996241447f889b0cea38dc35185d1103a23cc46f807d05a2073c132885480370b3416582c7116a00640188903082623e4296840d11f6106c441841711ee161c1f981370556006c03e82b90f1e1dd42be801d0b0225dc2aa854911fe241c48086e30c32280200ec2cb058e006401889030836220c20b88f707e61d14181890500ce174400e88de80370b3416582c7116a00640188903082623e4296841b1106103447d841711ee16541f9858f06220aac00d80c1100600cc3fd832706be0a341a1890111fe10ac417403385560b1c16582cd116a00641f980311206104c47c852d0b2a105c47b80c1081a23ec2c781370de211bc33a89050e8a16044bb854911fe10ac4804031803216541f982cd05960b1c45a8137058223d41888747006224042928033082a1044204888311ee23ec2a4803511fe25dc25e83430eea1c2c07d875900fa0d8400dc0170036038c44d403585960b1c0188901003200cc20488fb0a92104447b841511060b3445a85250e8e0fcc09b8035120a1324415883f080d00d616582c1058e23d416688b50062240401a80fb00fa0064019840911f6152420a88830a4a1d1c2ca83f30b1e04dc18882ab060e19d471b867908e21a3c34d8907094a0b5c6d887d51bfa032444d403585960b1c0188901003200cc20488fb0a92104447b82cd116a14943a3859507e604dc16088f506220c1c3c48d751b761c2426489051c6e19e43478a17120d00ce16582c7059a22d401889010a4a006415580330a9223ec207803880670b2c16388f9059a22d401889010a4a0aac01a8905006600e618b888280670c4416382cb058223d416688b50032) (ReplayFast.packedGroup 6 0x18ca14dc4110d321ae4248829a8963168c2ee449187be17ac1c58533000e004c0668327001a181428286030f0a0f1c1a984130c5e18ac07d869f12910a6e35c869907be17ac1c585330722001c0088013082203341938387001a015431a84130c8a0f1c14d83530ab60d5c25884d509a612440e68309031a2f842ee85ab0a3a065c65b429b87be17ac1c58411064e1a64299805508260f1c31a80cd001a2f8435c839106aa0db414d82cf032e319a35cc411001a03342f586990b5e169c35c88530b7e2f9235cc3df0bd60e2c29980cd064e181428286030f0a0f1c1a9841313e118161ef85eb071614cc0098387001a0d5c28a83530abe18cc31586450b9e217c359460387be17ac28282cf0f0a180a28ec51d0f9622244ff429b85360cb228ec32719ce217444441b5836a319c61d832d0fca1eb40038c7318fe2af40b8823902c501561c383df0bd618bc31586df00a9124635c81c10c650ea627e8604873f0ea41cf82a688231044066c3df0bd60e2c1ef80cd06a6360427e8784819b0e1c1ef85eb0942126c2488d810a3a104c06644118daa00345e0438787be361c28185eb07160e1c23c8708870f0f7c2f5838b1b0e13dc281801108ea1044153890d001a0e1c3558b82870f0e1c1ef85eb08ea004435587050e1626ac61d470b8e0a0f7c00885eb00261aac38588e10b7e2c22385c011186d1c161c383df08ea17ac38289ab0b7e214a382c38707be361c23a84e50d56001c00986d518da321411f8429101628cc4fb8ab8870f1c141c347098f0a0d4a1c3c387001a1b545a4470587be361c28184750bd60e2c1c884e5070e1aac3c2835308f220945fe870917fd17ee260862e8823165420984111af212c41a9438787be17ac1c585fb07be1aac1c38011001a361c272801308ea0e9c1c887048e1310fc3c188bc8e0b2ddc374821f0de32df44b68b808dd32df45b98b7500ca2d622fdc3df070e001c00886e50d5617ec6c384f7015d1b9613f8a4e8dc7099411946e182e205221c3c3df070e0c442fd8099149a00440038d8a8bf70f7c45585eb0bf50e1e1ef85eb070e22ac2fdc4751c2617ec412846c870f0f7c35585eb0132026c526886f022627742a083868d330f7c2d487af1216190436f869900aa15646ce469987be242c36f85a90bd636041c588d70f0a1a6450946df87be157c6c046d586d216b419e85eb07be384a0bbc17702f208ca368c17702f216e453284c7845208ca201c3a5098e274c19f8ddf080611c2365cc59087e3152360c21f1acd1aee19e8dc106751a962f580fc8d2f1a5c351c5c114d11a5e59185bd16311a5626c891a8d2708dc698448b891616a40068af48d2310fc541448b8916002c2d48af48d17024c4af448b8e8616a424546898b423782279c6590bd21be214ac4f3058e0a52087c21f021d115610b89ea83df355c70f82d901e607bc22a4687813a37da168c20314b509a6334824185a209a412046858b4219fe220885a87d7243c005800d0fba17041f5467d890e0c8226ac4d50a3900ce171803281c309f448f403d807a0382268c27704fa34c20b2c27702c905fe2d285a1001e05fc36486b10aa2177426884ae8cef05fc2d086c90bb21694138887f125119d62f185a90da119c61d689808cc7168c13c827f03f119862dc8e2681cb017400487f901ca010a31fc5a30b42211a30ac615071a0ea4153463b87ca0a9a31bc3a7130118a61f182a68c4f1d94495462584021ecc333461789ca26ca303c5bb13be38ac1108d8d0679028e051809a8c0b13c41534603892e0d4a300c6450bb117de26b8d5e8697158c1a5416583ae05940c645c9851e1bfc0fb45c783f6053c6b145c58b5e00d610d82f11336358c01a815a8b87116c6dc42ab86160aaa2c8c5a11bc5160623187d88aff16ac4f345238cbe148a1ecc3df07b115f632986b0841709d4105457b8bc61a5a255c4430955043e235810e8af3140c48945778532352223ec47d0389046e285811a82eb16ac0ba45738b5a38722b8c5b31c0915b62d589d8806b09dc01a41c58a6607122b2c4d7189515662f58a808aaf0dac2e245558d8a19242d58683058e27620b3c16702d9154635885650d5d153e26b865309420dac4c78d5f086d06b60d681db107915361198991030a363a224c44914e5152e2de8ccc8a93000450f403b80760f1a2a2cae7032e2bd22a1c5630aca18ca088c3130221023e267808e8a5b158c2b2862a881b10343194529892e0a9a291c46f0886111467b43018a920c0212dc52319fa096c65245278e1a1a12292c3e70d55122e2e08b3886030c04290875e8907120c2458cd9090a33aa245c4870916334a291c5230402080c61545239276300a28fc2e300411476299855b054d145e250835283ef07dc0f544ef88b6196c3a844ed8f3a350a275c501054d02461bc86f716a2062c048803689d3196c35a44e38e5e370a270c4f508ae10c2081c103052603b2266c253048e08ca051c0a30865086610982190465132628688970f0e0a7c2f4867e898f0e942d98de51bf113162d983a51166144c19f833b08163712255c4ab1c1d130e10486f706f2368c5a8818b007a12fe01b84b984fe3572256ca23004e25d20c1c2331322060c0a944a3876e0a9c3fb84d90039097612e823303be27f2247c18b06f238421eec10100810f461b485ad0bae)) (q (ReplayFast.packedGroup 6 0x11041fe8666900b05cc3ec80550ff200343c381ff0d9e2b5c6128a6714c61b8422083fc9007003456b47ff8a0e04a407747fd8872239a3fdc00d1a3113b610184ec8ff3003467c47e1837208ca3eec00115ad1f6602a87088fab00040b947d1801a05ca3dac5c118491ece2e08a428f331f141dc87988f3b1704577479b80c22b823ccc3710e9505ce02a81730a42001c553801116ca14bc101882517b5151e2e08bbc8a4317045e543fd87fa1ea225ec5c11a310d8e080850d11020c743bf80bb06c50ff63f58d5306620cbc21284270a8e148425e83fd1b351e5e2e08d04896f12dc07a47118b822eba279c77d012a0ee423244c98bd2194439788730eed0a5628684c90f0e386c14f87ff09e609d411a8711052905ce02a8709176219643c3829f0ebe17a441288690e5e05ca3c8c2010a5d0f5e08c80310b561b0410f83d68aaf155c28b478f860a145a3c6c8251a391e2e26c86ac881b17a4397840d00f51e0e2df8adc8eef1cbc32885e913c214d637985350d7d1dd62df8ae08ea719043a243e180c229f21adc441087e30c20a0c5ad06ea0d6a02ac7530a4a11d41f0805502811d4e2e083e108ea015464443e18b821ddc3c18753113e0e9c35587750f120f840048ca7194a019461e47758eea1dde2e087530a4a1e0c3a9889f074e1ddc3c5810d17791e2e05c810d175e01945b147778f061d4c00180b9113e0e9c1c88011177a00442f68815154a05c45d78bd1087e233a3a9c7830ea618dc2f6859e8ea717043a9878b0bda00341f38a410eed1e2e2e08785821a2de23c1c7850a4a1e0a3c4c50f0d560a7c60c47858b821e0c0068b0e8f0717043c240b98a1e1aac2f680b90f051e160868aee8f07196414f87830ad21bea3c1ce1b053e1f2407a477980222bba3bbc82519191d4e0868c828173143c70d829f017203d2269c5ed00c228ec43384d30af20e341d587528edf16b43b78de88eeb04345c6477396d608345b641118e96044403c476f86ce384a2cfc3a711c20e342d6859f06751da60018ada8e2b000456d4403898a100a160c75510b50ade49f81190d820adc1608972856f24fc08c80310e2a0ada13dc6bd04f60a040fc476380162de23afc6591b511d6e32681ca8eb30ee4448445f841a0484235855508be29123abc00706d209da3a7c203087e35523a6c20103d11d1e3298a0a84a3129412846e78b5636bc22e81190dce2912142cdb91426216423082848e8b26f403483d105091d0e2d988d68e831ebc4b58a108e7f05bc0ca885911ca19d2396c65b14151ca65bc800115751c9e1aa86b7142506d650881b50f5d1c6e2dd8993122e36d2217c5e3085d0c8e11581b308d60c8a38ccdb310111c5e39a8a1085e319541fb82f084ef1924362820d082e36fc13b85908e270c446c8470f8ada0d744d8469186b21a42261c6530b76169c167817b0cee37d44a9886d045d12e65a886f70972062c1048379091e130c1df8699082a00da314c21b029d09461cb891b04a2354451d86288e131c240058b7a8e1b05ec2ec8b9912511c2e6ee851f07891c263848a6d190d1c260068b7a8a5f05c411c852e85b3105c106414f9a62053c16c47058442256a1bbc44f02610dce1bb8372821710ac085423b847608e463046f186220962374ce2501e90c4e185831305451b9615d82a28dbf170467a46d58b8233e20dac569036918a671088b08ae3069433a44918ca61ab42fb8d6e880b0d9434f84048843124413641318ca604c427e843487a7271c136435f87a618a21aec2c114690cde2db8459105a0d7419b433986be116c1ae8338859716cc2f3857113a60b2c308436188a6108422d86d50c0a0fcc20c840f06c20cea36ac44d08a60e5c3a989bf06ba1a7a210c50b013a0e5c21089be8c77102c70543d587aa18ea361c6110c1a0b2e1658a2686bf116c1af833e88e3160c2c284708d7308142e4404989e20122353c5eb07160e341e983a88d3f168419d46998a722322305c39712361404464412f80ba00246a0812e832710540c94605889a0ea2163c60b0d520b1c6da4603985230bc37f8c2a8ba738b4294c2c3035d14766fb8d268863116c21844d59b6a257449844918b4a10d21fcc4cf07f110a60ed879088230d741ad43d9854e16b41ec403988a600e41ec43df876228e21ecc4530f990bf64fb82fd128d0e1e253852886e70dcc153435780321afa190c64d14110b3e3298e28853727dc6ad8816821b0044086423f8e9e31da086c10d05360d5c190805507be17ac16788ab149a07346c0850509ca001c1c5801311c200343c2860306a611e45a48b9d15462f1c11f84291ab627da190c05507be17ac16788ab149a07346c0850507160e442728013001a1e141a98479064229d42208b53168a03f40328b4686af0a6c08683df0bd60e2c6c08603053604341ef85eb059e22ac52681cd0026238402a800d16c20d5c4d58bf686af26ac2df8bf485370f7c2f5810d07160e446c084e5002623843618055083e0e1c006835706a6155c2d38b770de2193c374410d821a003436a8aec836b1a9c4b4409781361b9404b410d80aa17ac009800d15d20434571405587be01546c040cd83fa0aec0fc40558822033419383df0bd6004c008838b072214cc14d88ab08da1a9410685ab11ba01542d3835307b2104c33983550bee174c2828159036a) (ReplayFast.packedGroup 6 0x643bb8b82832306445c0874f8b7a2ed45c1419183222e1414782d11a862dfc3b685e711de1ec20c8cae50bda1d3c0cb819116fe350c477876d0f6302ac5bb474f8f6216f411b84d3170512be2de8be48823003c5b643d38bd61d6a1c0c43f14fd0a1e2d085a51c51007e00f80131719007e009801f175d03660e68d390ef900be2f5859e803f00bc009801f17962bbc0078b790a160f4a017c01310722f541478b4b04022bbc1cd8bcf003e2f2c2d48b4b1072179c50288ef0eb6169c2858bbd17a200bc21682310701007e00280131796004c41c8bd5051e2f342088b4b16f22bbc080800f16c6007c06c8bd3057e1ff413140d9801e036200fc01310722f545e6841116962de457784cf177a0a3c5e8874f14ae007a06cc10114a619245e78a5b03fe02546c88279050e03642a884af0d6110461cd8bcf15de281447784e508222ef21f0c46b04ce1df41f081cc907b193422e80a2857f08f424382bf03d110461008441051e35521e9c101023f03bc08f80ce80730e9c285809d07a600e420889be803f004c41c801f0202003c0fb881594b220160d581990e2507de18c80cb1b21007e1018815100a10fc14782031a8607dc3e386030dfe1d943f58625125a022400f8ad88283133c0a085ad0d7635641b883b71bcd20e641c8013175d20e6009883917951e663e283b90f320dd444881011ad920e60098b8d107217b41018aef08ea2f3441e8bbd107f04ac055483d874e227c5bc483997262f4241ac00f16c520be32688c080ef01ac03b4527844a149a365c1970bfd1a7e3658c4e8a07140c34f42c184021104160814a8aff0ee42bf482d8b7a2cba415c1290a21207615182bb0e252066103892a902f065c3bac7751c1d1c3638685da902b343c52d8d08900b33ec6948c270736348a308c5b513261842154c0f5055203ba2ccc4430b31200e2db87cd148a1554354435186a2372a18bc317054d0f663298751089a1fec6b7850107b220061d88e188ff712741fc86648fb3142c04047d58b1a161428847d18b7a2e5a3c7c50b02021254077811f01761e541e9478d843226923c4c5e714191d5e119839100d6010a1fcc37107f112d622484b50ace03ba262c3dd0096351207fc4c501fd1a7e1ea8d868b9f16dc3268e288aff11ac4484557842e36422a7c5cf03f9133e1d38101010a0acc3a588e108321a7a19bc3a500920cda1ebc65b1b4e11441088098839f09140e743778bd6270c040837707510e261d4845102610cde19b88b2823b142c6ab8397099e114c08e8388856f0f5c15b438b8bce0f541cf838a842709141098d3087130f541c443b7876e26e2250c3b11b89113e0ff857e83af00345eb413b801a04ea0e7c21303f106062a782010aad014602889150c1d04ee086813a82e7075c28d413b830205cc09d8013039e29e20b9c17317ba00443ab43b3844208ca0b9c013131904ee0c0810d171e04ec32d8bbf02e62f7c0098ba114162f642df8bdd0942283c48d80070a62113c553819717b6201c3d487a70fd61cf41d989b5169905ce00981728eeb276c4da443b8d621eb421d413b802600440868ba10b7e04ec5ee475f8b7e0fb23abc01302751c360e185d88d3308046054173974205cc5c743df85c618c2078c1fd126a03c21b2c36507bd17de0f082888b9f07e4066823506120a922abc2051941153e60082031821146e0ac88af02b5145e1108df2889f14c42a7844f0f1d124622e877c86d7067c033413b8ca604ec2d384a1000e283c219853106d62004182861b0d8e175a1b5ca0f0ca61284219851706d617dc24886b50b9e146c42f8630827712840038653141e10cc298855710020c14363813b0d5a0bb430f8b668aaf283c32984a1086614c42ab43b392360ecc22883048767246c1d983528d170a340ad46898b5e1934115822308ba16045f641cf8ca6223425085af0c5204f40e786c706da185634486ac89ab001438643f58b761352180c3f50601126e324849a88df160c237429f864e0a7a15bc5ab056d0a1613382848b8f0b8c15142cb874a0b2a0bfc24702fd164632a85c685570c24155453f8b4a1642201c5b3080514f60098756858f14fc16344ad8bce185201dc5410075042e298810a84a337ec12843d38a160f4a024c3a3009102362f2808c889310ac224434b88160d2a137c4ad04dd137e26f88b68a6f16ac49f44058f1202e2162c39d0809075e162868a81c3075c07045238a6e24e2251c6551ad502f60a280bc893716bc4c4443d8762128a1e0c3690b5a0f0441d4181887a06044368744887b0da42d686430a46126c21e45239ad220ec1f486991bd111be27a8d570a7a033a0ecc58703b10ff62c1810709ea033a1f0c22500590a7e23785230882340a05ec7d902e6015414f8881052a0f8400080b1001a1b5400685c115ae3474101852f01790f8614f805502e61f6414a800107c217041fe8201110202f42978ad71c121dd205ec5bf01790ff66128e0912f10f8636a8e0913310a7e0b98055053e170400685ad07c10a7e0b980550faa0a7c3e8817300aa170400683fb0a5e080c3c643fb8012314a14fc3fd0b821f640b980550ff21e1c14f83fb043e16fc3af800d0eee347a3e8c5c110050ff61fe817300aa17043fd43fd87fa01543e8879687fb17043ea817300aa1b3c402800d15ae30945338a6302e2))) (q (q (ReplayFast.packedGroup 6 0x1fc09d87d1171905f60be801302fd04b60968e1e8393093c5188845071102e603f82b103922e5c5c8813b01710726158807f00322e440e48b8e85ab30fc09d8c3c856301fc00c817d001e2e2c5ad800500262a745c683450fa62e5422082d5168505f603f8b97002602e62de8b8c80ff006405c847b146221141278e1f0afa0a642008019017211ec1278e1f0afa0a642c98a3100fe11bc0e488450cb6127424982a7141605f4119878d0356134425186c905622524291804715e1164e00c80b908f6093c70f812d0afb006423d80b903921c2223dc019017211ec2bd8bdd0b7a12022bdc65b0a1111ee23d80b909c704ec5bc448182762f2a1c4ce1f0cb6138c1c486ae880315f41408578856311bc1cb8d57019e024c158412d853221b412788451462196c3f984010b5a05f411a812d09a21b2430e85d887130a0443684010469090e14082348393093c70f8593108a196c28485f3054a138c0dd86af0b9607220b4c249048605a43008232858310e43a840b981720e245eb40b987120b0424080b9071200642bd8bdd000a2a9c1958345169a0b545ed457b8b7a12061c4801317950e2605c8019090204342f58bcd0af62f9432a824f0b2600140fe80cd17ce2aa45be829901fa282c0be823317c62f842518389169d15ee08685bd1799155e0ff88d0890302e42f58557090216f42bd865f001e00645b68df700e62b8a2bdc00f0ee5120600c85bd0902197c1a2875d000a37dc0398a92890300642de85eb0902093c6b18df703fe0fac0cb88a502960b543aa86ed10c9155e08680b9106a043400c85eb0d4a2f4421f8b79015624943b38aef000a01cc5528df717a619f41c8808510322d2a0d4c5930352101423dc5bd170506a62028784817302e42ab8bbe8173155c5e0855708f600642de8bc70caa093c05c8bc90bd600140668aed0d062ddc3c4817d03522f143468bc303562d2423986ff032e166a2bcc17d0465155e23d83410032155c0bfc655049e16b43f9817f02fa358c0fe80cd123e08cc0e482e71a9e1abc2ea85d11c2e18c22abc47b13ae00642f58e07005e16f457c430d8c9e0c3223dc01308f62ef229dc5ad1bed11ee5e585eb0b3e2bba05ccb7701722efa164c561026506a600c817d14b206ac15e82c303e9007e16481a90622155a00cc019171e007c00c85eb001e00145ad8a9d08f62e2c29d8b910b7a2e5c3ec8b708a7717ac1a28b95041a1f4223dc0190bd6167c573438f8e5e195c29d8434871b17b42bc838d071e0f8c3ca4019800a00620c8c1c30bb505061dc87c50afe04040fb8067008502c61dc81408033007c0588019176217ac0c887d9129906460588bb10bd6007c5508bb308f62eb42de8bb9041a2edc1a2819088f702c45d885eb0b3e2baa166c9951a89095e2d5816a836f06dc0da817c832b19042f186750c1e245c48a82cd0e2504b62668257046502c609681950032007c2a280b117be16f45ee83210b562f640b5839b08ba2d32058c0b1169a080423d4195825a006400f857b032a2a9c5eb8bbf0c7e10e42208b4d104a2f7c2de8bdd15e21df446d81ff14b62f6231fc7d30583003c5b24195832a16f45da8be4832b2e4c31f85bd0d22179c46c868315f222e41d680850cea2d540ca82c08d2317ac2de86830d2208345f58af90736296c5aa841103fe34fc3e94691841a2fca341c20d178d18fe2f585bd1a9517c639086ca8af704b400f857b016e2f7c4eb8e0d0bc62f641cd845f169915ee09685b7003e16f42f58a550b3e2be20b5c6c50c9a1a0c2aa816a8a8b1934284c09d0be509a60f083dc825b09a409680190a12007a29dc6d90a7618fa284cbdb040611ec5ef82d117b216a42de848d17b911ee286898b17b2274414585bd13c22f721ecc5ad07b10e262f8834c86af07ac3d5834c84d3007c00c812d02ba2a9c5ed8bd704d22efc57885bd17ba16b43cc8bd905a201845ef41418af62242096c019003e050409684750a1611ec1018509140a15141ab83888a8b2f241688bc28a13080c5768a9306af0d5c09587ec88f716f45f784218bd61f621c0c5bd16d90d5e1ac850b14fe0cb421c8391084104b60a08019003e11ec0ae812d06ae14245f3828f05a213b45f0838115e5142621f826915620a3c6a1876d15110d5e5e4828f05a213b45e1838115d904b65568be3178a2bdc1ab81ff025a1df421c800f0fa62daa1abcbe306ae04ac2f383ad1172216c04287ca88f7227c1c885ed08f6080c284854515520d6409587ed06591516101883e8a13143c5768545077511ee2878af70b7a15145f74381832a1422134c35904060e0421f83450d221b743f687e908f61db439e8d4304d21f8a2a2c5ed152236ba0a0c019028211d408d803911de04b41ab8af505a22bea1abcbe914b62fc20a0c01f00320d5c477854504061be452d814115e91be60a08afa8a8b2fa45f88a5b025a133c57b43578bda143c44f89d307460e9c2a28777040613b41ab828b0df216f43288af88eef16b44c1874f8b7a2fba306c50516b90e2655582d1156102061c48080803300645ba4509875a19d20c8c00f16bd044608888a10e95006600f870903222df43a78709170200645c282d116fe2b942f388ef075a28145bb80730c8219d430681a7144d00662f686570a1200644c58b7e80332e0410185ef032e274414586f90b7a) (ReplayFast.packedGroup 6 0x24374830901bd044e22d80af022600246c64353803e16b416785c306e2116c6ff82cb062a04ec1e18541013607fc2df85c106ca34cc52d8cfe867300041654315850e116c02480090236000406f811305d30e9c19c88e082270c44057811304fe026a165c01f0596007c09d85cf01ba16b416782e90b822ebc2df8d2f05a234ca17dc5ad09dd037e2e7845b01be22146c542cb8b860dc41da81c908b637fc143813b0c8214b421884bb05950ba609d8364836b04ec00a41378f5e15a450840f5875e0722071c15d002901a66f4846108ce0c146b484a70d360f04034401f803e06d4071401f803e038c20188ee803f007c00680e3075e0ed40e485e30c820fbc315873500a3170453e401f803e038c0ae83af076a07242d985e314161904028846b0afe1bdc07a8569142204dc07d89f50cda272c30740f58c82178c3de87af03aa03ec1cf40518c82282c2f185b30162197438b81371396014200fc5c101c603d4174810f0b66244400f812085d316cc0048911024316fc5e940f5875e0ed40e48585021e0d4a071c0e3028a048407a40e385d2038c2e082fb0b5a038c174815d062a11ac22f8d590d2d0c5618a80e305d2101c2e083870b961784168859a880f16b42e085bf005e0fa2200c6ff0d950ffe6fb8bd287ef37dc56e43e99bee2cf21dfc001179d0ba617480e3062a16fc2e08d1b077e117c68f43bf99f234841688d1c870f2f445d782d117a90ba608782e901c60dd62e08b3485d3038c2e082e900022f2a174c5c10b7e038c18a82e91a36065c56b8d1f1a423474403865509461bfc3d287090e42040422a85770eae1b2a174c0e30a4105060fc8d9303f5038e07185eb0edd038e1b482670022001c006815d05d2038c0a0870881c737a4233836904ce20ec003800d0b5a0efc1e180e3082635a403489bd01f61d14191c6c9134618c2174cde908ce11841b482671076001c00682e906120c641888211094607040d58745082613040e483c307ba0c141528d6903f616942a142e99076001c17484250ae6104c6b48069137a268c07d863085d3001c1b485ad0e8a1af420341b5876a0ebc0e4851306ea06d42568323070d06d624784ad085e0ed42dd821b03c6056c6c881a31326044c14c81f505d206d21d7c3af06e20ffa1bac3e906460dd21f4c5bb0bce0e9420188c71bf10c8e13380a70baa0c8a1bac375095a0e1e21785e31416190438d865d0e6e28440df8af086eb12b42dd821b02b6068c4c9824b03ea0b8c2b38dc3142103d61ba80f50b820bee5e7863716710ac61588a3905f60dc46e2437581ea170468d43658b7e170469640f5821a03d2178c00d15e1078e10d83f681eb00440ae83691bd220ec133846108ce0dd41b4826705e237a4233883b001a12b40f1836507860efc2b984130a2235a403489a30c620c9409b85c701ea324a1b2cde908ce16ec1b288a7070e0fa46b44375875e37141a9c7530c820c1439a80d085e30da4133883b001a16ec178821b06a61d14304815a862b03740908401080626cc4c082b10a0a31a200fc3b50b5a02c4488828506e20de41ba8195003e0a9c0dc83ef0f5d097e00480dc8243148c18a825f0bde048400685c10b96166c2568009000217bc2c985e10012003414786190472372c3e188610c2e252a30cc6371615178600685d18c6e2ca22e5c5c1001a18dc59f459b8c6e2cea2c9c5bb0436364428d83a712c616941fbc3f703f5097e0ae85ef062a16ec2df85c10b26097c4618aee8b270d4c5e9452782b637d428d842901e50c5629384bd0a4e164c2cd85c11796321c67c8c5304722cd400084ad020236440ff82270c0e07a42a681cd0f8e049c21c8d530629166e25685bb0bde0bc410d82df1b22146c08085bf0b82323a2c9c5270b8200245e5457d8b7e222a2b3c21b053213722a9c23906a2252a293c5ef02ba00341a98de908ce118400685bb060a2bc46b48365094e229a291c401073a170406e8637162501fe0ae85bf00fe32c2200c39d07471704654439d801a03721b3c36714720cfc233837286cf0e8c1ce83730aa50d4e0868091024212b42dd8de9107600443a2846708260f0c0f1821b02b600fc6c842f58b823472048c2091b4600f4048412188d6099c05381210456175416385e0858b16fc2e08d3284bf37a423382c506ce1002118c157030a29620f1c4ad0b76001c1b48de910760044133846108ce362c12f865d0e8a1af42d384130bba18741e188a703c60c1430c895506a608cc46e856705ea255c11845178c96149a26ac5af09a90ede2c783b686c30e9c1b040fb803203ea26ec4ad1b5900be31b802e839f19240e7403b882a00ea268c47b193912b60c4851680eb01d400c447b8016006206ec019170e03740868b8e83b3160c0ec43b58b660ed21b5c7c507720404021836b05b911be6f48467107616b41b48061050a1d1432183c2828304040fb8141102910961828401870e35a21dac3b508ce0cfa1f1c7eb1aa60cc4197842507220d5423c808506a50e7e53b89f487130f8c32085a90bd627d442c84dd0e560e7c4f984ac8597157c48542b1873a0e8c0e4cdc5003a0a9a0bfc4e5129505f62f586530b4e05f40988595073a1a9a0bec44d066a1a9a096c641059502e63a3813b00fe353464c407f8b822eea00cc0b9003205f405c801900fe093c09681c880ff)) (q (ReplayFast.packedGroup 6 0x12fa17ac06118650b860308d368463018463041fb9b5e343208ac0490a16149c2e9811507ea03ca090c6ef0c0214a2071c1bf0fc103062f586608133179c1d2896280f7038c03d85af0c5101ee2d7812100f6038c09d81fb000208c404c857d0e12062c1dc80010e0a00ac1fe83c1018214043298643054e124c2444231877201ec07181210002170409d82e116f107ee090800103f62bc2060c5d90bb6070c1bd837d0ca6030418b41fb8242038c0c589530e0a00ac0fd80e30056179c0ca826683f7368c0c581af03be17642ed81c302ff17ac0ca409980060482015c5b90462117411580a70c9a160401580988103270c04041218b8216fc071813b024233fc0ca85eb19f1048609080e30b5e05fc0fd81ed82761234028417f81c6048403d82f500120d7c1dc8689027617046908d1d18a6346c147823903da1c243e183c110c205fa1afc5c106a304ec59a42f58242038c2e085bf027617ac1f389af0c26323a170c50b078108ee2098630824304842e084e301c50656329888c8243038c09d815d032a048400a81231a8a0b9c170813b0b7e17045e98653094a1ad20cac0e302ba0654578423188ba08ac01880b50131065609d850b002a12546c086a706be13842a080bb01dd038e00f81950462038c2df85c1021a08ea071c231032a038c2df85c1021a171469340e38462065408682df0b7e170417a80e305af26044fd89b281c70b5c07142f5827a051442080351a5d0b5e2e085bf05ae101a118c231032a170417a810d19f50bd62e085bf021a01ec0a289431a4e34a452a828f1a4a2f3400481fb1366315469184e50aa508c60ca8231021a17042df807b003e33d40298d0f1a1a16bc52a8d0b166209bc68486ff177a00244d98c4f09ca08e41a886da846306541188007000217045d7800100ca000c1d742318b8216fc0ca807b073e08ac17a810d046233fa17ac065021a01ec0d985c10b7e0bd40d2830518b6101e0048bd285eb01ec11585c10b7e101c00482f518b5101e1188bd2873f17040ca839f021a0fee67e843f07df17ac53d8bae878f0434594439f8b82065400f815d00ca0e7c086869f002a17ac53d439f832a007c03d83870b820024008826f17a22f545e7843f0b9207fc1cf8b78815717ac055438780ca17041c383af001a2c2a1d7c5c1021a2d8a1c3c5c100121de2182c22b09350bd60d980a70456294c182423194a6126a0fdc23114bd06560ca836700f606cc0d2822b09360e1a0c1c2f51a3d02ce10d85a303f207ec170810108aa02540598663030636421cfc77d012a136c23685310a720f040d082dc832b16bc0ca8035070f16fc02882f5801a2f720cac1950b82075c68c4195875e0fbc1b38387032a2f6c00682f4832b267c0ff81a500f610fc1cf85c1032a33e21cfc3b9051e0f1c6aa43878b820e1c2e0839f19f20fc60068bb0873f0ebc21f83ef06ce0ee403d801f051e1c241e084e51aaa162c0ff86ff02b60e7c5ec43ef80f61704690800d17bd0f1e38483c389ca0f020cacda303290f06080896f0efd0ee61138dd886a706941a9899e875f007c2e08d05001a2efa1cfc77d012a04042568b511322049c6c880d508da14c40774387968234721b3c5c105e22cd21a9c5e30c82245a0cac01103290c1665a89b080f716bc4f4807a857f1ccc06f428d82760fec5e5407b80f60a3415f800d0b5e16fc0308bb8851b01ec2df85c1051a0afe2d7841a851b33fc2d7898319f1099e42c81c313e908ee2e28d0c80f708ec03d85bf026a043469a423b80f6099c0868305000e12b4146813504761c240808d9103fe08ac0f487c707c610fc62f82bf1a6d0a3600f828c860b0434178428d8b5e01840e84267802201ea132c99102ad07462df810d1a29037e29a86fa80f7209425685af003e17a406f828d00f626041f389b30b4e13dc37585590c66191432181bf078e08cc4c887d680f7170406f828d00f629f2070c00115b901ee25685af04ce038403d86450bea1c2206fc5bf01be17042d7898317a5037e25685af003e057406f835304ca1ef40e880610609037e2e081e701be29f2182c6bd13ea284c0c5840b06fd09962d7899304ca070206fc5e9095a16bc397826701be038403d840d0c6619141f885f50ac6365c51d428d895a16bc18287331326055c0ad818505190d4e32085e9142204dc3d7873307e21024308430584622842133c72f0ca217a443484c902b5038625685af05c61374070851f02ad08c625685af037e06e44c9868a824312b42d789910461007e00f8121017a03742d6800d00c201fa090c12106ce007c133830506a617b43b74305895a37a423080070022362c41d87450826371423382e912aa1afc2a685e9060a1cc46b4863311ba0b8c37a43538242007c133846e82430d9c00f85c1070e0ac42c1835302410e1e02883679afe007a1a9c5850a050ce61d880c8862b066c4c885f502463512133c64b0b7611ac13380a70456224a174c3b90ae10b2e2dd8366850f264c37140df860e089c26e405b839a181c3be401f803e037c02d8287074e16ec167813b00a10a1e00f80df0b760b3c09d86a28227012414382e881bf037c17d801e81bf007c2e783390596116c089800901be0c4406c83150e11044e00f8113027616b4167807e82270ce400f82cb0b8626b41b88353076a0a9c08981290a02) (ReplayFast.packedGroup 6 0x2a9c4fb8b64858b0bc4143c051027219241ba85b90b82061436287370d5e1ab411b825508f2314c14380611a410a1e0528cf91b961f045e58a33000227dc56b4185844616e44c8826502b6061426342098f2604e20fdc205088a0cc44b687ed09ca1d9c3b683ce827304e4086813903f609bc0ae82091bae1a5a104c2c5050e08242e0813903f609bc1c38b36858b170409c81fb04de04b459842878b8204e40fd826f014a2ca2104c13903f60a1c137815d0ca61a5a0fdc5af0272043403d813904120b142e081fb05ea28fc613898302be180c617828f0b1613944d98b4a85eb04e42f58209058a17040fd85bf05ea260c5308d2685eb0bd42f582f7034634945248bd085ef17ac5e78a491a450bd62f58d2914ba26aa0fdc5af027204342e0813900f607ec60f88c3160107ee16285c1041216fc09c82f50bd6230c6848d0b1a0e07ec10284430b92343a17ac13904120b140ae82f513061a5a17ac5c11676170459c82f508862cda17ac2050b82172459f42c5841204e403d82f50b5e04ec1628e03147d0b164a7813b1c0617042df8365058a068c69742f582720bd42d7813b1186380c0c542f5827216bc09d815d053f380c34b42098272082405285bf0b8216bc118807b05ea0a7c08680a50b7e17042d7823107de33ea17ac0a50b8204344618cf4846304ec7018cfe8413029409c85c1078d07be6ac844d007201241d383d5137e181403683f282730d9c03d85bf05ea0bdc29083010412051418081ef00f6001c09d82f9040a00442d7879b046208e409c8bbf148e2f5a180c07b169a01ec09d82f9177e16bc5ef8bdb17ae291c10283530b922f6217cc0a517610bde17a85bf06ce01ec18082f905ee37a441d8dc111562b041f642f78b760ba417b42f98b7610bc17b80a50b7601ec6f4883b00220da42388dc10cca02ec21e82f911560f440c281890c3e186c3f9865d0d661f24154870885ef1704052807b05ee33e2180c5c109010bd61b382f5001a01ec2e080a500a233e468e8c251a0a16bc222820500c216bc68e8d2106a6172468d42f586ce0ba42dd85c106ce029403d87f905ea003417bc5c100a2346c68e8c251a32018410284430b92348217ac13b00a20b861ec8708857f009c02042098b5e0bd20f7c7db05c107b60068b4c8347081422285c8827f194c3f9853f0d6215441fc40a5827e02920c8c5af030a1804322819081b717a415f40a581b60434052418b8b7e170468640a581b6062c05285eb00f6068c1048a3e834717ac46185af1bee16fc2e08a611a19062e09e81a301b601ec2d78b51031607bc2f98df7042a099c0f682f6850f179c38141a38346043406d42098caa22320ebcdd103e9068e2d781d701b608243ce815b03460f9c0f787bd050d08260ad815903b616440ae81af08520c1c18881f51ba200242be41f38676379c19f41d78b5e01ec0eb81f3041e08540ae81ed046608241d7427b8bd626cc4c083e7037e14cc319873b0a29082625b8127024600520f6c645030a06c20ebc5f301b5029606d810d01b616bc05281d18b7e170428e40db827a08240068bdb0412075c0e8800d03da01ec0528473169a16fc006807b06b616bc00381ef17be2f7455380110b2224445b280db042a2f64061868d11c50746052827b0412075c0f6807b08e6308468b8d130886074432a80110b5e001c0f78ddb18a2036c56a8d1101861bfc454868d042a376213dc2f1041301ec3da81d703da0dd403d820906b6029423985c11a3a34845338a6300a216bc2c8835303fe085468d868d0bf21bfc42488110eca1fac0458089125a0cc45e580f709960e44180800115be2612104c1ed0f2d075e05281d7014a12f20f7c5af041e06240ac41ed827a07b4052807b0b760da46f486bb11560f4430d8d650ebd07b61ba80510e1216ec32a85910696083c1be854c8243110c38c8722823b000c078c001041102ee6ef8510814b0fd42bd8407027a04ec05d83f503da01ec0ae80a50d2d02ee32d83f5069607b403d85bb0ea2257c090850b023a0e5c07880ef1c4202ec7114121880e0fdc32d85bb0ea2113409e832304f6053c1fa834b03da01ec4af815d13be04842dd814f041e196c3a8845306960dfa090c5bb029e083c32d875108a60d2c0908d8f030a08cc14c81ef07fa182a191c3f503da0c8a203c65b1bb50dfe1bf860b06e20cec20985df030a08cc6a0824b017d0dfe00485bb029e083c32d8751089a114c1a5842b093e03c4153829906e2101c11941ef827611240f743238b76244432d834b029e083c1cf82330ea2114c09e81850c8a363c3008d611bde182c4b28322869708544f540a58b5e053c10782150cb604ec1cf8233030a19140ab86010bb637bc36380a50cf218c41a5840b00020dfa203c647030a177a1fec64306e2175a1fbc00309710fd60f6813b075f1704587439f8cb60df6126828c84d716bc0a7820f04d50dee085878b08ed01de4c8807704650de63218d6086c308cc4c88d7c83db16bc0a78215041e07b432d875106c204ec2a680510ff6093439b84e883db16bc32d85a70bd607b21afc3ff00020fda146c29903f907b62d789e90b5e053c0ff85c1027a04ec03d81ed1a4234146128d1d1a362f2c14686ff088a00043358ad70c4e212218bc4450cd50bde0c582f71b4508260c58da316a20de410486f7007a)))) (q (q (q (ReplayFast.packedGroup 6 0xd961b2802f15ed0d965e2811517a204ec5f18273174e00445b5814300ca2f6a139ca85022b2f1408a8be30e9e17045d3871d000a2ab400c832b16a612b41e2827315ed046e0dd8ddc822b04542d785bd17de194c2f98bda822b00642c440398a1621b408d89d3007204521afc3b907810d7609d8b9f08fe2e842108b7286b716bc00c434f83a6093c518870b1c3d0c8e191844700310cfe2de8b9e86470a1423a8ba0850b01ec05e80dc80d31d0c034836905090c0667182f98b7a33420bbc5b502ed0bde13f828302b10bd62dc87df0da20992170c1d302f21f7c1388d9502da082c0ac426d8a1609b408f89d5019d015603d805484cf05ec13342db911a194416d417782ee264c3eb42db911a05ec325826793ea25c413342d982f637d46ed8e1113ea25c433781c2806702f401941bd826e06f2162c1e7028509ee03d8ca7017a343a121c5bd198108c6621810d1889084e03085b9071d06b622e85ab0dce05aa039c073173901160d680448413051423d41ed8402080c60585cf19c1058e2a58cc282bb08346854143804604340a181631761050e0b185bf0286008c08681ed0462084c1048bdd021a195450580110caa05c400b80bd00f605745ef8bd916ca065c40387a30f521c2438f87eb04862f6c0e581cf082e0d546c6832f128e10e40e68b4c848710fc3ba83e31699082601181630411084e08685bf17ba04341098bbe8463043453742138caa04ec03d801f06d2381c2d6853d1bd21aec26c84970c290826086813b17ad07b60868af082c700340114143804600ce03d839c8047008c2e080330286058c3d985eb041a0fea0b1c1430b8200cc67d85bf0462027463e41438daa00ce10485c1004600cc0b18142831f2d8c0018aa482c71a940c781ed0b7e02f403d821302c605c420f83270bd607442d3843f00e634bc1f58671130209ec251819707221734646863508aa051c11942138b7e1954651821282c707440b185f283db063c0af81ed042716fc2d285a3124a0f9c1ff41ed82be01ec0e8c5eb0be624941f38072831f16fc1f485ab16760b5c577416380e610fc38a4143806608242e081430045051e1f381b90c5d050e0a181470cbe058c46981d082c7193c1bb82c4828f02f40a38d251a5207442d18945032e1bfc3ba8bcd184e32240008981001207b41c885f10f49051e2df865b042605c416280810486210c42587ad0eaa051c370818f03fe1a4c0b142c58b7e142464742438b7e090c2bd8c8e8487090c3438b790ce2322a121c0bd0d0e324464689b517f5084e394809d06bd050e2df8b3707d2027458740338046082405e85c10486197c3278051109a1b140a1821f0d82160451589b106ba00cc5e5414384263464612844104860144362864f058a346c4fa8a1302de0d540a1832f05b611e43f2818f08750b165e581cf032e000403d815d15ae05c416d835505b1084e121865f109a014405e807b02ba084c4d7848d1a3605ac0cb84391796000456b89ef082d090e02886550486346468e8b35058a282c68d42c58caa10fc05e8d21032e1bfc5e587090eea3094251810108aa15dc119806b00860e441988a4b0d95090e68e824304a2014215bc3bf15b1090e59a865b017a090c69080510946282c68d86ff0e122f2c000810103da028c6c887a7087207fc1ca42438cb602f46908c251416205c68d420980f6008c2e08ca5041232ac12182b70d4a32ba15bc07b04860b5c06e42878bd62922121c07b1951082603d85c1194a32a42bd8c64823f04043c7850b023d07e60808001001220f20f6c10108aa15dc0f682111b3207e20f6cd91046607fc4d3882681d3012c03684eb01dd0336360821f0a6e117408c80e90135029610f8491056d00ce360821f094626c405281b90065029632087af142205d431d8a02804702940118710814b008c2a380a5004617042d685bf07fd0296290802380461b7c2e085d119f1008e01180a503161e5c2e089810722195405e8d0f166219c40008d0915a6065c403813f0f4a342c3908400814b0334011c0230d4618dc02840238a76195405285b703da002400088d7003e01ec0ae85c118a6309456b8d1b02e2030c0cb81470f4609dc38f8022814b0294004800103da007c2e08d1d184a314c56b8d19018605c41a741ed80f60e8a052c0a50f6602940c581ed0cb638020f6c0a500a1059603d807e827f16ac2f940e58946194c285839f08aa04041cb877f124208cc077849300d6015c02c879501c902062f58080814b02940be86df014a05f434385c1190504e66bc864309fd02963cb82e11656029459940cd80f6170465340a58ca601ec00f886d0b5a26b43a88453014a000406682a7093a182c38440cd8b5a190c1b883db06f2175c0b286a10c6102963298d31019a090c09f407b841202942be813900f62e4c1628287064e04e40f6818500f609bc13d42c58272030403d4287814a062c0f688c300f509ee2f583e7130206fc13d8633024e0b9c02e803b01d90826086807a83db01ec08686a3014b01ec09c85b914a901ee03d80a503da029403d87b483071b143248185104a1cdc24d8803132e1abc0ff84391bd902962df8287027216e405283411432060a052c5bf050e0d040c180a502720a1c16283f1000e08240c286490d8a004424d873703fe265c3578479046e07a43e08a33001a) (ReplayFast.packedGroup 6 0x31c67083cd14fe19ac1a38b1b158e1bf437f800119ca1b64272842319ba0d8c38440c799c2302c2228251088a081c3f687e90eaa1cf40a4814b0cd205bc35b89f5032e337a044c44504060d343f687e90ece1db439e892b011207ac0f48669018e0902052c5bd19c616ac0528cbd03fa33743ad848d13ca337c0d681758736302a052c5bd19c62b1c1ac817518160c0c10f80a5188a15b418f8cdc82eb16ac2de8ce3064e09dc66e848d02ea337a0fec10f197a095c60581fd02561bb212bccbd0b7a338c039810f158e0d6458d870904ae10e41604257820219240a285550ada07fc09587ed065a0e4416e804300d628240d5410f99360b3c563810f1816110412b410f958e0bb40878ce085db2c6c51e830505910b3e64d829519c200d41488cdc85831f4c1604295859216e4030403599360a5464d8ce5059200d40ca85e319bd0a562d782ec852333840a78ac7021f0d14135406980d20bec66e4069819a338c17c810f19c216b46f4806900221d1441d8d830872337c62286350722339444a86ff0b3a2032107cce3019b381c2d689e51222083c66f40a5814a033213bc441158e095e3e9826a82eb331409d8cd1083e05d465e85fd07361ea40e187eb0872094653f81e282eb331409d8cd10592065c0a285ef02763344384829500e633940008251158e33841ac81750872095a0bac3cd03fe05d2022c709008a09ae6228219801201ca022c197028a0114039420f841e056e0ad8ce2841f1c2410c820f163508660398709001231140398c9b032e01160008b1b0492334413585ef0d9e326c2d6809f002a0a4467088030d8a09dc0ba82190e0201ac02286008523027c0788cdd0dfe09140a589410f520e446a989bb1bfd09160ff82071ac6302c1228290858f339432a883285830024622420f8b5e09ac2c8820f13221644107865506961b8c135c65506f9056e2de82708167040410d80b302b202540ad828313220a6415681f4818b2c6c3678439087e337409d8cd10b7a338c32988d5086a10cc2ad849300e600043a480c50e0d09461288207193600d62d7803484a303c466286ff0276334418b88490fd60d340f1cac7029f00040394035827633442de8ce3029e302c01a8cbd051e1b3c0788cc503c607fc0ac8b5102de2c6c56383590ec2218c0f6c709069e252a0f1c28f0ca6172421c843509ca0dba0a7c13b19a216f467180f1198a111435c8cbd1636053c10a826b073e1c22078c13b19a20bbc67281ed0cb60b042dd81e3027a053c3a88c0b19c207fc21c86ff0cd616f44248ce30eca094462280f112562b1a160cc9b0b5a17bc17781ed058e338432d8e291816081c16042c7827633442db845902d60b22160c2ef19ca338437f81ed0cb60b0460585ad0ea210e4335839910950b0617d81ed85de339465e82c1193607b452d42c1867e338c3298cbd05de33942dd82cf18160b1c67082c10d710b1e2f782ef067e338c22c8837058e291219fc13b05f10bbe2d6813b19a20bb62de806119c50b262de8ce284e30924668424f8d8a1ac4176899684930034039421d801a3342076c0f3059203b20fec6991979073e5dd8c98839720c467541c38e12337444b8ce48353004c0d481cb151612bc00981a90386072c0028019027a00641b2817b1bea16f45578345178d072e00c81d3043a08540e58249049e064411941cb8032087410a81d3036e00640c88ddd037608ca0e1c1c3036e00620e1c00f00260e040d4c1c317aa06a45e541c3979a072c00c85af0385072e00281cf177a2a940aa8bcf003207fc10e821b06ca291c5a581cb0bf1073e0028aa502aa2f3c00c85bb027a0d9437f81c303fe086c5a584430cd6072e4248765125620d20e1c01902f605620dbc1d3049e19546b1870b03f9055600c817b02a906765e68aa516962ebc5b18bd30186121c1b34155836e00640aa800f0b6a0cfc51181cf0396055c0ce8993099a074c13882a302b20a040e184b715c9070e4ca82ef0d6506de00c85b512a5055619f81cb0bc6006444681b713ea21644b881c313260554119433f839606ec19f41cf839600640bb81bb039e0cfe0b682530e8105de2da8d95132605dc0ab41cf82f600620e5c5e305b60062039cba1039e2e741bc833f1752072c039435582021df404a84db08da160c2c784f90c7a02b406741cf805e2ba20bac649136205d44f587870d51072e0e58b9f06fe2e820e5c37506ba073c193864f03962e842f38371000e2e9409e80dd082e065c1aa836d089e0f321bac35d174610e4220856d043e2d12039c3750bd619541938d65111a01cc574437986f204345cf43879aa61fac21f863886f30de41bfc5bd0b5629545d4437986ba2e8c5cd8365087e0dfc06e837915110dfe1b2835d174610fc5cd837f084e13941c38b45040a1bb43b3876d079e2dca1c3c35d174610fc5cd837f084e13942de8ba90b5e2ba45b9898306bd0dfe1ae8ba3087e16f45d48809102634f43b685af00c22eac14781eb03fe2d4453f8a9e86f3080c095437597520cfe086833e86e31e242d586c1043e25f4387434f89ca0d7a0b4c16906ea0d3c00c416982d20de41ae41698cb600640e9837102f622342d7870d06fe30b45ab821502d10dfe3fa86950d790de609d857c86e30dc41bac2c506b90dc609e801886cb0d945ed4369869e130a1b3c23d0ef5)) (q (ReplayFast.packedGroup 6 0x1df40e6827f016604e4018800b0212002402f86ef02a200b42ee40318efa073413f8101006200640a68991055a02d6155816c806304e4059877d0586073409d8015016a00c406c814b80f6007209cc89701661df416183c109ea14040e6813b02020004001802501ae010c15384bb08260394155810b1a8a0b9c318410b990218c2072c2a301d902ce0f3810b02d602cc28580e51aad02ce08581e702d602cc08085e711720eb4021830f004e0e22081c2c5003902ce08580b302960c1c188821702060a4c43580ad03ad02ce08581e702d6079c0a1810b016601cc08080ef09f210140008009027202546c880eb04f20bfa09ccd45053204040778103042208cc08e882700d611f428f805c81d71df4232809481670404059877d012a136c075835508da012c1d5804281d71b04075815a8167084410b821f0306073405983dd05ba012c1d5846d0b0a136426b8063027208cc52c828d004e12c209cc0b307ba060c0e6821f05ba0eac23684d709b204e2059c183039a087c10b80b30356056c08e81db03be13e42b0816f08d9060e05982170422040405684df02ea06ac0ad830b03b6077c47880ed0002017c2ef4175815a04041ee80c700960a246c5830b0fe105be2b284d90bbd05ae0a1801c82b726cc08580728297042c0598101003e00741d3814a82a70ef408e414b808e04740d5413983c207942ef413382660004383411d8202010c0ee82dc821f04043bf8d450ac214442c685310a66073402180ad004a1c1a085c0b308f5039622881010276142c08f878f072e039425a41098efa073413f81f901b236ac078c2bb098903362d7835e80570a8401540c7804a0f72062c10906220c1c4c88227057e054a05dc101055a096413c8275012902de2dd821b0a3614aa052c13b0e1231bc2de808118f100d600e810d19ae00d4674814f159a0294665835900e600244c089b318920e442728485126d00d601a8c76808b01142d78ca0806b04ec66b801d013a380c01a40a596420114650809f91860072034c2f71b15011600e80450bc617bc0868cd70b7a0fac3208cf314362c841d686c314090116022824919ad011600e8045164218dc0394045828a01a404f8ce918ee08646248045029e2b32022cccb002e01143e9843916421df406c82c3057613141c9409f803a17ac2de8cf30fb231da034c01d0b7a33cc6fb806919d2027463b40698b7a33cc00e86551c02107c2de8cf3003a19546778197028a332c63b80731642260400081d107222b3421c885d06b2155c3be4045883e332c42e87d2806b16f4679402b866e04b200ec02b19ba04ec668801d0ca60b22015c069003b0114670801d193600d465e802b198a20cc50581c319c901a601a8cbd008a33842d280c7188a004466880bb163501160158cc5008a2c6a01ac24919a200ac66285bd041d00ae00e8c9b029e0924052401d963600740158cc4803b09c40228ce105d2337c0788cdd0b5e04744008035095a01a41dc8cbd0a9a02dc21c87cf003a0a9c2de8ce3018a027c09c40c58e72311412a84a90d6a169405d40b785d2337c0788cdd008a338401a80690b5e16f46718cbd00c2339437f828f0b160d3c38440358b7a338c066804505d2337c0788ce119ba302c2218cbd0d72279405d402b806a33840158cdd029e05140878270805716bc09d864d19a200ac6058b1b018a061466280b71b46055c563816f06b216f467187370d8a093c3578479094a08dc17e8c44816f02dc0158b1b018a061418582230276334432685af034a16f43848ce300e61cdc362824f02d6049c357810b055102de09d829519a100d60a280b719ba04ec01a8cd0816f197c124829119a101160a58cdf016e04f464d824919a216f46718045058d02de65e815b018a02dc672814b19be33740c1845f02ea326a0a5c24919a216f446d8ce2818b03c422c875919bd02ee2de8ce3018a326c05d8cc5029e043a05dc5af03ce107c17487f300c2337c0638c45029607fc1028db51bea302c0cd81a10312002438482330782040439b8123017615746f586328297339414786ff03ce17240f584430f86302c43083b90db60f0c63840c58cbe031466287f30ca2052a0e1c2d119bd01a60348cc50cbe031464d82df021d031e039821d03ce031c66280730002043c0fe80c4818f0d040e180c70601070e1a082f919c619243288b1b193633840a5c20319ca02c452d8cde818f0d0406386490ca2339467081e70b46047458d835319be0a3c0a5880d10c207b20a5c09f12f610e409cc05b0e11031e6688485181604e4671823d0f6e031c67041398c9219446708ce5040a1c8c409876d051e07aa063c6490591029666880a5018b09ac0628ce103c633740cb8cdf0b7a1d1c67140c5818a32f409c8755029607fc0e180c71889070e0628ce1197a04e43aa814b013e1c240f181c319b9078e21f87d303c5070e670833f038503166708203018904e64098ce1027231143dc8cdd0e120cfc06281c3829e338c1228b1a827303140ff80c78b7a28b467140c599c2052c3d487a70fd61cf42de8ce3018a16a42468cdd087e15d43938668818b052c2de8ce30f4a1c843d187ef018e338466f8241087210fc66e8653086610d423c849303860ca4062834919ca0f2409c41c38bfe1bfc0e1424199be052c2de8ce30f4e1cf43d48d530fd6) (ReplayFast.packedGroup 6 0x1ffc287801b08f6009c37782c3054e01044148d010502036426b8d84805300040808029006e0282014c129005a009c080803d005204cc153833900da11b402182250812104c01080578bd218ba014c03d0052006c23d80b30002009c37782c30202165402088291a020a0406c84d70142013e30485de8083006c059810100e206641f08152807b04a4016801b0166009c1618101078214440258059008622e41c1819903be051a013c001003602cc080877d012a1dac0138469001236447178319062206ac2d885170546351402b81290715009e0048001003600b4059810100e2069c013803709e5009e3be80b30202010c03680271b8a012c3ff82a31a89009e08080430efa00b43b5846d0a62012c077401b804e006c018c07b00160072013c01b020200c4282802707420322013c03109f2009c15382270ed500c600d80b3020203bc066802980b21aaa013c01b09f20a9c4c0801b0ed6143c016822108fa0e0c013806b009a012c119880f1a89009e0808041003608844c881270556017200dc02d01660404027801b004e010402181a503420f04299803d077a00a428286810f2a03ac06b814d0062073201ec5330b0e0e8428840298202009c02180b3003601040d083c10a66066c0d2804f077a14143ca808f0052035403380951a8a071c05f40298202009c021804f00820694059801b03420f0429983bd005200540728309055a36440a680b48053040401380430166006c02081a1078214143ca802d08fa00444558096804f006c027802d016604040138415007a06cc066853301d6089c0318029000e004402d4063804e006c05980cd0a6600f420a804f005a1f541de8927144607340638a368053009c01e81b3082a006c027802d016604041aa82270052003c002805b81ca0c2c03c4029804e02cc00d803d0366013c0168355044e0f041c1847d0052000c0c985fa8053009c01e8da30029009e00d802d01660b7408e81a10782009c03c858f0b0e270c28840278166006c16e81a10782013c0168101000e000c0028681004a039405d81cd012a018c23684d9089205443ea80270d660b9c16640278cba23a41c285a68037040402d801b0086009c014401b80b6000c080801b0b0614cc067401b80d2066c0d2805b02021a04027802d01d608844c885f505561dfc6a28d3b0a92006c11d83bc805301a402d800302021a04027802d004a00a40e6809500c611b426c81510bb901a602d800302020f7416e805f018e061c013806f039a055c2fa80631a76369202dc04f0202016c034858d0b2a1d2c04880cf0a1e0ef40d28a230bee0f72048c10101220c541ee8d7b051101a602d810100d2024418a82dd00be0a9c29c8533039a05d4077409181a6088404a4069809e00b40808707019e14c4236822b014e02541418d9080b7013c01681010b06161428380ef024a15ac38386ab08da28f40ec404f820216ec1dc804f01220edc02d85850a0e1dfc077829d024a01a404a8221132208cc134826480b704040688dc5054e073406a805a81a30ec40218419147102462dd83b90e0a0d8414e877f09f6141c1b9833d09420cea027c5bb077202cc1e0804f099e1414165404f812201ec027805b001e01ca027c0b30b760ee4016810f05460c2c52c807b08d601cc007804e8143012c02140638b0614c40674057805a1dfc6a28531105500de2c685390e0d00c601e8565006d00b60598101005a11d4285811f0f1e1dfc077800105ca2072016c0b3020200b422b845108ba00c4000800901d2010402180630252028402b877f057a0f04038821312b1015e080802d08ae114401880e90086018c09482a70826028409380570082002c004800108ba1434216842b016602ec08080711322088404a82f71c5e1684484862c80e307dc4024063820200b422b8451006203a40218009000202cc6a2831d01de071402e82e3103900c6016845108ae02cc0808363006204240318043004a01c404a82a7058614041e040638212018c018800306c600b422880d106c602cc0858123857a2852085c1010efe03b42808307061602840d540d188a202cc0808d4501de140405080d08213018c0188003005a11742288457027602cc08083dd018e017c15f8029012a0a9c28089210efe12d415d8437045a168c062c2810bb9018e018802d08ae040403182dd00be0afc15c4063806203140018363005a117422884570166040406680e50a020a9c03880430a92112c20980631a8a0c9408589190129018e17383de806300c4031807b00e5019e056812307660252031c02d08a2115c22d81010062018c0ec82a700be04ec00a836308ba02cc0848095019636ac14086cd1292190c02180670bbd042605980ad1a8a034615e88a30545018e09d801506c6114405981010212069c1e08501085a10ac0508043010a130403181231a8a0b9c0684063833e069c05982a3046635140698063012a0a0448480d082130d8c05982dd14b202841858501024a1ba2018c019000a00c40bb81a506162962018c00f000a00641b1802d08ba114422b845b016604040ec82a70062017e1ee841505b9013e00c80b3020200c60d080e506120ab40dd82d31b2100b63be81cd04fe225c0598101005a0f7416e80c702ea10546a280ef0dca0b9c28084f506160aac1538289110a013c15783bc805b))) (q (q (ReplayFast.packedGroup 6 0xdc0448c010c6e19c41e98c97193e068c01a4089814a028404e804f011218dc04e40898b7a0f4c4d980350a1631b40448bf8814b006c052406d8b5e01b2047c5bb011d028604e804f014216bc2de8e03159d028655f8ab708ea00dc28580a1140a0e6c565404f8276013c04ec01d00c6015409d809d017e1c2400d848100022b5c3c88c24817f04ec03d806319510276031835080ab015404e8063013a002c5b2409d80aa033c0688327019611ec062815516d22b8c5ac809d003602fc0d180c104e5034606880cb819e032c0da40d1819e2d840f3847b019e00e45ac40cf801601542f583e70c26170461a40558276314c02a83d318b103362dc85f280ab04ec02a823100162d8a02ac13b18a6107c03d805505aa31741688b0b16c619c462b40cb819a04ec62980cb013a30e2065c13b019a314c7018c5b0b7e032a066c0cd00f600140a585eb032a29c2066c47b0b8200742f58a710fb230d2065c0050461032600e80c788ea00da062c32316dd02fe2de8e0317ed02ee0a18cb880a3193409d8031017600740a180bf1952314c05e82391a42372c02887bf141206b43d08d1b0bfa309205fc063017711ec018c031029604ec5e58af105ea06ec1e285bd1bba03e45ee40b582760092059c76918b102c609d8169175d02860508a94804f2c5400d8026815b301c00d8b16805b05e401640a798f216f40868c6e8143006c5594097805e2c72042cb1d0036303201bc01d164a00dc0428cec806f31ec2858036810b0214667824919b631ec0398009003600046268c1506562b4204ac391063500e604e803881230c1c06d408f822607ba046c16903510216592807f805e007203cc47b193101c622186b880df00bc591406d8ce2380c678406b995601ec669406988862a32033c319062206bc4ae40638b82007202fc18d01f60c2c0de405d962e26cc272805d199a37dc2d78c970f1233240cb85eb041a00d463680b30fb2301c2558cc680bb16f40868cc280b7002c1ad405986120c640e081bc80af015c07f801c80af21b44c580b0809f31bc1a18b9e806717942d48033009e015c00e8daf0a4a11fa027c04f006702f403d85a90bca00cc6d7807e809f0164027801300390166086804f809e002c0aa405788f6179416d404f803a233458c404d80362c62025c03500870b5c039404189ca00da01ec49b19b100de4d98072805b25c42ec402980162ec2013c47b180900960a18cba803702cc01383dd00be00a4012801b012a01040638d45062601e4016830900b500b600d8027012a031c1ee81010082017c05980291a8a0c4c03c80091039006e0128029004e017c16e83dd0166012c29982a70ac235141e586e50616006c063805b00f1006e0598029004e009416e804b00be14cc15385611a8a006c1e582bb045a0734282846b077a19cc50440258052009c16e801b005a02cc2c685850ed6012c3ea83a7006e00946a28043039a118c065803d1b122962021c0251a8a009c021876a804b00dc01480270ed60f7400d80b307960aec372822d0616118c52c8025039900de3b58037009700a4059877f05760f0201bc76b005a02cc013802905ba0f7423e87d507061314026880f0dc900a600d847b004e017c16e80370a66141c153876b00520004080882712fe143c02583bd009e159426c8d84809f006c059802700be0b7401b85330a0e0a9c287804b077a3404014876b01e20362025c029006e141c013805f003602cc0048dc5098a0f8414b80d88053006c23d8028806f040407780410efe0a5c01380370096006c01382dd008202cc2358335066608b413e80c48083009c02f82dd07ba1df404a876b0a72031c1538129024a01e418c8d8a806f04040778027006e0104025c1cd008709fc0ba40418efe0a7414b810101de009c02f82dd07ba006c0598539008208cc11681e508c6023415383bd0ad61aaa020c02705ba14e40168319044a296423685851b1100de08080ef004e012c1ee40278166009c18380370efe0a741e040378036009c183830b035601042b0855d0abe351417180370c1218c201bc0270082156c2af85850b0e00dc00d8101055a0c240598043009e015c02c809500b600943a5405b80022a3a02cc47b1b5619ec35980510039015e080805680830404020858d0b1e14c42998057839a010c01281010e0e00243a5404f801a001c3a54041806e006c0138307061606ac020829d0bca351409382f306d600f43258986807b0c24183801b005a02cc11680ea806f006c0138307061606ac18480b3020228141d688b909f214140218085081e009415381cd012a118c6d54027804e006c23d80b3020200f401b80ec807b009c001803d009e0e4c02c404f8006006c013802d08f6040402d86ef00ae0c640698281044a06ac0e6836b083a11b42ca84d7009e1d2a02bc01b08f6016c01e802703aa02cc080822d0466374c08e81df024a1e54001810100ae0a9c20e80ad0399015e2c7840900ae010601680b30081016e01e8059815a0252020c511078100f6013801b08f602cc6a28037857a0a8c014c28500e5009e00480270586000400d80b3020200a46a2881d0ffe00dc19c83e11b8a036201bc101005203bc00080b31a8a207427d802d004e00dc000859500da1c1c021846d08120894010805c806f040401480ef000202cc6a2881d09f6) (ReplayFast.packedGroup 6 0x9a01dc0210b7e17040048c5a805717ac015820d031e0b5c059402b81c22f4a013c0210b7e17040138697041a2cea013c01b1a8e006c64640238042000c2e08b3700363222010c01f00fa0084001807d0046007403985eb004e2e244c083e705ae249401a8439045606cc324809b007e1a5a013c03900fa00ec013802a80770074001807d0046007c01d8b170d2e17ac106804a807700ec2de80390036010c145828f006e31e41c685ed09a61944397820d14361b1c04880df09321bc2021c01b0b7a17ac0218c63032e13b411f404380e619c463a40398206007c01c8043009f062c0b14043858a00e42f580fd006a010c016403b809a31ba01cc2c5003e01f401082c506e200d401c82c5008500e600182c500fa008e0428c72803f008c00f8005029d008e01c847b004605dc1da80f5037604da011c03908f6008c6168227078a37bc6ee817b001e00ec2dd852903be176434e80490fe500ee23d85bb1bea086c0334039803e01cc001804f003e008c01c803b16220ac425685ad080616140048d8b07ca160c2f5860d0e6a02bc319817301c6089c6c8404f8076043401c801f039e00ec00f82b10c1a029a01dc023003e2c6a01cc01f0072008c58d4039821a008c00f85ad0d2e260c22f80371bee00d40968b1505a22c7a011c01f004611ec03f40238006006c2dd83b9095a0ba42a680230b0600e40058c2d02f6004c1e2800f00ea08ac10d87bb0076013c38684b303761cec6ee8d9705d6014428c865d0ade186c3f940518e7636842ae86f4809f094c08d403b9ab2024c1594039803e027a016c0030395008e40081c91b8a1f3200cc47b002b086c616400380321704016801500320a140118003027602c45ea82d107360d945a581ad0af900b600a800302762f3c2e080188047005406e807b0033006400a8072804302b4636401580a2005402a8021003200742bd8b0c8043006458a4015802a0b1401080190039008601080010032000c4d9898107ce270c31b84fd0a160ea4011800908a2005432d83d70146050401d812f037e06e448f89f8802b002400a802102761ecc00c82430169008e01080190012005401180b50286090a011c00908ea0f4c4d9850b09fa0f9c2f580210032196c0118141005a085403b81bf0c6625a44b38e1e805b196c01180190a9e013c13040218032194c01089b3130205f44e1808106ee1394278850b072204c421c837b0e4a00e4028803501920064004802d002a0cc465c405180aa050a01cc653004226cc2788377010205f44e1813106f61c9421c89810722142c27282c5003200d4064802d066231b2016c01900061f9c43086d70dfe31d2010c0090032007400a81428033002c007801500b22dd40058021001e00b402c865300a2006c00c80318b5e05ec446867712a100b6005800f002a016457540218042002c00780150161008602c847b0b5e05ec005802d001e056400a802100362dd2016c059007220b2010c00f004100a64ae822e804300c4005805908f6016c00a805f0b4a37741e281bb004200b431180290c262dd2014c01500b200a202fc47b00b600c42d38ddd078a06ec30e802d004100c602c847b0062003c10540318c9a03340184059801605a2027c3070612092c12680a08057050c635402386120c4415289c080071cb40318023016a0054001801780f60862001c02300c602d400a80090642000c3a3801700c6262c2d4864100b2017c38640038046018c05a801502761d1c00187831589008e0118039004600ac027814b0171013e02a80dd04de013a011c13b0046018c121802b0276008c031809d1929018e047864d0ca6099c23d402b8b82262c0a2847b006e16f4031828f0056178c41780350406350c3e387bf0fd61e842f185a9135e33344db873f0291018e3a38cc08057018c015886d131604ec0968bca8057018c01585c100e5018e03180550b8200ac2d985bd091a3302031c02b00aa02d2015c20900c6262c015847b085e020a031c00f005700ac031801d016a005403d825e814308d40a040558012005201cc00f002b005423d8055007216bc0bd83c5135e19dc07c811b04c901461bb8050807300e42de801508f601541e2800b014216945ee8b830c1a09b2050c0150142002c2f98bdc8143016c00a406780ce363c6fa89530a5237bc1858820813b16d4246408f9bb611ea041c17b06d20f146fa82d9104614a202ac0150072002c5788ae50a1616f40418af88093002c2f58af080730054005813b15de005409d800b0072006c5bc40398092079c02a808f002a0014005803908ea09bc09d8bbd179e2f545a581a30a8a09ca024c13b0ec6005201cc039074e044c0248a390222106420583f3137d023e00a813b0113002c5e5406d8b5e16b4653405588f6005602a809d002a01b4044813b011e2c3c1a18aee811f01ec0f3813b011e142c00d8a0501420f4c12d40a1847204ec297879f032e0ada047c13b0e5214bc10183d31919022603d813b01ba26cc2858c6480db170400ac09d002a01b404485ef0bce04ec24589af0d2d022658880c7163e0e6c1688aff006a04642858b0c80db005404e85eb032a04ec34b404f827616d414f4015829e0274027813b014a022400a808f07a600d4036834318d901b623a80370b7a02840d1806c814305fc609408982760054052809d08ea)) (q (ReplayFast.packedGroup 6 0x360048007000211ec0bd800f03ce008c2d78015064e010a004c0010026000c000847b02f6002c00285af03ce007c00a800f02b207fc0ce4007802600060048011003e001c00a800d017a30bc14780090022079c00f8007002a01ec0068a3f184a17ac106825b1856350c3df87a1029205c455a800116950036015802d0022002405e801f000e003469085eb0cfe09ec0178b3e801b00f400687651aa600ac425803b005a004400f800700120a3c1cd862502e21f742f58981056e19fc1d28032807b00343b28d530056212c01d801f000e00245e585eb06ca08342be402b802200243aa802a801b004400487a90f8e003201dc02d0022080400485bf0886206c2cc808b0cd219ac2738a1d0da621442768d75056900ce00f815d031500b60018007003e2f340018007003e002468c8011017a34a44c0839b166e0eb4691402b8eda003600686668023007c003800900f632a40018007001201ec00f8165002a00440368ca700c232cc60180dd00d6039c52a8cad00e232ba008c003001201ec00f8015000e300c06e806b050e32a2006c1610e99001e0068011001201ec06e801500560804003810d00f603742cb8b64805704345a640098492000c015801f002a30246698cc3088231bc004803319aa00742f6889f10b60e443aa81fb0bfa00d43c08c98801300ec00f8037005a326400a8c0903fe081400480348077000c00f8c6f006e0a3c00a8c0919a600ac661844103ce07ac6aa87c709ca1d943f5808b066203dc1c88b1901e603bc0918046805b000c00f828f002a3024669802b1986110410089b7032e355466a8b1909ca281400e4009803e0054604802b19862c640018037051e334c220899f00e600246218263007900a600185bb01e6041c08281f313aa00a46da402b803e092400e802f1631007e2e0803b003a00ec2e085bd0682005400f8c13005a00ac024804e803f000c2e0803b0bd6083401a803f002a007c2d185ad0b5e16a442e8181008200dc397804505161bcc4f086fd09ca143c4088c72808b000c01d85c1002a16b42d485af007e012c0f589d10eda325c26886851801010601f85c90095007e00185c1007617ac1068035007e007c00a8daf006e0a3c022804b025a01046068cc7040a0d5a020c003007600542e0885d006a00fc02081ff030208144cf8afe80830a3c0208d548097000c01d85c1002a303c673802b199200bc58f40458076170401b8035007e007c00a804500e22bfc0178c07068a08645fa4045800630340d18097198d00fe01f803b0b820114039801d0c6e2c52022c03f008a01262e0803b0b7a01bc00e4045807e16b401d85c11bee007201fc03f0076170410c403f800600ec2e08049007e000c024803b0b8201cc00f8341009600b465f8cc70caa00746fb8b89027e2604022809509a1012e024803b0b8201cc00f832b0176017400e40498006007c01d85c1002a16f46098c0d180e30145fa83450caa00d409f801c807f31040158c468077000c00f801508f600ec0db800f001600fc5d88b4716be2bac5d9802f06562eb201fc003002a007c23d803b036e05ec0078023001605541b285af150e00fc6c78df50062174c2d2859f16ca2f5c0908b4c807f000c00a847b02f616bc00f803b036e003c011800b06ca2a1c01f8bc1169204845b0403f8006007c1ac801508f600ec0db817b0046002c3e5832f0fd21cf43f6876d06ca16bc1a081e90cd208dc35b8ddd007e1762021c95302b200c411781b105c225c413a803f8c421354359403b8076002c2de8af9005e2f7201dc0030b7a002c5f2803f001616f400a803b16a900fe00583ba8077002c00f85bd0656104200cc47b02f616bc0ac895303a607c400c40399b1e37d44618528804711ec0bd800f02ce091c1298c2d045209741e2401f803e17040118a950006007c2e08023002a2acc564802b00fe2b0a015c5c1003a009e14380728047007c2e0814e803f007c010c00b0119007e2de8005003e002c557401f8042007c011800500162ac2011c01508f600142d785bd00162abc23d800b152e2a9c0aa8a9314aa2aac461827303462a8a010c13508f5007e002800b154100560018021004e005401d802308f6007c61684ad03fe089c115800b00562bc400c823703d21f1c0248115070e2bca015c00b15dd009e01d8021003e002c576401988f600ac6ee40158076007c00a8019164d005601d8023002a2ca400cc01900410056010847b002a008401c800b004211ec616822b00762b8c01f8027165900fe0018bb2804f009c1a28aa08077008423d8c2d0456002c007801b004e008c00f803b16f2000c5ac8b7d15360d14139403b80360084005801f16ed00e60078020805706ec2bc4027800a0082011c0130043008c01082f100361c22011c10d0043008401185c100f62c4c03d801b18c9008e01085c1003e008c598801b1905008e01085c10076009c0118197167634ac68e867106c9008e011803900421704012803f05ae00aa01fc203179604ac055403b804e008401185bf0b8200e400f8025007e013c68f8065007615f201fc5c10cbe065c1f58a5511b6346a013c0210b8200e400f80270316341467a80bd0bd60834685820300a626da013c0210b8200e401280210b82009c015c70900362cd2013c0210b82008c03285eb0b7e00ac40387a9070e) (ReplayFast.packedGroup 4 0x8143000a007c0098002800b007c1248003800a001c23d8b19000e001423d801d000600dc002847b000200942028c6e8007001423d80070006330c00e800508f60032001c003000a11ec0038001004a334c03c801d00ae33540cb8c6f003630241868035040e110c37f8a511c1d0016002807b01120072002c001000a002409e800a80130004002813d00490016001800500f6334c000800f19f5001600480050002002e0058bae80130024002c07b000a16bc0108df719b1001634785af000a10e400881d302f6266c0af881f02f616bc04c8d591bea363c0c88528802310e403d8035087e110c6618c090132356405b400580061a3c00a801100f6008401a8037002e310c2418895101620245198771000a0064604400580f60014562829b018624ac11b80a9010e07fc0fa811701ee2c6414580ef04de13940348cd4802f008400b401980f6013200ac07b0ec631ba008c5ed0cb22232007c5af001d002603d8008801f00642f9400d801a0054604400d8006009c6694009800232ea002c0051132001e0a1800180060034000847b0b5e0024030800702f6003c0f380230016007c00a8bbd1b1e37d44a98031045e38b40d8830905c225c412386410c420a8c3fb81af00721acc38489e30051))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31420 : (runProg 6 (evenMask 217) (s31420,get4 s31420 0) p31420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h67 h85 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s31420 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3677,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1315,(R Z6162 u7 7),Z1315,Z1315⟩,⟨(R u48 Z2045 48),Z7202,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2762⟩,⟨⟨Z472,Z4798,Z472,Z472⟩,⟨(R u96 Z1452 96),Z6636,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,(R Z7441 u13 13),Z2202,Z2202⟩,Z2992⟩,⟨⟨Z702,Z5438,Z702,Z702⟩,⟨(R u32 Z1638 32),(R Z6908 u6 6),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2334,(R Z7710 u37 37),Z2334,Z2334⟩,Z3165⟩,⟨⟨(R u116 Z1025 116),Z5815,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,(R (R Z7079 u7 7) u13 13),Z1899,Z1899⟩,(R u48 Z2471 48),Z3434⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3756,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1347,(R Z6298 u13 13),Z1347,Z1347⟩,⟨Z2084,(R Z7249 u37 37),Z2084,Z2084⟩,(R u119 Z2822 119)⟩,⟨⟨Z518,Z4984,Z518,Z518⟩,⟨(R Z1513 u85 85),(R Z6737 u7 7),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2229,Z7498,Z2229,Z2229⟩,Z3032⟩,⟨⟨Z761,Z5503,Z761,Z761⟩,⟨(R u96 Z1656 96),(R Z6968 u6 6),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),(R Z7775 u37 37),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3208⟩,⟨⟨Z1138,Z5862,Z1138,Z1138⟩,⟨Z1954,(R (R Z7099 u7 7) u37 37),Z1954,Z1954⟩,(R u113 Z2507 113),Z3488⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3842,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1385,Z6400,Z1385,Z1385⟩,⟨Z2145,Z7322,Z2145,Z2145⟩,(R u119 (R u116 Z2867 116) 119)⟩,⟨⟨Z565,Z5207,Z565,Z565⟩,⟨(R u96 Z1549 96),Z6797,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2249 48),Z7586,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3077 u52 52)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5613,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,(R Z7037 u7 7),Z1765,Z1765⟩,(R u112 Z2389 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z1195 u85 85),(R (R Z6030 u6 6) u7 7),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1973,(R Z7130 u7 7),Z1973,Z1973⟩,(R u51 (R u49 Z2591 49) 51),Z3555⟩⟩,⟨⟨⟨Z372,Z3869,Z372,Z372⟩,⟨Z1411,Z6562,Z1411,Z1411⟩,⟨Z2177,(R Z7375 u37 37),Z2177,Z2177⟩,Z2958⟩,⟨⟨Z616,Z5339,Z616,Z616⟩,⟨(R u96 Z1599 96),(R Z6861 u37 37),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),(R Z7609 u37 37),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3133⟩,⟨⟨(R u51 Z945 51),Z5697,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1843 u52 52),(R Z7058 u7 7),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u112 Z2431 112),Z3341⟩,⟨⟨(R u96 Z1244 96),(R (R Z6110 u7 7) u13 13),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,(R Z7153 u7 7),Z2016,Z2016⟩,(R u116 Z2680 116),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3697,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1329,Z6184,Z1329,Z1329⟩,⟨(R u112 Z2058 112),Z7218,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2776⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4828,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1463,Z6684,Z1463,Z1463⟩,⟨Z2206,(R Z7454 u13 13),Z2206,Z2206⟩,Z2996⟩,⟨⟨Z714,Z5453,Z714,Z714⟩,⟨(R u96 Z1644 96),(R Z6919 u6 6),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,Z7736,Z2338,Z2338⟩,Z3182⟩,⟨⟨(R u116 Z1030 116),Z5836,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7084 u7 7),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u112 Z2475 112),Z3451⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3761,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1351,(R (R Z6320 u13 13) u37 37),Z1351,Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7260,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u119 Z2833 119)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5040,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1518 u85 85),(R Z6741 u7 7),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2234,(R Z7531 u37 37),Z2234,Z2234⟩,Z3041⟩,⟨⟨Z765,Z5508,Z765,Z765⟩,⟨Z1723,(R Z6983 u6 6),Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z7781,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3234⟩,⟨⟨(R Z1142 u85 85),Z5871,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,(R Z7105 u7 7),Z1958,Z1958⟩,(R u116 (R u113 Z2549 113) 116),Z3495⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3848,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1397,Z6422,Z1397,Z1397⟩,⟨Z2159,Z7329,Z2159,Z2159⟩,(R u113 Z2921 113)⟩,⟨⟨Z581,Z5217,Z581,Z581⟩,⟨(R u96 Z1559 96),Z6811,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),Z7592,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u116 Z3087 116)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5625,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7043 u7 7),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u48 Z2403 48),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u32 Z1212 32),(R (R Z6044 u6 6) u13 13),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,(R Z7136 u7 7),Z1977,Z1977⟩,(R u116 Z2668 116),Z3561⟩⟩,⟨⟨⟨(R Z379 u6 6),Z3875,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1420 32),(R Z6572 u37 37),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2181,(R Z7406 u13 13),Z2181,Z2181⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z654,Z5414,Z654,Z654⟩,⟨(R u96 Z1603 96),(R (R Z6888 u6 6) u7 7),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2307,Z7615,Z2307,Z2307⟩,Z3141⟩,⟨⟨(R u67 Z970 67),Z5724,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u116 Z1847 116),(R Z7063 u7 7),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u112 Z2435 112),Z3393⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6126 u7 7),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),(R Z7164 u7 7),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u119 (R u113 Z2718 113) 119),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3704,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1336,Z6244,Z1336,Z1336⟩,⟨(R u112 Z2067 112),Z7224,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2783⟩,⟨⟨Z501,Z4875,Z501,Z501⟩,⟨(R Z1489 u13 13),Z6712,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2217,(R Z7460 u13 13),Z2217,Z2217⟩,Z3005⟩,⟨⟨Z720,Z5483,Z720,Z720⟩,⟨(R u96 Z1648 96),(R Z6946 u6 6),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2342,(R Z7743 u37 37),Z2342,Z2342⟩,Z3193⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z5845,(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨Z1924,(R Z7088 u7 7),Z1924,Z1924⟩,(R u112 Z2479 112),Z3456⟩⟩,⟨⟨⟨Z185,Z3813,Z185,Z185⟩,⟨Z1357,Z6362,Z1357,Z1357⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7269 u37 37),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z545,Z5055,Z545,Z545⟩,⟨(R u32 Z1523 32),(R Z6747 u7 7),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2238,Z7537,Z2238,Z2238⟩,(R Z3049 u115 115)⟩,⟨⟨Z774,Z5570,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6992 u6 6),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z7795,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u119 Z3251 119)⟩,⟨⟨(R Z1146 u85 85),(R Z5960 u7 7),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1963,(R (R Z7120 u7 7) u37 37),Z1963,Z1963⟩,(R u113 Z2553 113),Z3510⟩⟩,⟨⟨⟨Z334,Z3859,Z334,Z334⟩,⟨Z1402,(R Z6502 u37 37),Z1402,Z1402⟩,⟨Z2166,(R Z7354 u37 37),Z2166,Z2166⟩,(R u113 Z2930 113)⟩,⟨⟨Z593,Z5257,Z593,Z593⟩,⟨(R u32 Z1573 32),Z6817,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),(R Z7597 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3108⟩,⟨⟨Z927,Z5636,Z927,Z927⟩,⟨(R u67 Z1809 67),(R Z7048 u7 7),(R u67 Z1809 67),(R u67 Z1809 67)⟩,(R u48 Z2407 48),Z3318⟩,⟨⟨(R u32 Z1219 32),(R (R Z6072 u6 6) u37 37),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,(R Z7142 u7 7),Z2004,Z2004⟩,(R u116 Z2672 116),Z3589⟩⟩,⟨⟨⟨Z392,Z3880,Z392,Z392⟩,⟨(R u32 Z1431 32),Z6590,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2185,(R (R Z7415 u13 13) u37 37),Z2185,Z2185⟩,Z2978⟩,⟨⟨(R Z668 u69 69),Z5430,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),(R (R (R Z6893 u6 6) u7 7) u37 37),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2326,Z7625,Z2326,Z2326⟩,Z3152⟩,⟨⟨Z992,Z5751,Z992,Z992⟩,⟨(R u116 Z1856 116),(R (R Z7068 u7 7) u13 13),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u48 Z2456 48),Z3412⟩,⟨⟨Z1284,(R (R Z6137 u7 7) u37 37),Z1284,Z1284⟩,⟨Z2025,(R Z7171 u7 7),Z2025,Z2025⟩,Z2748,Z3652⟩⟩⟩,⟨⟨⟨⟨Z158,Z3716,Z158,Z158⟩,⟨Z1340,Z6268,Z1340,Z1340⟩,⟨(R u112 Z2074 112),Z7239,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u119 Z2815 119)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4903,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1504,(R Z6732 u7 7),Z1504,Z1504⟩,⟨Z2225,Z7492,Z2225,Z2225⟩,Z3026⟩,⟨⟨(R (R Z746 u7 7) u13 13),Z5495,(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,⟨(R u96 Z1652 96),(R Z6962 u6 6),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2346,(R Z7769 u37 37),Z2346,Z2346⟩,Z3203⟩,⟨⟨(R Z1121 u6 6),Z5851,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R Z1948 u6 6) u37 37),(R Z7094 u7 7),(R (R Z1948 u6 6) u37 37),(R (R Z1948 u6 6) u37 37)⟩,(R u112 Z2483 112),Z3463⟩⟩,⟨⟨⟨Z287,Z3828,Z287,Z287⟩,⟨Z1374,Z6384,Z1374,Z1374⟩,⟨Z2136,(R Z7298 u13 13),Z2136,Z2136⟩,(R (R Z2862 u52 52) u55 55)⟩,⟨⟨(R u67 Z555 67),Z5164,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1535 32),(R Z6783 u13 13),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,Z7578,Z2242,Z2242⟩,Z3068⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5591,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7004 u6 6),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2385 112),Z7825,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3256⟩,⟨⟨(R u119 Z1184 119),(R Z6000 u37 37),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1969,(R Z7126 u7 7),Z1969,Z1969⟩,(R u113 Z2557 113),Z3528⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3863,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1407,Z6534,Z1407,Z1407⟩,⟨Z2170,Z7367,Z2170,Z2170⟩,(R u113 Z2937 113)⟩,⟨⟨Z607,Z5309,Z607,Z607⟩,⟨(R u32 Z1577 32),Z6851,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),Z7603,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5662,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1822,(R (R Z7053 u7 7) u13 13),Z1822,Z1822⟩,(R u48 Z2411 48),Z3333⟩,⟨⟨(R u96 Z1235 96),(R Z6094 u6 6),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,(R (R Z7147 u7 7) u37 37),Z2010,Z2010⟩,(R u116 (R Z2676 u115 115) 116),Z3616⟩⟩,⟨⟨⟨Z404,Z3884,Z404,Z404⟩,⟨(R u96 Z1445 96),(R Z6604 u37 37),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,(R Z7421 u13 13),Z2189,Z2189⟩,Z2987⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z5434,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R u32 Z1628 32),(R (R Z6899 u6 6) u7 7),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2330,(R Z7697 u37 37),Z2330,Z2330⟩,Z3156⟩,⟨⟨Z1017,Z5800,Z1017,Z1017⟩,⟨(R u116 Z1860 116),(R (R Z7073 u7 7) u13 13),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u48 Z2461 48),Z3422⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6142 u7 7),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),(R Z7189 u13 13),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z2755 u50 50) u53 53),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3679,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1316,(R Z6164 u7 7),Z1316,Z1316⟩,⟨(R u48 Z2047 48),Z7206,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2768⟩,⟨⟨Z475,Z4800,Z475,Z475⟩,⟨(R u96 Z1456 96),Z6644,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R Z7444 u13 13),Z2203,Z2203⟩,Z2993⟩,⟨⟨Z703,Z5439,Z703,Z703⟩,⟨(R u32 Z1640 32),(R (R Z6909 u6 6) u37 37),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2335,Z7715,Z2335,Z2335⟩,Z3177⟩,⟨⟨Z1027,Z5816,Z1027,Z1027⟩,⟨Z1905,(R (R Z7080 u7 7) u13 13),Z1905,Z1905⟩,(R u112 Z2472 112),Z3436⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3758,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1348,(R Z6314 u13 13),Z1348,Z1348⟩,⟨(R (R Z2105 u9 9) u33 33),Z7255,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u119 Z2823 119)⟩,⟨⟨Z519,Z4985,Z519,Z519⟩,⟨(R Z1514 u85 85),(R Z6738 u7 7),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2230,Z7499,Z2230,Z2230⟩,Z3035⟩,⟨⟨Z762,Z5505,Z762,Z762⟩,⟨(R u96 Z1657 96),(R Z6969 u6 6),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z7777,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3210⟩,⟨⟨Z1139,Z5865,Z1139,Z1139⟩,⟨Z1955,(R Z7100 u7 7),Z1955,Z1955⟩,(R u113 Z2508 113),Z3489⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3843,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1388,Z6412,Z1388,Z1388⟩,⟨Z2146,Z7323,Z2146,Z2146⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨Z567,Z5208,Z567,Z567⟩,⟨(R u96 Z1556 96),Z6808,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),Z7588,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3078 u52 52)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5614,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,(R Z7039 u7 7),Z1770,Z1770⟩,(R u112 Z2390 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u32 Z1206 32),(R (R Z6032 u6 6) u7 7),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1974,(R Z7132 u7 7),Z1974,Z1974⟩,(R u116 Z2665 116),Z3557⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u7 7),Z3871,(R (R Z374 u6 6) u7 7),(R (R Z374 u6 6) u7 7)⟩,⟨Z1412,(R Z6569 u37 37),Z1412,Z1412⟩,⟨Z2178,(R Z7398 u13 13),Z2178,Z2178⟩,Z2959⟩,⟨⟨Z617,Z5342,Z617,Z617⟩,⟨(R u96 Z1600 96),(R (R Z6885 u6 6) u7 7),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2292,(R Z7610 u37 37),Z2292,Z2292⟩,Z3134⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5704,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1844 u52 52),(R Z7059 u7 7),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u112 Z2432 112),Z3351⟩,⟨⟨(R u96 Z1245 96),(R (R Z6112 u7 7) u13 13),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2017 119),(R Z7155 u7 7),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u119 (R u113 Z2708 113) 119),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3699,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1330,Z6200,Z1330,Z1330⟩,⟨(R u112 Z2061 112),(R Z7219 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2780⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4831,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z6688,Z1466,Z1466⟩,⟨Z2209,(R Z7456 u13 13),Z2209,Z2209⟩,Z2997⟩,⟨⟨Z715,Z5468,Z715,Z715⟩,⟨(R u96 Z1645 96),(R Z6923 u6 6),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2339,Z7738,Z2339,Z2339⟩,Z3184⟩,⟨⟨(R u116 Z1031 116),Z5837,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7085 u7 7),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u112 Z2476 112),Z3452⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3762,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1353,(R Z6322 u13 13),Z1353,Z1353⟩,⟨Z2110,Z7262,Z2110,Z2110⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5041,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,(R Z6743 u7 7),Z1519,Z1519⟩,⟨Z2235,Z7532,Z2235,Z2235⟩,Z3044⟩,⟨⟨Z771,Z5511,Z771,Z771⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6984 u6 6) u37 37),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z7788,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z1143 u85 85),Z5872,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1959,(R Z7106 u7 7),Z1959,Z1959⟩,(R u116 (R u113 Z2550 113) 116),Z3496⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3849,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1398,Z6432,Z1398,Z1398⟩,⟨Z2162,Z7330,Z2162,Z2162⟩,(R u113 Z2924 113)⟩,⟨⟨Z588,Z5234,Z588,Z588⟩,⟨(R u96 Z1560 96),Z6813,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),Z7594,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u116 Z3092 116)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5632,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1796,(R Z7044 u7 7),Z1796,Z1796⟩,(R u48 Z2404 48),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u32 Z1215 32),(R Z6062 u6 6),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1998 u37 37) u55 55),(R (R Z7137 u7 7) u37 37),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,(R u116 Z2669 116),Z3564⟩⟩,⟨⟨⟨Z382,Z3876,Z382,Z382⟩,⟨(R u32 Z1425 32),Z6574,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2182,(R Z7412 u13 13),Z2182,Z2182⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z660,Z5417,Z660,Z660⟩,⟨(R u96 Z1604 96),(R (R Z6890 u6 6) u7 7),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2317 u13 13) u37 37),Z7616,(R (R Z2317 u13 13) u37 37),(R (R Z2317 u13 13) u37 37)⟩,Z3143⟩,⟨⟨(R u67 Z979 67),Z5736,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u116 Z1850 116),(R Z7065 u7 7),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u112 Z2436 112),Z3394⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6130 u7 7),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2021,(R Z7165 u7 7),Z2021,Z2021⟩,(R u119 (R u113 Z2719 113) 119),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3706,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1337,Z6252,Z1337,Z1337⟩,⟨(R u112 Z2070 112),Z7225,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2784⟩,⟨⟨Z504,Z4888,Z504,Z504⟩,⟨Z1498,(R (R Z6713 u6 6) u7 7),Z1498,Z1498⟩,⟨Z2218,(R (R Z7463 u13 13) u37 37),Z2218,Z2218⟩,Z3006⟩,⟨⟨Z721,Z5488,Z721,Z721⟩,⟨(R u96 Z1649 96),(R Z6950 u6 6),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2343,(R Z7745 u37 37),Z2343,Z2343⟩,Z3194⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5846,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1936,(R Z7090 u7 7),Z1936,Z1936⟩,(R u112 Z2480 112),Z3458⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,⟨Z1358,Z6364,Z1358,Z1358⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7270 u37 37),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨(R u67 Z546 67),Z5056,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1532 32),Z6751,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2239,Z7538,Z2239,Z2239⟩,(R Z3050 u115 115)⟩,⟨⟨Z775,Z5583,Z775,Z775⟩,⟨Z1749,(R (R Z6993 u6 6) u37 37),Z1749,Z1749⟩,⟨(R u112 Z2376 112),Z7796,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u119 Z3252 119)⟩,⟨⟨Z1147,Z5964,Z1147,Z1147⟩,⟨Z1966,(R Z7121 u7 7),Z1966,Z1966⟩,(R u113 Z2554 113),Z3515⟩⟩,⟨⟨⟨Z335,Z3860,Z335,Z335⟩,⟨Z1404,Z6516,Z1404,Z1404⟩,⟨Z2167,(R Z7362 u37 37),Z2167,Z2167⟩,(R u113 Z2933 113)⟩,⟨⟨Z594,Z5284,Z594,Z594⟩,⟨(R u32 Z1574 32),Z6839,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z7598,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3115⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5637,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7050 u7 7),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u48 Z2408 48),Z3326⟩,⟨⟨(R u32 Z1221 32),(R Z6084 u6 6),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2006 119),(R Z7143 u7 7),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u116 Z2673 116),Z3613⟩⟩,⟨⟨⟨Z395,Z3881,Z395,Z395⟩,⟨(R u32 Z1432 32),Z6591,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2186,(R Z7416 u13 13),Z2186,Z2186⟩,Z2982⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5431,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),(R (R Z6894 u6 6) u7 7),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2327,Z7630,Z2327,Z2327⟩,Z3153⟩,⟨⟨(R Z1014 u52 52),Z5760,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1857,(R (R Z7069 u7 7) u13 13),Z1857,Z1857⟩,(R u48 Z2457 48),Z3417⟩,⟨⟨Z1287,(R (R Z6138 u7 7) u37 37),Z1287,Z1287⟩,⟨Z2030,(R Z7172 u7 7),Z2030,Z2030⟩,Z2749,Z3653⟩⟩⟩,⟨⟨⟨⟨Z159,Z3719,Z159,Z159⟩,⟨Z1341,Z6276,Z1341,Z1341⟩,⟨(R u112 Z2076 112),Z7241,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u119 Z2816 119)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4953,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1505,(R (R Z6733 u7 7) u13 13),Z1505,Z1505⟩,⟨Z2226,(R Z7493 u37 37),Z2226,Z2226⟩,Z3028⟩,⟨⟨(R Z747 u13 13),Z5497,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1653 96),(R (R Z6963 u6 6) u37 37),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2347,(R Z7771 u37 37),Z2347,Z2347⟩,Z3205⟩,⟨⟨Z1133,Z5859,Z1133,Z1133⟩,⟨(R Z1950 u6 6),(R Z7096 u7 7),(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R u112 Z2484 112),Z3464⟩⟩,⟨⟨⟨Z288,Z3829,Z288,Z288⟩,⟨Z1375,Z6392,Z1375,Z1375⟩,⟨Z2138,(R Z7300 u13 13),Z2138,Z2138⟩,(R Z2864 u55 55)⟩,⟨⟨(R u67 Z556 67),Z5177,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1546 96),(R Z6784 u13 13),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),Z7579,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3073 u52 52)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5592,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7006 u6 6),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2386 112),(R u119 Z3257 119)⟩,⟨⟨(R u119 Z1192 119),Z6012,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1970,(R Z7127 u7 7),Z1970,Z1970⟩,(R u113 Z2558 113),Z3531⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3864,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1408,Z6536,Z1408,Z1408⟩,⟨Z2171,Z7368,Z2171,Z2171⟩,(R u113 Z2939 113)⟩,⟨⟨Z612,Z5311,Z612,Z612⟩,⟨(R u32 Z1578 32),Z6853,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),Z7604,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5671,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1831,(R Z7054 u7 7),Z1831,Z1831⟩,(R u112 Z2428 112),Z3335⟩,⟨⟨(R u96 Z1238 96),(R Z6102 u7 7),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2013 119),(R (R Z7149 u7 7) u37 37),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u116 (R Z2677 u115 115) 116),Z3617⟩⟩,⟨⟨⟨Z405,Z3885,Z405,Z405⟩,⟨(R u96 Z1446 96),(R Z6612 u37 37),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2191,(R Z7422 u13 13),Z2191,Z2191⟩,Z2988⟩,⟨⟨(R Z694 u13 13),Z5435,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1629 32),(R (R Z6900 u6 6) u7 7),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2331,Z7698,Z2331,Z2331⟩,Z3157⟩,⟨⟨(R u116 Z1019 116),Z5801,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1863 116),(R (R (R Z7074 u7 7) u13 13) u37 37),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u48 Z2462 48),Z3424⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6144 u7 7),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),(R Z7193 u13 13),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z2756 u50 50) u53 53),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3680,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1317,Z6172,Z1317,Z1317⟩,⟨(R u48 Z2048 48),Z7216,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2771⟩,⟨⟨Z478,Z4808,Z478,Z478⟩,⟨(R u96 Z1457 96),Z6648,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,(R Z7446 u13 13),Z2204,Z2204⟩,Z2994⟩,⟨⟨Z705,Z5440,Z705,Z705⟩,⟨(R u32 Z1642 32),(R Z6910 u6 6),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2336,(R Z7733 u37 37),Z2336,Z2336⟩,Z3180⟩,⟨⟨(R u116 Z1028 116),Z5821,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,(R (R Z7081 u7 7) u13 13),Z1911,Z1911⟩,(R u112 Z2473 112),Z3437⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3759,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1349,(R Z6315 u13 13),Z1349,Z1349⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7257 u37 37),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u119 Z2827 119)⟩,⟨⟨Z522,Z5001,Z522,Z522⟩,⟨(R Z1516 u85 85),(R Z6739 u7 7),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2231,Z7513,Z2231,Z2231⟩,Z3037⟩,⟨⟨Z763,Z5506,Z763,Z763⟩,⟨(R u96 Z1658 96),(R Z6970 u6 6),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z7779,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3211⟩,⟨⟨Z1140,Z5867,Z1140,Z1140⟩,⟨Z1956,(R Z7102 u7 7),Z1956,Z1956⟩,(R u113 Z2515 113),Z3491⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3845,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1390,(R Z6418 u37 37),Z1390,Z1390⟩,⟨Z2156,(R Z7324 u37 37),Z2156,Z2156⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨Z568,Z5209,Z568,Z568⟩,⟨(R u96 Z1557 96),Z6809,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),(R Z7589 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u116 Z3080 116)⟩,⟨⟨Z883,Z5618,Z883,Z883⟩,⟨(R u51 Z1771 51),(R Z7040 u7 7),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2401,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u32 Z1209 32),(R Z6035 u6 6),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1975,(R Z7134 u7 7),Z1975,Z1975⟩,(R u116 Z2666 116),Z3559⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z3872,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R u32 Z1418 32),(R Z6570 u37 37),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2179,(R Z7402 u13 13),Z2179,Z2179⟩,Z2965⟩,⟨⟨Z647,Z5362,Z647,Z647⟩,⟨(R u96 Z1601 96),(R (R (R Z6886 u6 6) u7 7) u13 13),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R Z7611 u37 37),Z2295,Z2295⟩,Z3137⟩,⟨⟨Z967,Z5706,Z967,Z967⟩,⟨Z1845,(R (R Z7060 u7 7) u37 37),Z1845,Z1845⟩,(R u112 Z2433 112),Z3352⟩,⟨⟨(R u96 Z1247 96),(R Z6114 u7 7),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,(R Z7156 u7 7),Z2018,Z2018⟩,(R u113 Z2712 113),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3701,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1333,Z6216,Z1333,Z1333⟩,⟨(R u112 Z2064 112),Z7220,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2781⟩,⟨⟨Z497,Z4837,Z497,Z497⟩,⟨Z1479,Z6704,Z1479,Z1479⟩,⟨Z2210,(R Z7458 u13 13),Z2210,Z2210⟩,Z2998⟩,⟨⟨Z717,Z5475,Z717,Z717⟩,⟨(R u96 Z1646 96),(R (R Z6933 u6 6) u13 13),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,Z7739,Z2340,Z2340⟩,Z3189⟩,⟨⟨Z1036,Z5841,Z1036,Z1036⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7086 u7 7),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u112 Z2477 112),Z3454⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3763,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1355,(R Z6340 u13 13),Z1355,Z1355⟩,⟨Z2115,Z7263,Z2115,Z2115⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨(R u67 Z543 67),Z5046,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1520 32),(R Z6745 u7 7),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,Z7534,Z2236,Z2236⟩,(R Z3046 u115 115)⟩,⟨⟨Z772,Z5520,Z772,Z772⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6989 u6 6),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z7789,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z1144 u85 85),Z5934,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,(R Z7118 u7 7),Z1960,Z1960⟩,(R u116 (R u113 Z2551 113) 116),Z3500⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3854,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1399,Z6438,Z1399,Z1399⟩,⟨Z2164,Z7331,Z2164,Z2164⟩,(R u113 Z2927 113)⟩,⟨⟨Z590,Z5240,Z590,Z590⟩,⟨(R u96 Z1561 96),Z6815,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z7595,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3101⟩,⟨⟨Z920,Z5634,Z920,Z920⟩,⟨(R u67 Z1798 67),(R (R Z7045 u7 7) u37 37),(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R u48 Z2405 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u32 Z1216 32),(R Z6063 u6 6),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2001 u7 7) u37 37) u55 55),(R Z7138 u7 7),(R (R (R Z2001 u7 7) u37 37) u55 55),(R (R (R Z2001 u7 7) u37 37) u55 55)⟩,(R u116 Z2670 116),Z3566⟩⟩,⟨⟨⟨Z383,Z3877,Z383,Z383⟩,⟨(R u32 Z1426 32),Z6576,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R Z7413 u13 13),Z2183,Z2183⟩,Z2973⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5418,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),(R (R Z6891 u6 6) u7 7),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2318 u13 13),Z7617,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3147⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5737,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u116 Z1852 116),(R Z7066 u7 7),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u112 Z2437 112),Z3395⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6132 u7 7),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),(R Z7166 u7 7),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u113 Z2724 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3708,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1338,Z6260,Z1338,Z1338⟩,⟨(R u112 Z2071 112),Z7226,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2785⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4900,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1499,(R Z6718 u6 6),Z1499,Z1499⟩,⟨Z2219,Z7490,Z2219,Z2219⟩,(R u51 Z3008 51)⟩,⟨⟨Z723,Z5492,Z723,Z723⟩,⟨(R u96 Z1650 96),(R Z6960 u6 6),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2344,(R Z7746 u37 37),Z2344,Z2344⟩,Z3201⟩,⟨⟨Z1095,Z5848,Z1095,Z1095⟩,⟨Z1941,(R Z7092 u7 7),Z1941,Z1941⟩,(R u112 Z2481 112),Z3460⟩⟩,⟨⟨⟨Z187,Z3826,Z187,Z187⟩,⟨Z1359,Z6368,Z1359,Z1359⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7294 u13 13),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2840⟩,⟨⟨(R u67 Z547 67),Z5089,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1533 32),Z6755,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2240,(R Z7543 u37 37),Z2240,Z2240⟩,(R Z3051 u115 115)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5585,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,(R (R Z7001 u6 6) u37 37),Z1755,Z1755⟩,⟨(R u112 Z2377 112),(R Z7801 u37 37),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u119 Z3254 119)⟩,⟨⟨Z1148,Z5980,Z1148,Z1148⟩,⟨Z1967,(R Z7123 u7 7),Z1967,Z1967⟩,(R u113 Z2555 113),Z3521⟩⟩,⟨⟨⟨Z336,Z3861,Z336,Z336⟩,⟨Z1405,Z6524,Z1405,Z1405⟩,⟨Z2168,Z7363,Z2168,Z2168⟩,(R u113 Z2934 113)⟩,⟨⟨Z595,Z5297,Z595,Z595⟩,⟨(R u32 Z1575 32),(R Z6840 u37 37),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z7600,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3121⟩,⟨⟨(R Z931 u81 81),Z5649,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1818,(R Z7051 u7 7),Z1818,Z1818⟩,(R u48 Z2409 48),Z3328⟩,⟨⟨(R u96 Z1229 96),(R Z6090 u6 6),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,(R Z7144 u7 7),Z2007,Z2007⟩,(R u116 Z2674 116),Z3614⟩⟩,⟨⟨⟨Z401,Z3882,Z401,Z401⟩,⟨(R u96 Z1440 96),Z6592,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2187,(R Z7418 u13 13),Z2187,Z2187⟩,Z2984⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5432,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1624,(R (R Z6896 u6 6) u7 7),Z1624,Z1624⟩,⟨Z2328,Z7688,Z2328,Z2328⟩,Z3154⟩,⟨⟨(R Z1015 u52 52),Z5785,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1858 116),(R (R Z7071 u7 7) u13 13),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u48 Z2458 48),Z3418⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6139 u7 7) u37 37),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z7175,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2750,Z3654⟩⟩⟩,⟨⟨⟨⟨Z160,Z3733,Z160,Z160⟩,⟨Z1342,Z6284,Z1342,Z1342⟩,⟨Z2079,Z7245,Z2079,Z2079⟩,(R u119 Z2817 119)⟩,⟨⟨(R Z511 u66 66),Z4959,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1508,(R Z6734 u7 7),Z1508,Z1508⟩,⟨Z2227,Z7494,Z2227,Z2227⟩,Z3029⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5498,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1654 96),(R Z6964 u6 6),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2348,(R Z7773 u37 37),Z2348,Z2348⟩,Z3206⟩,⟨⟨Z1134,Z5860,Z1134,Z1134⟩,⟨Z1951,(R Z7097 u7 7),Z1951,Z1951⟩,(R u112 Z2485 112),Z3465⟩⟩,⟨⟨⟨Z289,Z3830,Z289,Z289⟩,⟨Z1376,Z6396,Z1376,Z1376⟩,⟨Z2141,Z7311,Z2141,Z2141⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨Z557,Z5189,Z557,Z557⟩,⟨(R u96 Z1547 96),(R Z6786 u13 13),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),(R Z7580 u37 37),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5597,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7007 u6 6),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2387 112),Z3260⟩,⟨⟨(R u119 Z1193 119),Z6020,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1971,(R Z7128 u7 7),Z1971,Z1971⟩,(R u51 (R u49 Z2589 49) 51),Z3533⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3866,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1409,(R Z6540 u37 37),Z1409,Z1409⟩,⟨Z2172,Z7369,Z2172,Z2172⟩,Z2942⟩,⟨⟨Z613,Z5312,Z613,Z613⟩,⟨(R u32 Z1580 32),Z6854,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),(R Z7605 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z936,Z5679,Z936,Z936⟩,⟨(R Z1839 u52 52),(R Z7055 u7 7),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u112 Z2429 112),Z3337⟩,⟨⟨(R u96 Z1241 96),(R Z6104 u7 7),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,(R (R Z7150 u7 7) u37 37),Z2014,Z2014⟩,(R u116 (R Z2678 u115 115) 116),Z3618⟩⟩,⟨⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R u96 Z1450 96),(R Z6620 u37 37),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2192,(R Z7435 u13 13),Z2192,Z2192⟩,Z2989⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5436,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u32 Z1632 32),(R (R Z6902 u6 6) u13 13),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2332,Z7702,Z2332,Z2332⟩,Z3158⟩,⟨⟨(R u116 Z1022 116),Z5810,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1864 116),(R (R Z7075 u7 7) u13 13),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u48 Z2465 48),Z3430⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6152 u7 7),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2041 48),(R Z7195 u13 13),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z2757 u50 50) u53 53),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3684,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1327,(R Z6175 u13 13),Z1327,Z1327⟩,⟨(R u48 Z2050 48),Z7217,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2774⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4812,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z6680,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R (R Z7453 u13 13) u37 37),Z2205,Z2205⟩,Z2995⟩,⟨⟨Z706,Z5442,Z706,Z706⟩,⟨(R u96 Z1643 96),(R Z6916 u6 6),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2337,Z7734,Z2337,Z2337⟩,Z3181⟩,⟨⟨Z1029,Z5834,Z1029,Z1029⟩,⟨(R Z1918 u97 97),(R Z7082 u7 7),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u112 Z2474 112),Z3439⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3760,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1350,(R (R Z6318 u13 13) u37 37),Z1350,Z1350⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7258,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u119 Z2828 119)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5028,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1517 u85 85),(R (R Z6740 u7 7) u37 37),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2232,Z7522,Z2232,Z2232⟩,Z3038⟩,⟨⟨Z764,Z5507,Z764,Z764⟩,⟨Z1712,(R Z6982 u6 6),Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z7780,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R Z3233 u55 55)⟩,⟨⟨Z1141,Z5870,Z1141,Z1141⟩,⟨Z1957,(R Z7104 u7 7),Z1957,Z1957⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3493⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3847,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1395,(R Z6420 u37 37),Z1395,Z1395⟩,⟨Z2158,Z7325,Z2158,Z2158⟩,(R u116 Z2885 116)⟩,⟨⟨Z580,Z5214,Z580,Z580⟩,⟨(R u96 Z1558 96),(R Z6810 u37 37),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),Z7590,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u116 Z3086 116)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5624,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1773 51),(R Z7042 u7 7),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u48 Z2402 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u32 Z1210 32),(R Z6036 u6 6),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1976,(R Z7135 u7 7),Z1976,Z1976⟩,(R u116 Z2667 116),Z3560⟩⟩,⟨⟨⟨(R Z378 u7 7),Z3874,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u32 Z1419 32),(R Z6571 u37 37),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2180,(R Z7404 u13 13),Z2180,Z2180⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z648,Z5389,Z648,Z648⟩,⟨(R u96 Z1602 96),(R (R Z6887 u6 6) u7 7),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2301,Z7613,Z2301,Z2301⟩,Z3139⟩,⟨⟨(R u67 Z968 67),Z5707,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1846,(R Z7061 u7 7),Z1846,Z1846⟩,(R u112 Z2434 112),Z3357⟩,⟨⟨Z1254,(R Z6118 u7 7),Z1254,Z1254⟩,⟨(R u119 Z2019 119),(R Z7157 u7 7),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u113 Z2713 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3703,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1335,Z6224,Z1335,Z1335⟩,⟨(R u112 Z2065 112),Z7222,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2782⟩,⟨⟨Z498,Z4848,Z498,Z498⟩,⟨(R u21 Z1484 21),Z6708,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2214,(R Z7459 u13 13),Z2214,Z2214⟩,Z2999⟩,⟨⟨Z719,Z5480,Z719,Z719⟩,⟨(R u96 Z1647 96),(R (R Z6937 u6 6) u13 13),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2341,Z7740,Z2341,Z2341⟩,Z3191⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z5842,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7087 u7 7) u37 37),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u112 Z2478 112),Z3455⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3764,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1356,Z6352,Z1356,Z1356⟩,⟨Z2121,Z7264,Z2121,Z2121⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z544,Z5053,Z544,Z544⟩,⟨(R u32 Z1522 32),(R Z6746 u7 7),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,Z7536,Z2237,Z2237⟩,(R Z3047 u115 115)⟩,⟨⟨Z773,Z5558,Z773,Z773⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6990 u6 6),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z7794,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z1145 u85 85),(R Z5956 u6 6),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1962,(R Z7119 u7 7),Z1962,Z1962⟩,(R u116 (R u113 Z2552 113) 116),Z3505⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3858,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1401,Z6444,Z1401,Z1401⟩,⟨Z2165,Z7353,Z2165,Z2165⟩,(R u113 Z2928 113)⟩,⟨⟨Z591,Z5246,Z591,Z591⟩,⟨Z1570,Z6816,Z1570,Z1570⟩,⟨(R u112 Z2269 112),Z7596,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3105⟩,⟨⟨Z922,Z5635,Z922,Z922⟩,⟨(R u67 Z1800 67),(R Z7046 u7 7),(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R u48 Z2406 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u32 Z1218 32),(R Z6066 u6 6),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2002 u7 7) u55 55),(R Z7140 u7 7),(R (R Z2002 u7 7) u55 55),(R (R Z2002 u7 7) u55 55)⟩,(R u116 Z2671 116),Z3579⟩⟩,⟨⟨⟨Z391,Z3878,Z391,Z391⟩,⟨(R u32 Z1430 32),Z6584,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2184,(R Z7414 u13 13),Z2184,Z2184⟩,Z2976⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5423,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),(R (R Z6892 u6 6) u7 7),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2319 u13 13) u37 37),Z7624,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3150⟩,⟨⟨Z989,Z5749,Z989,Z989⟩,⟨(R u116 Z1854 116),(R Z7067 u7 7),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2453,Z3397⟩,⟨⟨Z1281,(R Z6134 u7 7),Z1281,Z1281⟩,⟨(R u119 Z2023 119),(R Z7170 u7 7),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2734,Z3644⟩⟩⟩,⟨⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z1339,(R Z6262 u37 37),Z1339,Z1339⟩,⟨(R u112 Z2073 112),Z7238,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2786⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4902,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1502,(R Z6731 u7 7),Z1502,Z1502⟩,⟨Z2223,Z7491,Z2223,Z2223⟩,Z3009⟩,⟨⟨Z724,Z5494,Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z6961 u6 6),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2345,(R Z7747 u37 37),Z2345,Z2345⟩,Z3202⟩,⟨⟨(R u21 Z1102 21),Z5849,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1946 u6 6) u37 37),(R Z7093 u7 7),(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,(R u112 Z2482 112),Z3462⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3827,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1360,(R Z6372 u37 37),Z1360,Z1360⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7297 u13 13),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R Z2861 u52 52) u55 55)⟩,⟨⟨Z548,Z5137,Z548,Z548⟩,⟨(R u32 Z1534 32),(R Z6780 u13 13),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2241,Z7550,Z2241,Z2241⟩,Z3052⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5586,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),(R Z7002 u6 6),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2378 112),(R Z7815 u37 37),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u119 Z1181 119),Z5996,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1968,(R Z7125 u7 7),Z1968,Z1968⟩,(R u113 Z2556 113),Z3527⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3862,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1406,Z6528,Z1406,Z1406⟩,⟨Z2169,Z7365,Z2169,Z2169⟩,(R u113 Z2936 113)⟩,⟨⟨Z606,Z5302,Z606,Z606⟩,⟨(R u32 Z1576 32),(R Z6848 u37 37),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z7602,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5651,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1819,(R Z7052 u7 7),Z1819,Z1819⟩,(R u48 Z2410 48),Z3331⟩,⟨⟨(R u96 Z1232 96),(R Z6092 u6 6),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2009 119),(R (R Z7145 u7 7) u37 37),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u116 (R Z2675 u115 115) 116),Z3615⟩⟩,⟨⟨⟨Z403,Z3883,Z403,Z403⟩,⟨(R u96 Z1444 96),Z6596,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2188,(R Z7420 u13 13),Z2188,Z2188⟩,Z2985⟩,⟨⟨Z671,Z5433,Z671,Z671⟩,⟨(R u32 Z1627 32),(R (R Z6898 u6 6) u7 7),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2329,Z7690,Z2329,Z2329⟩,Z3155⟩,⟨⟨Z1016,Z5788,Z1016,Z1016⟩,⟨Z1859,(R (R Z7072 u7 7) u13 13),Z1859,Z1859⟩,(R u48 Z2459 48),Z3420⟩,⟨⟨(R Z1302 u81 81),(R (R Z6140 u7 7) u37 37),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2035 48),Z7186,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2754,Z3656⟩⟩⟩,⟨⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨Z1343,Z6288,Z1343,Z1343⟩,⟨Z2083,Z7248,Z2083,Z2083⟩,(R u119 Z2821 119)⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨Z1511,(R Z6735 u7 7),Z1511,Z1511⟩,⟨Z2228,Z7496,Z2228,Z2228⟩,Z3031⟩,⟨⟨(R Z749 u7 7),Z5499,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1655 96),(R Z6966 u6 6),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),(R Z7774 u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3207⟩,⟨⟨Z1137,Z5861,Z1137,Z1137⟩,⟨Z1953,(R Z7098 u7 7),Z1953,Z1953⟩,(R u112 Z2487 112),Z3467⟩⟩,⟨⟨⟨Z293,Z3831,Z293,Z293⟩,⟨Z1380,Z6398,Z1380,Z1380⟩,⟨Z2144,Z7313,Z2144,Z2144⟩,(R Z2866 u52 52)⟩,⟨⟨(R Z561 u73 73),Z5191,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1548 96),Z6793,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),Z7581,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3075⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5601,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7008 u6 6),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u112 Z2388 112),Z3264⟩,⟨⟨(R u119 Z1194 119),Z6024,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1972,(R (R Z7129 u7 7) u37 37),Z1972,Z1972⟩,(R u51 (R u49 Z2590 49) 51),Z3553⟩⟩,⟨⟨⟨Z353,Z3868,Z353,Z353⟩,⟨Z1410,Z6552,Z1410,Z1410⟩,⟨Z2176,(R Z7374 u37 37),Z2176,Z2176⟩,Z2946⟩,⟨⟨Z614,Z5314,Z614,Z614⟩,⟨(R u32 Z1582 32),Z6855,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),(R Z7607 u37 37),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3132⟩,⟨⟨(R u51 Z943 51),Z5692,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1840,(R Z7057 u7 7),Z1840,Z1840⟩,(R u112 Z2430 112),Z3339⟩,⟨⟨(R u96 Z1242 96),(R Z6108 u7 7),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2015 119),(R (R Z7151 u7 7) u37 37),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u116 (R Z2679 u115 115) 116),Z3619⟩⟩,⟨⟨⟨Z471,Z4783,Z471,Z471⟩,⟨(R u96 Z1451 96),(R Z6624 u37 37),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,(R Z7437 u13 13),Z2193,Z2193⟩,Z2991⟩,⟨⟨(R Z697 u6 6),Z5437,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1636 32),(R Z6904 u6 6),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,Z7703,Z2333,Z2333⟩,Z3163⟩,⟨⟨(R u116 Z1024 116),Z5813,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1866,(R (R Z7077 u7 7) u13 13),Z1866,Z1866⟩,(R u48 Z2466 48),Z3433⟩,⟨⟨Z1307,(R Z6158 u7 7),Z1307,Z1307⟩,⟨(R u48 Z2044 48),(R Z7199 u13 13),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z2759 u50 50) u53 53),Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31420 ok31420)
