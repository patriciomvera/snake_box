import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31732 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 11611185293) (lf 7896161328929044070458) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710789) (lf 1157562559026380908) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994217999302828) (lf 7453232285785140805654) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113810124972175) (lf 9371864802941729341456) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593337380) (lf 1157554855733985288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410953392339) (lf 909801898499457032) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822294) (lf 7748380198661611896868) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 963857191877664914) (lf 9297996768450533867548) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 138001394393267) (lf 141303082745876) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384921) (lf 8707745985290935238668) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 9002902911963730853926) (lf 1056893) (lf 1056893))) (node (node (lf 1319071) (lf 9371909846634584522782) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 1157562554194542628) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 891802890870751252) (lf 14966972575) (lf 14966972575)) (node (lf 3506487) (lf 1062964968028962898) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745419407) (lf 8855419052257054507084) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 639585920856735752) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846332147) (lf 1098960780235964438) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 9371765728147973521432) (lf 26939175837705) (lf 26939175837705)) (node (lf 30239992635415) (lf 882794047046451212) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 909804095509004300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 7748515306650433257508) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 1157533965952270358) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 747675606019375118) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375377) (lf 1125991174495862822) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 9298077839840896450600) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 1157562554328760358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 1107976775717404692) (lf 1810641) (lf 1810641)) (lf 3408201))) (node (node (node (lf 1171595) (lf 1080971123556745246) (lf 1171595) (lf 1171595)) (node (lf 11879702697) (lf 9372026971011221946454) (lf 11879702697) (lf 11879702697)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 1675405039931916340) (lf 945847186716147738) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14161436819) (lf 7822131141761518780444) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 1157507577135939598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 6125057699778824273932) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052310303523002) (lf 9076707901557701165092) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 85837127663781805736280076) (lf 6715425577628246376478) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 107762944606234) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 747675610448707598) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 891820485338775620) (lf 3277083) (lf 3277083))) (node (node (lf 92919941079177) (lf 9371783754641110941742) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 1157554859760517188) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 108858631045140) (lf 16443547813) (lf 16443547813)) (lf 3162451))) (node (node (node (lf 112711552966797) (lf 7526983229984559317008) (lf 112711552966797) (lf 112711552966797)) (node (lf 133602945179827) (lf 137449759055994) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965201) (lf 9076536749378697986056) (lf 7583965201) (lf 7583965201)) (node (lf 9150688575524852891828) (lf 1107993268392067098) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47832447049751) (lf 8043564128240474112028) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 141298250317844) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 8707610877302113878028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345000124) (lf 801732000116785190) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664234464075638292494) (lf 7896044219945569435678) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 141304022384666) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 882787994900283412) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 9224480030123436720196) (lf 3391789) (lf 3391789))) (node (node (lf 12483674284) (lf 9297996782744185028662) (lf 12483674284) (lf 12483674284)) (node (lf 7969930299079227113608) (lf 1098989370558283850) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 1126029657402867732) (lf 68727060930637) (lf 68727060930637)) (lf 3473761)))) (node (node (node (node (lf 106505) (lf 3473785) (lf 106505) (lf 106505)) (node (lf 15906218125) (lf 9150566947541339553850) (lf 15906218125) (lf 15906218125)) (node (lf 100344237589254090412032012) (lf 6051162634893771505672) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114734767) (lf 9002758787979561713686) (lf 17114734767) (lf 17114734767))) (node (node (lf 113811198697611) (lf 5829873772398985314328) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702591025331) (lf 1157503178955145228) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929206034056162730178) (lf 1062924286098735112) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144050111280234678) (lf 9076545771971115532324) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1253401) (lf 7600977378459460927516) (lf 1253401) (lf 1253401)) (node (lf 16845889723) (lf 141303753916436) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 9076689873965052117004) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 909818391173873702) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 9371927861033094037534) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 1157533967026012198) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 1062939679260966932) (lf 778321) (lf 778321)) (node (lf 3350935) (lf 9076861049233799479378) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105872015) (lf 9298239989218691383372) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 747672307484491784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 801730896981164058) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 9298077831044803428376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 1157536164304470028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 1098955282677137420) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827243499579) (lf 9224254832549881741348) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1270046982769180699) (lf 9372080982320913285148) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058221) (lf 1062938032812687382) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 1098956382188765198) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490065) (lf 7748515314347014651954) (lf 3490065) (lf 3490065))) (node (node (lf 12215238823) (lf 9372026945722454507560) (lf 12215238823) (lf 12215238823)) (node (lf 954875284611965122) (lf 141299190399026) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105561) (lf 945853783786012692) (lf 2105561) (lf 2105561)) (lf 3539273))) (node (node (node (lf 1946296333) (lf 1144026468625399884) (lf 1946296333) (lf 1946296333)) (node (lf 11879686289) (lf 9298276025712291807322) (lf 11879686289) (lf 11879686289)) (node (lf 13893197967) (lf 9224047651573859532808) (lf 13893197967) (lf 13893197967)) (node (lf 134706483601589) (lf 1107976775717404698) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190542357) (lf 9150296715071022415900) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 882794047180668942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 7453223273088327909388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084797) (lf 9076743930354720194596) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990895282853224588) (lf 8043591150937750011934) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325111) (lf 141300800765978) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 7748515294555805351950) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 9002920942854914785348) (lf 3391773) (lf 3391773))) (node (node (lf 101716168319113) (lf 9371765743541136310324) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 1157560357318737988) (lf 57729259970569) (lf 57729259970569)) (node (lf 860231) (lf 1126008766681628692) (lf 860231) (lf 860231)) (lf 3293523))) (node (node (node (lf 918828892453707914) (lf 9371657637358869921808) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 133602945163411) (lf 141296371138568) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027448465) (lf 7453232278088559411208) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 108858631045146) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047979033116695) (lf 9371756723147742019612) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622837) (lf 141299189956628) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 7231925394598193938444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889002893577470014) (lf 7305793449980110340134) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 105014031999119) (lf 9297996769550045495326) (lf 105014031999119) (lf 105014031999119)) (node (lf 466993) (lf 891802896977936420) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 1107967979624251412) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 945864780378947654) (lf 3359023) (lf 3359023))) (node (node (lf 1417261) (lf 9371873831031705026614) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627659) (lf 141301337882706) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441600868428) (lf 6125057705276382412822) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3178861)))) (node (node (node (node (lf 172045) (lf 3219847) (lf 172045) (lf 172045)) (node (lf 130303739076749) (lf 9372026955618059157562) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 7305541231908302716936) (lf 114912724082829) (lf 114912724082829)) (node (lf 17047617710) (lf 7453367393773962166294) (lf 17047617710) (lf 17047617710))) (node (node (lf 927837190414786698) (lf 7822122132363240767512) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 134702591025317) (lf 88520081489932) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 6051171644292049518604) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950943320) (lf 7453286336677250744356) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107194376) (lf 9371864809538799108124) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 738678859641421846) (lf 4094124077) (lf 4094124077)) (node (lf 51133398212635) (lf 945832894541742092) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 945847188192903206) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 9298275992726942973982) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 1157540564095877158) (lf 1614019) (lf 1614019)) (node (lf 1056849) (lf 801731996492808212) (lf 1056849) (lf 1056849)) (lf 3473729))) (node (node (node (lf 92369178460297) (lf 3506559) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288719377) (lf 9372081008709192351820) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 909801896485748744) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 945846087204503578) (lf 16309182643) (lf 16309182643))) (node (node (lf 97316510998665) (lf 6198817663272125448220) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802102669463) (lf 141296640262156) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098997070630109380) (lf 7231799293808627335180) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067032763) (lf 8707755005684329529380) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1286173) (lf 8043555122140730982430) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 1157560354231730198) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 7305649321597894688782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375385) (lf 9076689894855773044786) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241189) (lf 8043618180232095678508) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 891820489163980868) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 891820483057057812) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260747))) (node (node (node (lf 42334217805837) (lf 5829873768000938803216) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686353) (lf 9372081028500401651824) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 909801896485797896) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 97863514603546) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3557007381) (lf 8043537106642709839900) (lf 3557007381) (lf 3557007381)) (node (lf 8120639543) (lf 1098966829294845966) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 9002749775282748817420) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658288700) (lf 1107975676206317604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915351) (lf 8043600158137004769310) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 17247830042) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 9224254820455253835790) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 9002956971651933814852) (lf 3359007) (lf 3359007))) (node (node (lf 828755251310133384) (lf 9298086853637220974644) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614661) (lf 108862456528966) (lf 114912455614661) (lf 114912455614661)) (node (lf 581671) (lf 115455700910100) (lf 581671) (lf 581671)) (lf 3539285))) (node (node (node (lf 43432789811215) (lf 7527091316375616405520) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376486105234) (lf 738678858701897736) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027399313) (lf 9076545756577952743432) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672243) (lf 115455700910106) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100615985504407) (lf 7379535384781250838556) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 141300532297748) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 801717706465624076) (lf 8120901717) (lf 8120901717)) (node (lf 17114816759) (lf 8707745999584586399782) (lf 17114816759) (lf 17114816759))) (node (node (lf 999903581619609750) (lf 9371864810638310735902) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564861) (lf 141298250874916) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 111055640674324) (lf 14967070935) (lf 14967070935)) (node (lf 3195187) (lf 1107994367903989830) (lf 3195187) (lf 3195187))) (node (node (lf 11068316686594672459788) (lf 9371927874227233570870) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410416455883) (lf 141303619682408) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 7453223278585886048278) (lf 139104396091597) (lf 139104396091597)) (lf 3441009)))) (node (node (node (node (lf 565269) (lf 3342715) (lf 565269) (lf 565269)) (node (lf 11879702695) (lf 9371864833728054919240) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 9224002615577585745928) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161131920359472) (lf 9224254824853300346902) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9346855575561) (lf 8043492068447412797464) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098979476296319140) (lf 747686058225090572) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135158293) (lf 747674506507747340) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955257345633878072) (lf 9002812838871671652388) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972865490711134344) (lf 8043744272225569259548) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 1157522970835828758) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 1125976880844701708) (lf 67626341195803) (lf 67626341195803)) (node (lf 3514795) (lf 9224317884044176670758) (lf 3514795) (lf 3514795))) (node (node (lf 125356406538405) (lf 8043618178033072422952) (lf 125356406538405) (lf 125356406538405)) (node (lf 1613893) (lf 1157559255793827878) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 945847186716147732) (lf 1827025) (lf 1827025)) (lf 3178821))) (node (node (node (lf 900812294652559497) (lf 878304192388087836) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288670225) (lf 9298140914424935563348) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 1098953083653881864) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 801731996492808218) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850312) (lf 6715326497336932417564) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968418967) (lf 1107974028415385612) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587159) (lf 882782497342177292) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144052860663513306) (lf 7748542328248197529636) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 33537051025421) (lf 8043564129339985739806) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 91270269943834) (lf 4228341791) (lf 4228341791)) (node (lf 1126020867820241098) (lf 9076536752677232869390) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490073) (lf 1062947375842918450) (lf 3490073) (lf 3490073))) (node (node (lf 89462576903014139050622984) (lf 9372026947921477763116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 963883583378350274) (lf 1157540566109143108) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16443613413) (lf 1062957271447273492) (lf 16443613413) (lf 16443613413)) (lf 3457357))) (node (node (node (lf 112711552835723) (lf 9371648630159615164432) (lf 112711552835723) (lf 112711552835723)) (node (lf 168229171789875) (lf 10805583892) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 7231862342004387381256) (lf 7583965261) (lf 7583965261)) (node (lf 134705544077493) (lf 891820483057057818) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 8043555121041219354652) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 141297310679060) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 7305658327697637818380) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 7231925408891845099558) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696838159) (lf 7379535385880762466334) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325167) (lf 141303619682330) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 82465117093908) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 1098986069003403332) (lf 3211559) (lf 3211559))) (node (node (lf 11745468555) (lf 9372026952319524274228) (lf 11745468555) (lf 11745468555)) (node (lf 119310502125705) (lf 1126008769299300422) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 134148204068884) (lf 66528037642281) (lf 66528037642281)) (lf 3318163))) (node (node (node (lf 1216014783430770703) (lf 7896125277042280857616) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 29140480991253) (lf 1157533965012746248) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 7453367386077380771848) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775308983) (lf 6567788577942053109796) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171532435) (lf 7896044218846057807900) (lf 118208171532435) (lf 118208171532435)) (node (lf 67623924949019) (lf 141301337702420) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 7305793435686459179020) (lf 8120901657) (lf 8120901657)) (node (lf 17114783935) (lf 7453376409769309945894) (lf 17114783935) (lf 17114783935))) (node (node (lf 270367) (lf 8043735266125826129950) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 1157559255659610148) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 134148203429908) (lf 14967038159) (lf 14967038159)) (node (lf 3326259) (lf 1107996566927245386) (lf 3326259) (lf 3326259))) (node (node (lf 11879686309) (lf 8043681238323460374586) (lf 11879686309) (lf 11879686309)) (node (lf 927853687049044106) (lf 141304022384744) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 139104127590573) (lf 9224110709665224228886) (lf 139104127590573) (lf 139104127590573)) (lf 3539313))))) (node (node (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 15906218149) (lf 8043735281518988918842) (lf 15906218149) (lf 15906218149)) (node (lf 42336231399437) (lf 1108019659557224564) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399170220) (lf 7748380190965030502422) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113811198713999) (lf 8043708236831480463376) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 1098966828892192776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211795902611) (lf 9076707886164538376200) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371822262) (lf 747687705076613156) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 963870386017198226) (lf 9371783744745506291740) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16845873339) (lf 134151224066068) (lf 16845873339) (lf 16845873339)) (node (lf 14564368585) (lf 9076680866765797359628) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 9076689888258703278118) (lf 1056889) (lf 1056889))) (node (node (lf 1319069) (lf 8855419026968287068190) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 801732003941990438) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 909817289648668692) (lf 17114587295) (lf 17114587295)) (node (lf 3522871) (lf 1098993765584797778) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433767) (lf 9150566957436944203852) (lf 1433767) (lf 1433767)) (node (lf 8707854109071898132676) (lf 9076437670186895654920) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 1107967979624923158) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 7527109335172172431384) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 1157532865769537548) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 945832893064839180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979483) (lf 882795693897973796) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50029859676187) (lf 9372026939125384740892) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 1157536164975558678) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 891790796242714638) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408145) (lf 9224480013630762303526) (lf 3408145) (lf 3408145))) (node (node (lf 100067236446375) (lf 9371864816135868874792) (lf 100067236446375) (lf 100067236446375)) (node (lf 125908377215173) (lf 891810593559330866) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 1125991174495322132) (lf 2105565) (lf 2105565)) (lf 3424585))) (node (node (node (lf 13624270987) (lf 1144021519950659638) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 9372081014206750490710) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 7748308125674411048968) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955171892) (lf 91266444738586) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 115460667523219) (lf 7895918118056491204636) (lf 115460667523219) (lf 115460667523219)) (node (lf 9076653869361651925158) (lf 88520215707662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 6567779557548658819084) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 9224281854147646013476) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 6862999530218191224862) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 108862456250394) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 9076545759876487626766) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 7748542345840383574084) (lf 3293467) (lf 3293467))) (node (node (lf 97318121824393) (lf 8043708253324154880046) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 1098986072023400516) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1062958370958917652) (lf 15369543845) (lf 15369543845)) (lf 3195219))) (node (node (node (lf 774704907479523466) (lf 8043492064049366286352) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816485367955) (lf 725156514947497992) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027448525) (lf 9224110701968642834440) (lf 14027448525) (lf 14027448525)) (node (lf 9298262528114529304756) (lf 1126007667169984538) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1252030385236410391) (lf 6862999529118679597084) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622839) (lf 91270269943828) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 9002758782482003574796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513899808129212) (lf 8707664934791293583398) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550798358) (lf 8043618172535514284062) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056831) (lf 1157516374705487908) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 945838390622994452) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 7748542346939895201862) (lf 3457325) (lf 3457325))) (node (node (lf 11678351498) (lf 9371783759039157452854) (lf 11678351498) (lf 11678351498)) (node (lf 972891882211819656) (lf 1157560357721391178) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68727060930605) (lf 738672804676976662) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)))) (node (node (node (node (lf 172041) (lf 3506553) (lf 172041) (lf 172041)) (node (lf 97318390243469) (lf 9298140900131284402234) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 6124949611188743929864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16174932143) (lf 9076545764274534137878) (lf 16174932143) (lf 16174932143))) (node (node (lf 113811198828687) (lf 6862891440528599253016) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995749) (lf 88520081440780) (lf 103915996995749) (lf 103915996995749)) (node (lf 8929188018558074372242) (lf 1098953083654569992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 9224119724561060380708) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 8043699236229295472668) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845856947) (lf 137449758998548) (lf 16845856947) (lf 16845856947)) (node (lf 14564270233) (lf 9224263826554996965388) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 8707773021182350671910) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 9150666011339979096094) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 909818394999078950) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 1098968476816801812) (lf 761945) (lf 761945)) (node (lf 3375425) (lf 1108015258624950376) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226791) (lf 9372026965513663807564) (lf 12819226791) (lf 12819226791)) (node (lf 8707854107422429315212) (lf 801715503818244104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 882795691481792538) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 9371864807339775852568) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 945844441829752844) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 1107962482066096140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1702428837122097210) (lf 7453376408669798318116) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1270064574955225115) (lf 8043537107742221467678) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058205) (lf 1157554856673509398) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 882783596853805070) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522833) (lf 882803390479368242) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 9372080988917983051816) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 1062947379399721010) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1777825) (lf 97863514603540) (lf 1777825) (lf 1777825)) (lf 3162443))) (node (node (node (lf 24740957921293) (lf 1144046259834699888) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 9372063002007264231514) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 747672307484540936) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028053) (lf 882803388063301658) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3556974613) (lf 9297870667660967264284) (lf 3556974613) (lf 3556974613)) (node (lf 9076653868811560468630) (lf 1157532865903755278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 7748371178268217606156) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 9224317882944665042980) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1302559) (lf 8855247890182446678046) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 115459526115354) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 882783599270068238) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 9076707919149887209540) (lf 3440925) (lf 3440925))) (node (node (lf 6789194545579406164104) (lf 7822257255745224917044) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 909835987185123398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 860199) (lf 111057654333460) (lf 860199) (lf 860199)) (lf 3342675))) (node (node (node (lf 918828892453732493) (lf 8043564121643404345360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133603213598867) (lf 725162012505718792) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027432137) (lf 7748380183268449107976) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 1107994367903711258) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87421443301523) (lf 6863008536317934354460) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416524441) (lf 107762944606228) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 7305712370893166362636) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 7453367402570055188518) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218043535) (lf 9371783745845017919518) (lf 122606218043535) (lf 122606218043535)) (node (lf 1056825) (lf 909817295487451172) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 90162369609748) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 9224317901636362715206) (lf 3457327) (lf 3457327))) (node (node (lf 33538124849165) (lf 9371900852629469298742) (lf 33538124849165) (lf 33538124849165)) (node (lf 181424653697099) (lf 1108000967859552338) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639378441399271468) (lf 6567779563046216957974) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3309933)))) (node (node (node (node (lf 303117) (lf 3244411) (lf 303117) (lf 303117)) (node (lf 8707709976289488437388) (lf 9298276008120105762874) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 7748263089678137262088) (lf 121509793849541) (lf 121509793849541)) (node (lf 16107815086) (lf 7748515298953851863062) (lf 16107815086) (lf 16107815086))) (node (node (lf 927837191354318991) (lf 7895909108658213191704) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 846777897163571364) (lf 141296639623180) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 51132995625029) (lf 639588119879991308) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 7748434241857140441124) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094462601) (lf 8043708243428550230044) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 1157515274254319638) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 1062926485121990668) (lf 67626206978075) (lf 67626206978075)) (node (lf 3416479) (lf 8707809049979369701414) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 9372062969021915398174) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 141298385092646) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 882796790993436692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506497))) (node (node (node (lf 109961364504713) (lf 3539327) (lf 109961364504713) (lf 109961364504713)) (node (lf 7583703087) (lf 9372026966613175435342) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 945830694041583624) (lf 52232104534031) (lf 52232104534031)) (node (lf 9224480056519836713138) (lf 90166933094426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 6346391615862070296604) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642841255) (lf 1157554856002420748) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364932) (lf 675616916899020812) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204578857147) (lf 9002902910864219226148) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 15944730714125) (lf 9371720695450234617886) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 1125988427595989014) (lf 16980091037) (lf 16980091037)) (node (lf 999920078253867210) (lf 7453223274187839537166) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408153) (lf 909824988243640370) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241161) (lf 8043699245025388494892) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 1157533969039278148) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 909834881834975252) (lf 1990885) (lf 1990885)) (lf 3293515))) (node (node (node (lf 95117487743115) (lf 6862891436130552741904) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 9372081032898448162936) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 74773770223624) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461525) (lf 1062947375842476058) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491029) (lf 9371702679952213475356) (lf 5704491029) (lf 5704491029)) (node (lf 3825639449) (lf 1157559254183215118) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 9076536751577721241612) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672121417788) (lf 1125990074984235044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696870927) (lf 8855256897381701435422) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 129753177489434) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 891790798524825614) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 9076743947946906239044) (lf 3408159) (lf 3408159))) (node (node (lf 828759099802173576) (lf 9150539922645040398388) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119310502125765) (lf 141300532576326) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121098345) (lf 1062964968028782612) (lf 8121098345) (lf 8121098345)) (lf 3359063))) (node (node (node (lf 43433863553039) (lf 9371765723749927010320) (lf 43433863553039) (lf 43433863553039)) (node (lf 1089973376620322962) (lf 1157516372826439688) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16174948497) (lf 9224119709167897591816) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538359) (lf 134148204068890) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171548823) (lf 7527109337371195686940) (lf 118208171548823) (lf 118208171548823)) (node (lf 67624059232283) (lf 111061479538708) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 8707664920497642422284) (lf 5973385241) (lf 5973385241)) (node (lf 17114816735) (lf 9002893904764476096550) (lf 17114816735) (lf 17114816735))) (node (node (lf 999903581619609742) (lf 8043708244528061857822) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 1062939682818326564) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 115454224056340) (lf 14967070927) (lf 14967070927)) (node (lf 3227955) (lf 1126008766681907270) (lf 3227955) (lf 3227955))) (node (node (lf 11068532865974057410572) (lf 9372026953419035902006) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 113813212455051) (lf 135250735710312) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091565) (lf 7748371183765775745046) (lf 139104396091565) (lf 139104396091565)) (lf 3457393)))) (node (node (node (node (lf 565285) (lf 3375485) (lf 565285) (lf 565285)) (node (lf 1450159) (lf 9372026963314640552008) (lf 1450159) (lf 1450159)) (node (lf 130305886871693) (lf 639585915219591176) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279994892218925104) (lf 9076689879462610255894) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 26939175854093) (lf 8855148807692109463576) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098981675319574692) (lf 1157516373094875148) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327672045637) (lf 801717702841499660) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854497302812229816) (lf 9076599815166644076580) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454294) (lf 8855419025868775440412) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 882794047717539862) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 9003074034455920082956) (lf 67626072694859) (lf 67626072694859)) (node (lf 3547567) (lf 1062940778773151782) (lf 3547567) (lf 3547567))) (node (node (lf 125356406571173) (lf 9297996775047603634216) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 1107976778603741222) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 91266444738580) (lf 2105567) (lf 2105567)) (lf 3227973))) (node (node (node (lf 9597722763) (lf 981891931620196380) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 9372026969911710318676) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 1107960283042840584) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 882796790993436698) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252833928) (lf 6862900449926877265948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 1125988426924900364) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907539) (lf 891789696731136012) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144052860663513274) (lf 909817291662245924) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 51129237069837) (lf 9150368773764572102686) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 141298384551962) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868874) (lf 7231871352502177021966) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522841) (lf 1098976173398753330) (lf 3522841) (lf 3522841))) (node (node (lf 89464347826477860678565896) (lf 9372080991117006307372) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113263121064130) (lf 107762944901188) (lf 113263121064130) (lf 113263121064130)) (node (lf 15906676933) (lf 1098986069003108372) (lf 15906676933) (lf 15906676933)) (lf 3490125))) (node (node (node (lf 95118293082253) (lf 6346391609265000529936) (lf 95118293082253) (lf 95118293082253)) (node (lf 168229171806259) (lf 10805583898) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 7453223270889304653832) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618513108) (lf 909834881834975258) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30238650343447) (lf 9297933718055750565916) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639513) (lf 10804740116) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 7453232280287582666764) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245757) (lf 7305712385186817523750) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 52228882882575) (lf 7527109338470707314718) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325151) (lf 135250735710234) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 738672804676943892) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 1107993268392362052) (lf 3424553) (lf 3424553))) (node (node (lf 12550774923) (lf 9298276004821570879540) (lf 12550774923) (lf 12550774923)) (node (lf 114912455598217) (lf 1157540566511796298) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 135247849914388) (lf 62129453998121) (lf 62129453998121)) (lf 3375457))) (node (node (node (lf 96216999387275) (lf 8043699229632225706000) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412517) (lf 909815644542287880) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 882780300735184904) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310421687) (lf 7231871364596804927524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145171) (lf 8043618171436002656284) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751533025091634) (lf 10805379092) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384981) (lf 7453367388276404027404) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 7748524314949199642662) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270365) (lf 9298113863140357341214) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 1107975679092113444) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 747687700647411732) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 1126010965705162826) (lf 3391797) (lf 3391797))) (node (node (lf 11879686285) (lf 8043699252721969889338) (lf 11879686285) (lf 11879686285)) (node (lf 981896882577490058) (lf 1157559260491448428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 139104127393965) (lf 6567788570245471715350) (lf 139104127393965) (lf 139104127393965)) (lf 3178869))))) (node (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 12684992653) (lf 8043744288718243676218) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710733) (lf 1157562559697469558) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413527748780) (lf 747680008495218710) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96217938911371) (lf 9372026932528314974224) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 1157559253780561928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410819158163) (lf 945830695518486536) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117028513516011702) (lf 8707610890496253411364) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 963870386419859607) (lf 8043681221830785957916) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325107) (lf 141303619682324) (lf 12819325107) (lf 12819325107)) (node (lf 16711885013) (lf 9224254819355742208012) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 9224263840848648126502) (lf 1056881) (lf 1056881))) (node (node (lf 1319065) (lf 9150566932148176764958) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 1157522971909570598) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 945846087204503572) (lf 778333) (lf 778333)) (node (lf 3359035) (lf 1108000964973756498) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564847) (lf 9298140910026889052236) (lf 1564847) (lf 1564847)) (node (lf 8117504253868195217548) (lf 74768535683080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 9224434968838395494422) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 8043618169236979400728) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633258007) (lf 891801246301208588) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 76972793430028) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979451) (lf 9002893903664964468772) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50031738724379) (lf 9298275991627431346204) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 88520753217558) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 909805195020632078) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440913) (lf 7305793456577180106802) (lf 3440913) (lf 3440913))) (node (node (lf 11678318759) (lf 9298140890235679752232) (lf 11678318759) (lf 11678318759)) (node (lf 125908377247941) (lf 1157533967831318578) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810593) (lf 891810587452260372) (lf 1810593) (lf 1810593)) (lf 3457353))) (node (node (node (lf 1663115) (lf 981891933633462330) (lf 1663115) (lf 1663115)) (node (lf 16174686383) (lf 9298239996915272777818) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 675614717875765256) (lf 14966972619) (lf 14966972619)) (node (lf 139104664576213) (lf 1062940778772611098) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946361877) (lf 8043492070646436053020) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 141296773840910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907479) (lf 7231862344203410636812) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732084845) (lf 945846088681275428) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120958896832669) (lf 7600869293167915466782) (lf 120958896832669) (lf 120958896832669)) (node (lf 8523341871) (lf 141300532297754) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 7305793436785970806798) (lf 8389369941) (lf 8389369941)) (node (lf 3326235) (lf 909834883848290372) (lf 3326235) (lf 3326235))) (node (node (lf 101716168335497) (lf 9372026949020989390894) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1157559257807093828) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820014244) (lf 1098987168514752532) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227987))) (node (node (node (lf 918820095555379338) (lf 9150296708473952649232) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133602810945683) (lf 1157502079175065608) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027448521) (lf 7231871349203642138632) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040562678857908) (lf 909835981346619418) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1252047977422454807) (lf 7822230220953321111580) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622761) (lf 141298384551956) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 9076545758776975998988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872510601273245884) (lf 9002812839971183280166) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86441664369572614550798350) (lf 8855274911780210950174) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 801730904430362660) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 82470351585300) (lf 8523604059) (lf 8523604059)) (node (lf 3506477) (lf 909835983359918150) (lf 3506477) (lf 3506477))) (node (node (lf 12483657866) (lf 9371846809433940754486) (lf 12483657866) (lf 12483657866)) (node (lf 972891882211803272) (lf 1126010968322555978) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129722466349) (lf 882787994900316182) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)))) (node (node (node (node (lf 303113) (lf 3539321) (lf 303113) (lf 303113)) (node (lf 130304007577765) (lf 9371927876426256826426) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 6567671468958578475016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114456239) (lf 9224119716864478986262) (lf 17114456239) (lf 17114456239))) (node (node (lf 783713206245908618) (lf 7526974227183351070744) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859460787) (lf 141296639574028) (lf 134702859460787) (lf 134702859460787)) (node (lf 8929206032956583854226) (lf 1107960283043528712) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440393833) (lf 7231925407792333471780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210772) (lf 9150503880653881835548) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261234) (lf 141304022384660) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711884953) (lf 7748542315054057996300) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 9076707902657212792870) (lf 2105585) (lf 2105585))) (node (node (lf 1315079681447624741) (lf 9298239963929923944478) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 1157536166049300518) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 1107975676205760532) (lf 761937) (lf 761937)) (node (lf 3408193) (lf 1126035154961088616) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 9298276018015710412876) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898083468) (lf 882780298318872584) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846315731) (lf 891802890870751258) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 9372026936926361485336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 1157540562351046668) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 6051207673089068548108) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1702429936633724986) (lf 7748524313849688014884) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1270064576834273307) (lf 6862963501421172195358) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091061) (lf 1098966829831716886) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 6125057700878335901710) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211543) (lf 9076680887656518287410) (lf 3211543) (lf 3211543))) (node (node (lf 26940786663461) (lf 9371765739143089799212) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404162) (lf 1157554858552557618) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2105553) (lf 1062947375842476052) (lf 2105553) (lf 2105553)) (lf 3195211))) (node (node (node (lf 42333143965709) (lf 1144052856904466556) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879653521) (lf 9372081016405773746266) (lf 11879653521) (lf 11879653521)) (node (lf 13893165199) (lf 882780298318921736) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 891810587452260378) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5704458261) (lf 9371657643955939688476) (lf 5704458261) (lf 5704458261)) (node (lf 3825655861) (lf 141296774479886) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 738667311682322444) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419804) (lf 1062939679261524004) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 17044242358287) (lf 9297969747952281223198) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 141301337702426) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 9002893891570336563214) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 9224281871739832057924) (lf 3473693) (lf 3473693))) (node (node (lf 828759099802173604) (lf 8043618184630142189620) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 99135754527527676485877768) (lf 945864784204152902) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 974919) (lf 1062960569982205972) (lf 974919) (lf 974919)) (lf 3391829))) (node (node (node (lf 1171471) (lf 7527082309176361648144) (lf 1171471) (lf 1171471)) (node (lf 1089973376620331187) (lf 1157507576733286408) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027432081) (lf 747672311913824264) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 1126008766681628698) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615582834835) (lf 8043600157037493141532) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622825) (lf 141300398063636) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 7453286323483111211020) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893577273406) (lf 7748515307749944885286) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 855771900802154638) (lf 8043681222930297585694) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1056817) (lf 945846092506480676) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 91262015455252) (lf 6375989279) (lf 6375989279)) (node (lf 3506479) (lf 1062958370959196230) (lf 3506479) (lf 3506479))) (node (node (lf 59926403915789) (lf 9371909859828724056118) (lf 59926403915789) (lf 59926403915789)) (node (lf 181425459003467) (lf 1157560358258262098) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104396091621) (lf 7231862349700968775702) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)))) (node (node (node (node (lf 565261) (lf 3277179) (lf 565261) (lf 565261)) (node (lf 1433647) (lf 9372062984415078187066) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 630578721601978376) (lf 130305886871749) (lf 130305886871749)) (node (lf 17047339182) (lf 882787997316579350) (lf 17047339182) (lf 17047339182))) (node (node (lf 927837191354310794) (lf 8043483061248158040088) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9002857885867424759972) (lf 738678858970333196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 675616911396077580) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 801730900605157412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119307280507017) (lf 7896161312436369653788) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 1157516373765963798) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 1098955282677825548) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 9002956955159259398182) (lf 3449251) (lf 3449251))) (node (node (lf 98967590600869) (lf 9372080983420424912926) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663171) (lf 1157554857747251238) (lf 1663171) (lf 1663171)) (node (lf 1827037) (lf 891803990382395412) (lf 1827037) (lf 1827037)) (lf 3522881))) (node (node (node (lf 109962438246537) (lf 918841536031588368) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288702993) (lf 9372081009808703979598) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 74773770174472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 1107975676205760538) (lf 2007157) (lf 2007157))) (node (node (lf 7674566190327676371080) (lf 6420178592157042720796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 1098966829160628236) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854716100) (lf 738667307118837772) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204578660539) (lf 9076689887159191650340) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 33537051025429) (lf 6641611579735509680158) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 90170758299674) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051474) (lf 7748371179367729233934) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3424537) (lf 945853785262669874) (lf 3424537) (lf 3424537))) (node (node (lf 57727112224777) (lf 9298077842039919706156) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762757857351) (lf 909834887673495620) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876163) (lf 945863679390810132) (lf 1876163) (lf 1876163)) (lf 3342667))) (node (node (node (lf 112709673787531) (lf 7526974222785304559632) (lf 112709673787531) (lf 112709673787531)) (node (lf 1378133375436881971) (lf 88520082333708) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 6125057697579801018376) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461493) (lf 1098976173398310938) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801187861) (lf 6862963500321660567580) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 1157560353694859278) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 6567788564747913576460) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 9076897052742051069988) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882915343) (lf 9297978755151535980574) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 141303082745882) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 945833994053369870) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 9224317900536851087428) (lf 3490079) (lf 3490079))) (node (node (lf 828759099802157192) (lf 9150566944242804670516) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 110514274869385) (lf 1098987171535028294) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032745) (lf 1108000964973576212) (lf 8121032745) (lf 8121032745)) (lf 3424599))) (node (node (node (lf 43433863667727) (lf 7527109330774125920272) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 882794046778015752) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 801715507442368520) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 135247849914394) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782161559) (lf 7600896313666168111132) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450035) (lf 141300800765972) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901705) (lf 9002812825677532119052) (lf 8120901705) (lf 8120901705)) (node (lf 17114816703) (lf 9076680881059448520742) (lf 17114816703) (lf 17114816703))) (node (node (lf 8191210140627843072142) (lf 9150512888952648220702) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 1157554857613033508) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 6979534868) (lf 17114587355) (lf 17114587355)) (node (lf 3277107) (lf 945866979402203210) (lf 3277107) (lf 3277107))) (node (node (lf 11068532865973856010252) (lf 9372062982216054931510) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120410282221707) (lf 141303753916520) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057627309) (lf 738672809240461334) (lf 132507057627309) (lf 132507057627309)) (lf 3482023)))) (node (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 9372081006510169096264) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629957) (lf 6051171642093026263048) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011597390000) (lf 945838392099880982) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 44531361898509) (lf 9297870665461944008728) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675520925860) (lf 801729253753634828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995510293) (lf 882782497342128140) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 7305793448880598712356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7969822190145161576584) (lf 9150566931048665137180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 1157532866440626198) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 9076861010750892507148) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 1098969576328986662) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 9371783751342576058408) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 1157560355305472038) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 1062940778772611092) (lf 1826977) (lf 1826977)) (lf 3211591))) (node (node (node (lf 1155211) (lf 878304192522305566) (lf 1155211) (lf 1155211)) (node (lf 7583703057) (lf 9298276022413756923988) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 1125974681820758024) (lf 14027448519) (lf 14027448519)) (node (lf 68727329169461) (lf 891803990382395418) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 7526983236581629083676) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 1157562552583929868) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 76972793479180) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052860663316666) (lf 8707773020082839044132) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51131384569877) (lf 9297942726354516951070) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228309039) (lf 97867339808794) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 7305658328797149446158) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 1107983372787712050) (lf 3195163) (lf 3195163))) (node (node (lf 97318121824421) (lf 8043618181331607306286) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661167575234) (lf 141300398358596) (lf 117661167575234) (lf 117661167575234)) (node (lf 15906676901) (lf 1107993268392067092) (lf 15906676901) (lf 15906676901)) (lf 3359055))) (node (node (node (lf 112710479126669) (lf 6641539514444890226704) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816619602099) (lf 17247830049) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965257) (lf 738665112659066888) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513076) (lf 945863679390810138) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47830836387863) (lf 9371720694350722990108) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 17247191060) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 7748380185467472363532) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067180253) (lf 7453286337776762372134) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52231030431767) (lf 7600896314765679738910) (lf 52231030431767) (lf 52231030431767)) (node (lf 516157) (lf 141303753916442) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 747680004065902612) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 1126007667170279492) (lf 3457321) (lf 3457321))) (node (node (lf 12550791307) (lf 9372080995515052818484) (lf 12550791307) (lf 12550791307)) (node (lf 119310502109321) (lf 111061479784522) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 137447141605396) (lf 66527500509225) (lf 66527500509225)) (lf 3408225))) (node (node (node (lf 113809185431691) (lf 9150503874056812068880) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987412501) (lf 1157540562082611208) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505580115) (lf 9076680864566774104072) (lf 185823505580115) (lf 185823505580115)) (node (lf 135805995245751) (lf 7305658340891777351716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 8855274910680699322396) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751533025091610) (lf 17247830036) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 7748515293456293724172) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 891803992664358950) (lf 2105473) (lf 2105473))) (node (node (lf 270361) (lf 9371900839435329765406) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 1157560355171254308) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 801730896981164052) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 9003074068540780544074) (lf 3424565) (lf 3424565))) (node (node (lf 15906250925) (lf 9298077849736501100602) (lf 15906250925) (lf 15906250925)) (node (lf 981897982089117834) (lf 1157560360003092588) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399366860) (lf 7231871356900223533078) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3309941))))) (node (node (node (node (node (lf 13020315786) (lf 3449251) (lf 13020315786) (lf 13020315786)) (node (lf 15906349229) (lf 8855419042361449857082) (lf 15906349229) (lf 15906349229)) (node (lf 59928551661581) (lf 630578715964833800) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734799) (lf 8707610882799672016918) (lf 17114734799) (lf 17114734799))) (node (node (lf 113810124955787) (lf 9372080975723843518480) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740197) (lf 725157614727577612) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953375891) (lf 9076743914961557405704) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144050661371592886) (lf 9002758795676143108132) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 963870386419851410) (lf 9371846795140289593372) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001528610995) (lf 135250735710228) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 891789699013197836) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 7748542329347709157414) (lf 2105599) (lf 2105599))) (node (node (lf 1319057) (lf 9298140884738121613342) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 891803996489564198) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 90166933094420) (lf 778329) (lf 778329)) (node (lf 3506491) (lf 1126015363751673938) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433743) (lf 9371927886321861476428) (lf 1433743) (lf 1433743)) (node (lf 8707800064226900869260) (lf 738665108095533064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846348531) (lf 747687700647411738) (lf 16846348531) (lf 16846348531))) (node (node (lf 82208726765350394861289480) (lf 8043699234030272217112) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424633159703) (lf 909815644810723340) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 1062926485121302540) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731871803) (lf 9076680879959936892964) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 9372062967922403770396) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 141297311350806) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 78072305057806) (lf 138003542139083) (lf 138003542139083)) (node (lf 3457297) (lf 7453367409167124955186) (lf 3457297) (lf 3457297))) (node (node (lf 12215189671) (lf 9371927866530652176424) (lf 12215189671) (lf 12215189671)) (node (lf 8412670172896167502018) (lf 1157536166854606898) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777873) (lf 909824986230177812) (lf 1777873) (lf 1777873)) (lf 3490121))) (node (node (node (lf 1155085) (lf 981896882039767116) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9372026973210245202010) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 9076473698983914684424) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576181) (lf 1098969576328445978) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 8855148809891132719132) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1157516373229092878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 7305649320498383061004) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084829) (lf 9002956954059747770404) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990895282853224588) (lf 7822230222052832739358) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341855) (lf 111061479538714) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 7453367389375915655182) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 8707773037675025088580) (lf 3375389) (lf 3375389))) (node (node (lf 97318121808009) (lf 9372080992216517935150) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 1107993271278157892) (lf 57729259986953) (lf 57729259986953)) (node (lf 974953) (lf 1107994367903711252) (lf 974953) (lf 974953)) (lf 3277139))) (node (node (node (lf 918828891648401546) (lf 9297870661063897497616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102816619585683) (lf 88519813005320) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948559) (lf 7305658325498614562824) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 945864778902454298) (lf 2023543) (lf 2023543))) (node (node (lf 1252047979033067543) (lf 8043591149838238384156) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622745) (lf 97867339808788) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 9224119711366920847372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 9076599816266155704358) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 9150422816960100646942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499761) (lf 882795697723179044) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 1062931982679457812) (lf 6376087583) (lf 6376087583)) (node (lf 3522861) (lf 9224281872839343685702) (lf 3522861) (lf 3522861))) (node (node (lf 12483674250) (lf 9371864823832450269238) (lf 12483674250) (lf 12483674250)) (node (lf 1663051) (lf 115459526295634) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 82470351618070) (lf 68726792233005) (lf 68726792233005)) (lf 3539297)))) (node (node (node (node (lf 565257) (lf 3187075) (lf 565257) (lf 565257)) (node (lf 103915460010125) (lf 9298239979323086733370) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 7231754255613330292744) (lf 114912724082885) (lf 114912724082885)) (node (lf 17047617742) (lf 7231925400095752077334) (lf 17047617742) (lf 17047617742))) (node (node (lf 927828394321764490) (lf 7600761203478323494936) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702322573477) (lf 1157507577001721868) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929206034056095482002) (lf 1125974681821446152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393817) (lf 7305712384087305895972) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107210760) (lf 9298077833243826683932) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 141297310711830) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 909804097522712588) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 9224281855247157641254) (lf 3285391) (lf 3285391))) (node (node (lf 99517413531813) (lf 9372026940224896368670) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 945847192018108454) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 1125990074983677972) (lf 1056857) (lf 1056857)) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719405) (lf 9372062994310682837068) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 891787497707831304) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 909817289648668698) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 9372080980121890029592) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 88520082128908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 6124994649384040972300) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204713140467) (lf 891802893152731172) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1270064576834289691) (lf 7527046288075924013086) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12684992669) (lf 1157559254720086038) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 7231862345302922264590) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326231) (lf 891810589734125618) (lf 3326231) (lf 3326231))) (node (node (lf 22542605918217) (lf 7527109346167288709164) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276964839618) (lf 1157560356110778418) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1712289) (lf 1107983372787269652) (lf 1712289) (lf 1712289)) (lf 3244363))) (node (node (node (lf 42334217707533) (lf 5756068777307456864272) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686377) (lf 9372063014101892137072) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 891787497707880456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641205941) (lf 945853783786012698) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801155093) (lf 6862945485923151052828) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 1157554856136638478) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 8707601870102859120652) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419772) (lf 1098968476817358884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636696870935) (lf 6863008537417445982238) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 10805379098) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 9076680867865308987406) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 945863680867319876) (lf 3490077) (lf 3490077))) (node (node (lf 792726454291169416) (lf 9371864822732938641460) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485861384) (lf 1157540566243360838) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974887) (lf 1098989367538040852) (lf 974887) (lf 974887)) (lf 3424597))) (node (node (node (lf 25840603766799) (lf 9297969740255699828752) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089971177462849682) (lf 88519813054472) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16174948553) (lf 9002758780282980319240) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 111057654333466) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118207768879251) (lf 9371765730346996776988) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622809) (lf 108862456250388) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 7748434228663000907788) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893308837950) (lf 882796793409601574) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 999887088878010510) (lf 8043699237328807100446) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 96718788214909369626001440) (lf 90170758856740) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 108856348983316) (lf 8523603999) (lf 8523603999)) (node (lf 3162419) (lf 1098987168515031110) (lf 3162419) (lf 3162419))) (node (node (lf 59927477723149) (lf 9298140897932261146678) (lf 59927477723149) (lf 59927477723149)) (node (lf 181425459019851) (lf 141303082745960) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507057823917) (lf 7305649325995941199894) (lf 132507057823917) (lf 132507057823917)) (lf 3408241)))) (node (node (node (node (lf 303125) (lf 3309947) (lf 303125) (lf 303125)) (node (lf 11142112670088899641358) (lf 9372080998813587701818) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 112713566560397) (lf 9076428662987640897544) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132188794928) (lf 9076680872263355498518) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1187857) (lf 6862900447727854010392) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925874) (lf 1157515273583230988) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 46734814781461) (lf 738667307118788620) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 8707664933691781955620) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828750302635278472) (lf 8043735265026314502172) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074909) (lf 801729254424723478) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 1107962482066784268) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 9076743931454231822374) (lf 3482023) (lf 3482023))) (node (node (lf 125355869667493) (lf 9371765736944066543656) (lf 125355869667493) (lf 125355869667493)) (node (lf 1728707) (lf 1098969579348983846) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 909818389160312852) (lf 1827033) (lf 1827033)) (lf 3547567))) (node (node (node (lf 109962438312073) (lf 878288799225069596) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703085) (lf 9150566961834990714964) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 1062924286098046984) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727597867093) (lf 1125990074983677978) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850316) (lf 6641539521041959993372) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135801968418983) (lf 1157559254048997388) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 747674506507796492) (lf 1761367) (lf 1761367)) (node (lf 138005018534075) (lf 9224263839749136498724) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 51129237069845) (lf 6862972508620426952734) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 141298250317850) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051466) (lf 738668411193950222) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3473689) (lf 8707809056576439468082) (lf 3473689) (lf 3473689))) (node (node (lf 57727649128457) (lf 9371864818334892130348) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211393167559) (lf 945863684692525124) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242213058) (lf 107759119400980) (lf 16242213058) (lf 16242213058)) (lf 3391821))) (node (node (node (lf 112710479093899) (lf 8043483056850111528976) (lf 112710479093899) (lf 112710479093899)) (node (lf 168228903354419) (lf 88520216551438) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465169) (lf 6567779555349635563528) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 1107983372787269658) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704687637) (lf 7527046286976412385308) (lf 5704687637) (lf 5704687637)) (node (lf 3825541145) (lf 88520752545812) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 7231871351402665394188) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 9224480012531250675748) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52231030431771) (lf 9371765731446508404766) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 134151224066074) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1107963581578412046) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 1062957271447568452) (lf 3178789) (lf 3178789))) (node (node (lf 12550791341) (lf 9298140896832749518900) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614601) (lf 1107994370789785670) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 129749620686868) (lf 66528037642313) (lf 66528037642313)) (lf 3539287))) (node (node (node (lf 1216014783430656015) (lf 8043618164838932889616) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 64325255864371) (lf 1157532865501102088) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033618231379) (lf 9076599799773481287688) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 137447141605402) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615985488019) (lf 7822257242551085383708) (lf 100615985488019) (lf 100615985488019)) (node (lf 67624193450011) (lf 115459526115348) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 9076599801972504543244) (lf 5973286937) (lf 5973286937)) (node (lf 17114783967) (lf 9224254833649393369126) (lf 17114783967) (lf 17114783967))) (node (node (lf 1318945) (lf 7896161313535881281566) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 1098968479837356068) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 129749620047892) (lf 14967070879) (lf 14967070879)) (node (lf 3309875) (lf 1062960569982451786) (lf 3309875) (lf 3309875))) (node (node (lf 90673421238059478307602444) (lf 9372080996614564446262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981897982156300482) (lf 137449758998632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139104127590605) (lf 9076536757075279380502) (lf 139104127590605) (lf 139104127590605)) (lf 3506545)))) (node (node (node (node (lf 1677860873) (lf 3416479) (lf 1677860873) (lf 1677860873)) (node (lf 12819226791) (lf 9371900864724097204300) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 7231763262812585050120) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 1062931982680129558) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 7822230218754297856024) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 1157522970164740108) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 891789696731086860) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410180837560) (lf 7453367401470543560740) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 972878685320454280) (lf 9298140883638609985564) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 891801246972297238) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 738668406630416398) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 1107976775717945382) (lf 3211535) (lf 3211535))) (node (node (lf 1324087980348211239) (lf 9371846801737359360040) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 1125991177113255974) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 1098969576328445972) (lf 1810649) (lf 1810649)) (lf 3375433))) (node (node (node (lf 13624254603) (lf 981891931754414110) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 9372081013107238862932) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 6051207670890045292552) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675407239156768820) (lf 909818389160312858) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14161207443) (lf 7600770212876601507868) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 141296773791758) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 1107962482066145292) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135045111048782010) (lf 9002920925262728740900) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 85837127663781805736280084) (lf 9371729702649489375262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 141299189956634) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 7453232281387094294542) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 7748524331441874059332) (lf 3244315) (lf 3244315))) (node (node (lf 101716168335525) (lf 9297996778346138517550) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661570228418) (lf 1062957275004371012) (lf 117661570228418) (lf 117661570228418)) (node (lf 16443547845) (lf 909835981346619412) (lf 16443547845) (lf 16443547845)) (lf 3457359))) (node (node (node (lf 112711552868493) (lf 6862900443329807499280) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617462112403) (lf 141303082745889) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436416017) (lf 9002749773083725561864) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618382004) (lf 107759119400986) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47832447000599) (lf 6862972507520915324956) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 90170758299668) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 747674510937079820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345131196) (lf 7748434242956652068902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86440483642843358226989070) (lf 7822257243650597011486) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516153) (lf 137449758998554) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 801723200399654932) (lf 16980353181) (lf 16980353181)) (node (lf 3522857) (lf 9076897070334237114436) (lf 3522857) (lf 3522857))) (node (node (lf 102266259734666) (lf 8043618185729653817398) (lf 102266259734666) (lf 102266259734666)) (node (lf 972891882211819716) (lf 141300801011786) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 1099008059235991572) (lf 1941613) (lf 1941613)) (lf 3440993))) (node (node (node (lf 96217938927759) (lf 9298077826646756917264) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 141296371826696) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505596499) (lf 891787499989942280) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 7453232293481722200100) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003801809042) (lf 9150422815860589019164) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107379) (lf 129753177489428) (lf 12685107379) (lf 12685107379)) (node (lf 16711885015) (lf 882782499758440460) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 8707755006783841157158) (lf 1056895) (lf 1056895))) (node (node (lf 270353) (lf 8043744273325080887326) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 1125990077601628196) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 882795691481792532) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 9076861044835752968266) (lf 3359031) (lf 3359031))) (node (node (lf 12684992677) (lf 8043708259921224646714) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 1126029660020228204) (lf 1679437) (lf 1679437)) (node (lf 1135039063399366828) (lf 7305658333195195957270) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p31732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec332818f132d41d6023805f10e605fc83a5099a0562fba84bc2d905b6265c01788a0a12b08ec11e8997005a21ca849d02b0e0e1c344f9870913ee0e7c848c9e70bc22fba83dd02b0e0e1c2c4fa870d13e61c244fb86fd0b5a16a42d1838d070212d40a2863511de1a648448133100a178c2f08715135a279c392842d00be21cc11e907588c202b2815c7070e1627d438489f70b52168c83a902b0b7616e45f88637096a27aa815c7070e1627d438687090b52168c2fe907b205613c427a89eb13ca0e7c2564bdb8a422f6a847c23d08c2186a846c3190da940ae83d870d0e1217f42ff87070b460e341c0908b211a40ac477508da0ea177c383870b13ea1c344f9870913ee1bf42d4838d070e153418f86d5211220741b482d905b61c4c4cb88a10fde047c30d802f08ba2792845c7070e1627d438489f70b52168c31a8637095e27aa844c31f0a9a1a6436a9087900641f640f881ca0f71c3438485fd0bfe41d42ef87070e1627d44f989f70dfa168c1c6838120f6265c16c823b20fa421c34c8803100a1c4c38a881d0fe2186c2c684610daa21cc18f805f20d9421e38687090bfa1c1c38589f50b5a16a41c6838709da13c427a84f913da27ac4f288a1073e046c26b83dea0fb1c24383870b13ea27dc4218387070218d431c89c920fa0a5a842d08110e60084841c11f114142062d6838d0716017c05d507f96e2005c57e507d8c6216da83dc70d0e1217fc383870b13ea27dc421838720f616dc3188ffb139218e438687090bfe0824835507b8c4616da83cc7090e0e27dc38589f513d618dc83550778e361cea83ac7070e1627d438685d313e541ce5ef8bf90e0e168c2cd853117d2146c4f84b0996121a3457e49e993d215b44ab50718082001a837c5a3071a0e040a3506b956e1c1c2d1838d070241ac836c14711dd41ae5ac8133160941a61c08379174a0c327cfc5c10c4a3e7a833c70d0e0e183a832c70d0e1217f2831c34d02e5236e83183150622236a831c8d5063a240282ac70309da15842c949e388d64152335c66f0cd623bc4f1812513e141861bc859b02e5156e2ad8324a0bf00040f2505383061554829505d848206840e94325864a416e0c18144a0b3170c0cc50578c4216da82ac39f07c1414e2b985b0a0a3140c25750478b96329281dc39108ca15cc823903b0b620fc428183ae88df1c342374aa395422a8c1c7504f8b3616741c7504d8c4e0b12825c39f0aae1092824cb070b8e2bea30ec70d0c39411e2a78551075d41165708adf071d142638585090d3d410e3c6836ea083172c6ba503b88ca40ec2d8503f87220eb280ed01d06dd40f630f868282df06040b7503b87a6113a81ccd93206f173c6de50358e361f9a819c1a1058140c638a8804a05f164c3a4881f0fb940b640f8760a05701840a35029903e1f323f1c7190fc6164a813c31d203d40962cb844ea04700f40f15021848e400a80fc5490bce07dc20687650f771f943dd501d8f1620a6415882890230fc4299472d90221cb2761cecb0a3a3b0a80dc81f0ef540661a4834b0351405e23e9015825e1ffe3e2873f8ffe1cfa809c03d000d404623a80c2a01f087c0f3500d860e18bc159826c88df11bc30e500b860e0acc3178272a013170c0cd5007848e0ca40c78a97952e2a541c74b7f96fe2e041c75005830a04742d4838ea007063c0ea500182860a143a5877d900e1df27ffc6270b6d3ff602c80069ff7063c19482949ff30ca4123838e9fef16f42e18422822f061408b416d830205b27fac39f07c93fce1c980069fab00f47ea4ba788fe2e9c3964ff18b8e3b027f7cec10b8e3aea7f6c5bb0b6d04760c2811c9fd706041a6816c9fd301e47f3c3eb0e3f1c7c40887ac902f1b1440b4fe58722001a7f1c47d1fc30fb47efc7af0f89205e09786ab0e861f6440b4fdd842a079a7eac395000d12f63158fd487fb0e541fe44b9897a12e42c94fdb872e001a7ecc62f0b6d1e1641587849faf0c2c0f34fd58b8616da7e9c6f10d110ee61c983b89fa31bc430746ef8dfe1bba7e7c7010a9a0dbc0a1878d103e1d227e6c7050c320dbc3f987f50f211c3e09787410e1e1ec41f74fcb903e1fba7e4c7c510271ffc4094fc7807a01927e2c03d0402018a3fec5c10b6d1f4e31585b68f9320ac3e947bd90561ef2388c393077d190e23e87c90c861c443fe47e9901e1fa27e1c4d50d093f062d6838d0716017c05b4ba58e121c1c5d28fbd8c5e0c2c35d4ba5833a1c3438587090e0e168c2cd8fbd0c4e1ae435d8fa70c1e1a04341850f05e214cc25b829f08822e947d585d1179d2e962e88ba49f7b173c7de473d829a04bc03c873d1f7f204438f4fbd8b962fd27ddc5ad0b3614bc05f844f1f73135c0834ba790221f0a3d7c7ff0f5d2cfe5d3851d167d3ede1ca8417075d3eb638687091f593ed6099812c9f6718e431b8fb184b23ea423e4faf8fb21f223e3c7ed0f8d3eb610185fe9f5711fc12d8fa98f921f643bb4fa78e161c1c1c383790d021a0c26c82c09f4b0a845984fa38546096a3abc80f0ead3e8613d82588eeb1fb43ba4f9f8e161c24147865c8f671f643d94f9d88020fb23ccc80f0f313e6e385870709aa1a027ccc03b015e02427cbc0bd000d3e5601d80068f3b20443ce475990221d627c9c70d0e0e088c3084f9188ba08ec2ed86189f1f16b42d483b707bd) (ReplayFast.packedGroup 6 0x26544c7899312fa175c31b8bf082bb03640ae4843819e032447444538c561a0a040c70d0e0e166c1c6837908ba117c229898f110a28cc0408174846716a42d184b5072212bc38687070b5a166c1c6838b06f2210c11981751302263c2418237047a24cc43480b700a6001a119c5a90b4612d41c884af0e1a1c1c0ae8981131e120c119823d127e21a403d800690870e640ae870d0e161c1c37e898f1326175c1e7861b0f46201c3f8415d8b360e341bc817080ff1c3438587090e0e1bf42d485a313ee27cc4fa807f13ca117427a85d713d62f040ae89ad046e178c30d87f10e2a1e8c42188ef079d210e4cb80470e0e210c450807f13ca16b41c6838b003a008c05d8872932f1c1c38689f300fe279422e870b13ea175c38489f702ba26b42f186fd046e186c3f787130ec22f048158bfb0c72272418e8387070207dc4abc18905390576383870d13e61c2c4fa807f13ca175c815870913ee057484848ef873212d20aec7070e1627d442188a105b605f403f89e509ea1c344f9845d20d6255c030805f11de21cc11e90750e4a1c9c38a87170e6a1e443f0815d021d255e83587070e1627d438489f712ae18e44e4884311420b6c38689f300fe27942eb84f508ba40ac2d685a307160e042168213073206240c783cf132e1ea411d81bb0e361d7a4abc7070e1627d442188a105b62f0438689f300fe27942eb84f508ba40ac38489f70dfa16b42d18bfb0d32178440489e70e2e1e9483583cf12ae0e64216506b8e0e210c450807f13ca0074011908110e5210e383870d13e61c244fb8bc1205641ec5fd85e113ce41cc4f588430b52168c1c68387095e046c05f800700b241aa83dd07317821c1c38589f50e1227dc4218387070218e44e4908b052e03043188f9703b609ca839c7070e1a27cc38589f500fe27942eb902b0e1241ec4fb4957808e1c1c38689f30e1627d403f89e50bae13d422e86fd05b61a64402871512ae05f439288ef00b621cc11e80ac92af011c383870d13e61c2c4fa807f13ca175c27a870913ee1bf484489570bc221cc02f89e69f2f16a41c683871f2e046a5e0c6350e0e1c344f9870b13ea01fc4f285d709ea40ac38489f70b5a168c5f785e30bc226b44f38bc1085a011c02f806110e623bc4ab82d905aa265c4e4818f20fd2f06383870d13e61c244fb902b0e1627d403f89e50bae2fbc2f089e70bc626b431a89eb09ea210c2d4838d070e0e0425485bf2106011c20b805f00c20164839887311de18844ab865d05b20b6c4cb8bc11141420e383870d13e61c2c4fa807f13ca175c57e85a3071a0e04558814911de297e0998b5093d71c1c38689f30e1627d403f89e50bae1c244fb884313d618dc8368a5ea0f726b483cc5e317dd41b61d685bf17e1297e38389eb0b4616b481587070e1227dc38689f300fe279452f89e7085a011c211803f0e1627d42eb88430b520e341c3838117de178c4d6805f00c221cc477907b05b20b6c16a8997114227245e0c18f000e046c05e829294bf17841cd8bc093db16fc1d749e9831e0a7203fd085073240ac383870d13e61c244fb907913ce178452f84590a9227b400e870b13ea1bf41c5838717de17644cb81d3035241b4023840d21061edc38987dd0fde164c03f8873047a185a03fc7070b5a0e341c580b9010601fc4f4506d8e0e41e44f389ed003a16b41c6838b017641b4439508593da00742d485ad07c941e6383870d13e641e44cb89ed003a1c244fb85a9071a0e1c84985e3210a26b2849c7070e1627d438689f320f2265c2ec9098a10727b400e87070e1627d42d4838d070e13e484149578e121c1c4fb831f0a9a1c344f98461047a05fc38589f50dfa0e344ab507b8e121c1c4fb831f0a9a1c344f98461047a05fc38589f50dfa0e3431b84f112af1a6440188050e261c543a487250fbe0504054859302aa01b48308956a0f327b400e838b070e074c540c223035127b681587070e1627d438689f30e1227dc2d685a907160e1c4f685d9132e41e454083e503aa178c2f085c3135a279c0c7839f1392199431c8a84a0f31c1c38689f30e1627d44f685d9132e1c244fb86fd212a00bc01688a110e605f4230907913ce17848368047015a1ca438c87f70c2d41b6383870d13e61c244fb85e12056168c1c683811566013483650798e0e1c344f9870b13ea27b42ec8997005a21cc01788a1212e425481585ad0b460e341c0907b085a0e7c1d0909320f226b4025906ca0f31c1c38689f30e1627d42ec899720561c241c58381042641e40c78664a1271c2438389f70e1627d44f5863720561c344f9838b07022acc55b85e30cca26b40c78212a0f71c1c38689f308c21c2c4fa84f902fa168c1c68381008e02b439287270e2a1c5c39a87910fc2043c0ae814511dd057606c87090e0e27dc37e859b071a0de42a6831f0b260dbc0ae817112ad27b681587070e1627d438689f30e1227dc42185ad0b52168c84c85e30bc226b44f3909d2136424c211842d007e011c02f806110e623bc0bf823d0a9a0c7c83a87230e261d240a0814320f612b427689ed0906001a84ec7070e1627d42d4838d070e0b6c84b9082a13729fc383870b13ea27ac278870913ee18dc37e869910121c5c3ae88050e2a1c9438689f3213217844f385e3135a40ac2d685a307160e0484a9075085a084c1d0818917e2)) (q (ReplayFast.packedGroup 6 0x2b145a48431168901661c683870b52046a02bc7090e0e1c3452886fd0b5a168c2cd838d07160e1c7d2804700b2015c01d8055007e26e44919061110a108c18e823502f615344c7845f0bbe3ea452385370d421b4c2ff881d0b7a1c4c0ea8723003a02b27d4c17b0246159c81781409f4b1c3438385ad0b460e341c58381084a0fd402183f3148e02dc0a3906114662214491898f00e2048c5624bfb8dfa16b42d18749103a0f1c36a80470bbe10b22edc7e50e7100962ed802497670cfc1b743c7863e050a1e2c63921190f0e1e283c317660f1c5de499f8e1a1c242dc85fe8bbb1c34383899f0bae17724cfc70d0e0e267c50d4be387160e1c80149118bb224425e0ca770fb52df62c98a798e6a201c3ef47178e2e1c9a53bc82b0ea128be34c85c70d2928ae1c885bb075d287e0888873028525f623d8fa904ad0f261c58381042608cc03243c587860f241e245e78e1a1c2438385e712fa294250cc0bb110927d611980068bbb17744d449f38b8206624f5cbc908022f8a4cfc5d9133d00960128a7e93cf1c24383870b14a61c3452885ad0b520f9450e85d7004629fa4e7c66f1481268e38587090e0e294c3378a4292fb17944dd45e78e1a1c1c2f343c5878a2f4a4b8c70d0e161c1c52788ad1352286c2ee802714fd22ae5d78fa51739179e2f085e71371220606d866f166121a61c383810525212611081a48bfb1c6c395415d8e0e220443485fd02ba08cc4248006910322ac4404911804229fa440c70b0e0e28bc3868a2b1102268c2ec8ba910d22dc41c3838115fa0a4c48848ab8e161c1c517870d145622044d185d910d217f40ae823307020e2c10988490b46166c1c68379017a3e5c57e814516a22c9c0b888ab00ca042c4b889cf14fd220643485fd02ba08cc1c0838b04261c1c424870b145e1c34515859b071a0e1c1bc81d5000e220450c85d716a225f45d480bd1f2e2c9c0b8803312e2273e05789b7829a2b324bec869070e0e04129829310d20e2c0ae838703aa1c2c3838a2f0e1a28ac4408a190bae2dc44e7827915f9244613c89ce910317f41c0838b10d2084c11985a3071a00b40a2806482bb21a42fe87070e1628bc3848a310e1a28ac2d1838d07160e1c1c089b70bc62fbc2eb85d91432268c0ea802d11020574488814711d300f403348698bfa1c1c3858a2f0e1228c43868a2b11d2268c2ec886920f226da434c20110d123a6434804703121c1c424870b145e1c24518870d14561bf44748a1908ba175c4be89b7031e06444e783ab0c722fc44f2c70b0e1216a42d1865d0cbe188c256497d846e178c18e81f70c363f2c3b048e990d2011c0c487070e1228c43868a2b12fa0074016888102fe08f423080ad0e461c4c3b088e9139e063c4db85e3063a07da474c70712fa00bc455802d11021c2c5178709146218e4474497d90d21c1c3858a2f0e1228c42d1838d070225f431c89cf031e05144c949c98182001a4c9c5ad071a0e2c0358069007602e24bec869008e06243858707145e1c2451885ad0b520e341c583871326220405c803b132e2444034854d063e063c4e782d5135a031c4be49ad82f640024cbc38d0b460e040a2499390d2168c1c68381012e264c0c7814500d5264e38385a9071a0e1c4e7897d11d31c1c2d1838d0702264c06388e893271c2c3838a2f09f20b543848a3106321c345158461047a05fc434804703121bf42cd838d06f20a143bd87130e461ccc3c680a9021a0dbc03680d902b205d44b8486983121c2c3838a2f0e1228c43868a2b0b460e341c58387070221a42eb85d91432268c4c08881132e05fc4c9818f139e0c640a48911135a0b5400e802f115613e40638111050a406c39949ad9f26074a4c9c7070e1628bc3868a2b10d2175c50c85d91346260444085fd0e1228c42d1838d070226dc2f18ab30096264a4cbc7070e1628bc3868a2b10d2175c50c85d91346260444085fd0e1228c42d1838d070218e44e7818f136e05744c9c149122126062d6838d071600b405d497d823e22aa434c5fd0e161c1c517870914621c345158bef0bc626dc43485c103262fc431c89ce90d317f4383870914622fbc424886917e21b145fc85b70c4e24ce5fa85cf1f262e4a434c707109216dc3838ab1109216a42d1838d070e0e0443489cf1266052457e81990756244406388ab005e047a499c015177923be276869890d3188c5f4870710922bf432489ed143e125c5de45fd8e1a1c242fe88690e121c34383870b145e28c451585ad0b52168c4778637143e24cc83285b30b7612ac4be868d0bae28641ef8f9b1792006c5be497d9562004c5b849338e1224cc386860303264192477c93310d21c2438686030e0e1c2c5178a2b11de063c4d1893f8bb22fc2499c8690e121c1c3858a2f1462273c450863911de16f483248ef956e004c5bc48e9828a24422fec5b90bf922862dc906490e71d2440f873290d31c2438682090c051fc638b87f284670e2c1c0803d0425057609881e90bc6012c0358ab28103036403f80db01020b3c386870b0e121c1c37e85a3071a0e04119863502ba26544c789930bae422434c88cd100a052438a87f10c3608dc11e893300b621a23d2c70b0e0e1a0a1e1ca7914ee0f0c53f46658d320f3c40487f50f49197e33285b30cbd08ce06c807f01b6020406f823302ba1c3438587090e0e) (ReplayFast.packedGroup 6 0xf8c0d281a700b626a407b898f0e16293c3c188ad05b613e40be870914a21bf41c383790c6a16fc434818903720b14333861f0d021a5432d83b7100a0e7c519871502ba15b422887df200106e6053819d0e0e1c2c3868a4f0f0622b416d84f902fa212c06c8843110a008411c810f03721cdc3aec7f50eb9210e2d6838d071602e40418f9501f61c423d2c05b00ae1e0c1c3838100621e9405782930b7e015c383870d1096065c7e089ed0c921c1c386884b0b6d016e02b822f0e0e1c343858a4f0f0622b416d84f9008e1c24528884b0b5a16a41c3838107ca007401887a5052617040cb805b1246153418f8801019228ec32485b6900305f450f47a5870e0e0414b422f8f0600dc4b840578e0e1c3407b898f014e1e0c45685ad0b460e341c5838707020a4c14b81890b8207040c786351372015c117807f01b606a418e87a50f1e03fc000814500c6088405c47a58e161c1c81e478f8e0e1c2c3868a4f0b52166c59884e3139d0c7638587090952188c32d422f8e121c1c3868a51063a03dc4c780a70e16293c3c188ad05b605f402386fd034227141a1822f06de1e34389876103e1015e38487070e1a29444dc831d01ee263c053870b149e1e0c45682db09f205f4023884b0dfa16b42d4838706f20f9450d83c307760ef43d281a1138a0d0c117836f0f1a1e3c38987150ec220140fb86950bce199c0ae82c500ae03ec00347a58e121c1c3868a51063a03dc4c780a70e16293c3c188ad05b613e40be86fd00fe06a406d833f0106221411a80230e6b0dbc087878f035b201c39a40838b5a0e341c58083017103de3868707109606dc07b80070b360e341bc80bd02e103de0db870d0e0e212c1c38379035a1e9416280f7000d1e960d680a70b360e341bc82bf02e106b603f81b70e0e1c3442581ad000d1dfe491854d018e0f1c439810c8e3b1e3c1b741ad8e0e1c2c3868a4f0b360e341bc81ad0cde290407c8170836f0e3401d9060835b166c1c6837902e20364053819d0e0e1c2c3868a4f0f0622b416d84f90e12294437e85a3071a0e041bc81ad028a18d449186950a9a0c7c40088030e3a1c4c3bf881d05521b4419a86a1061a2842053c70d0e0e212c3858a4f014e00f400380bd036e263c07b80f900fe2904343866f16ba2e745d78ba520d2301432ec2f9142106de38487070e1a29441c080a7109600f400385a3071a0514491831f0f0622b40d68635017a03643858a4f05b613e40be86fd07160e1c1bc865d0e261ccc3c68803021e1a6434a801d0cce074c16189a900fe06dc5d9465d8e121c1c3868a510702029c425803d000e168c1c6814512460c7c2a68783115a06b431a80bf02fa011c37e859b0e9220740a086d102461a8429a8a46835b1c24383870d14a21c2c52785a90b460e341c38381017a02fc14b84af028a276451d88430c722c12053c7070e1a1e0c456884b0b360e341c3838106f2029c01e8007035a19743358b23052d19ae386870b0e121c1c2d4859b070e0de42e08f9f16f20b0432d807f01be290424187a509c51976386870b0e121c1c4ec866b0b822de432e466b8e121c1c3868a510e16293c31c85a3071a0e0433541ad8e0e1c343c188ad014e00f442580070e1229443858a4f0b460e341c08b2b13b218e40d6866b960a031c0e5c145124506b63c180a70e0e1c3445681ad007a212c0038b2b03961c2c52787090b52168c1c6838b070e0e041bc865f16f219742df81cd095a00c4242848301823e9c05786b9028a0c3452082c1158a19ac56a41cb8e121c1c3868a510e16293c4ec8639115a16b42d4838b070e072c4d4897114da197c5bc865d07460f925bcc70d0e0e16a42cd838706f2187c31182c909c62fb2595c70d0e0e166c1c6838707020de41498b2384be01fc0b880db131d2c8606d807e95830e1c1c0829c94db2e645bc81af150907d63538a46835b029c383870d0f0622b4425859b071a0e1c1bc806d02ea263c06d814d00fe0b04809870d0e0e168c1c6838104be27640a28add018e248a053ca6d205e0e2c1bc80a716421c34383860f08822c8c2178b151582166c1c68175131e085401e870b149e1e0c45682db09f205f442586fd070e007408780070e661cd438987150ec21e3c0fa8b131fce41ac1b781ad165541ae38487070e1a29441c3838106320c544ec8a1104c60a4a7f3c153161d2cae0e689a883eb011c38687070e1229440c4820113720c740f881f5046a179c7f38076814f1c1c385870d149e1e0c45682db09f205f4023838b070e01b4536801d015e043c44280310e6a1c540e687250402029c11a89b894db29b458a870d0e0e0e2c1c38b2703a62caa817c70d0e0e1842595c1b313512c765918b2b0b5a168c58e842308020572815c0c1052d2c8658a85d1164140062a485929f9705f408880ad1f531cd4403872497db290406f807e8f0701647d4871b81b21c34383870914a21c2c52786fd01d6265c07780ed017a02fc4c78923148201fc34384ed0cde0b4419f8b5d17da2ebc09181211f66284434a9069101a0aa438d87829f531c34383884b20252d16383870d071a41844c7870914a2212c3858a4f0b52168c2cd8387070218d431b86391476276425782970c622d14083848f056a097429b8a11174a048459d4b458e0e1c341c69061131e16b42cd848109ae291c22781231466))) (q (q (ReplayFast.packedGroup 6 0x212c2d685a30bce05745fd84290b86010c0cb800703822b9456c80bd20d20792053c70d0e0e025c02580a7137103ce31c82d50509029e0c780348137022438987090e0e1c34528870b149e03dc31a863913b2029c07980570e0e1c342d6838b071a02ec442870914a215340bd80890e261d2407b86350e16293c31c89d9014e0f1c026815d013628ec2d48ff4814f1c34383809b147616b41c5838d00ae02ec44287b70e1229442a685a90b460e1c053811f096a22b41cc839f02ba013422d811d081903de386870701121c4c04d8a3b0b5a0e2c1c680570176221440e87490e12294418f854d0dfa16a41c386d50bbe03dc08f88ad018e276405383e5073e0574026811d8bce29940c780211351029e383870d071a0e1c2d4811f115a031c4ec85ad0716015c05d8885143625c4053818f009626e207bc7070e1a16b41c5838d00ae02ec442870914a215340bd85a3078e01340ae842d073e03ce50d87070e1a16b41c5838d00ae02ec44285a9070e047c53480231159026e383870d0b5a0e2c1c680570176221440e87cd0e921c24528831f0a9a05ec3858a4f0dfa168c31b84f10daa177c04d83c7094601341cc842d02b9026e38687070b520e341c380c90135029e383870d0b5a0e2c1c68057017622142d4838714ca008c04dc11f1159022638487070e1a294418f817b00ae1c2c52785ad0b520e341c587330136276404488ad09f20b6c087810d003a032405d8a3b110a008401189a91436029c0c4818f1372012c1f2823507320e7c0ae845b203d029e1c5838703a902262d4838d070e046c40180570e0e1c2c3868a4f0dfa16b41c6838b014e29042768089110a02ec1e5802913520b645588afd0d2e04cc0b040898e0e1c2c3868a4f014e290404d89d901e6022416c80f713510226383870d013627640538a410f1a05ec38487070e1a294418f86fd100603cc1b787dd01ee0e341c385a9023e025c383870b0e1a293c276884b0dfa0e0401a8089000e3e5c11782970c6a1a52044c7070e161c3452784ed0e1229442a6817b00ae1bf42d6859b023a263c2b583430b26271422d845702ba28cc7d2808907e60f54227411d8e1a1c1c2cd838d01e201fc19a833d14222714042906281ef0e341c385a9023e0074383870b0e1a293c27687dd0e461c24528854d02f61bf40178a1b08be164c055856b00da41844c740f38e1a1c1c4258387070208e411a8231135226e44e2818f03b23e5c14940a78e0e1c343c6870914a20c7c0bd870b149e1bf407980ef01ea263c03f82d1067e0dbc383870d0ea605ec02b870b149e16b42d4838d07160e1c08f80a7110a02dc1e5806d15fa2ac4099815e814f1c34383884b046a08c44dc89c503b2001a04dc78d0ea61ccc38487070e1a294418f817b00ae1c2c52786fd0b5a0e341c582d5014e22b407b858709da13d45208a1b00b203cc07a898f00fe0cfc1b7816700da02dc442825f0e1a1c1c2d4838706c208e404d89a902ce00bc4c780f30239097e383870d0e16293c07b84f5143613b452085870e66029c45682d50f1a1d4c3848a51063e05ec02b86fd151e03cc07a898f00fe0cfc1b781670472027c4d4802f14c903de383870d0e16293c39980a7115a0b543848a510c72200c391817b10961bf42d4838d070e1a5434c80f701aa047c08d8a3b003a08bc003825f0796221422984510159114e02b870d0e0e116c22f815d14360e7c7d244518e1a1c1c11a8231137207644e243cb805200ac2ee425f871a0e1c383870d0e16293c39980a7115a16a407b811b05aa1c2452886390dfa200c34a878d0ea60c7c0bd80570b5a0e2c0998161148203cc07a898f00fe0cfc0af836f00da026c12f41618fba1d4c38487070e1a29442a6817b00ae1c2c52786fd0b5a0e341c5866f00fe03c44c7856b0b260584036809d04bf02dc442422f8e0e1c2c386825f149d03de383870b0e1a293c16a870914a218e437e88030d2a1a6439980a7115a09d42d4838d070e03dc08d8b05045e097e07780ed148219bc03f422f8e121c2c32f838d070e16a408f801d0cce1f743d087070e1a29442a6817b1096293c37e859b000e08bc1cc85bf09522be4119839f14361774014888508be164c1e584bb0762137c52042338e0e1c34425815d075601340158884845f015c4f28fa50b8216e40ae82330bce2c0207bc0571519029e16a817b09f2031c08640578e121c1c3868a510e16293c0238783115a05f427c82db00ae276405389970efd029e38487070e1a29443858a4f00ae276431c80f7131e1e0c45682db09f2011c37e838706f2036406d807f014e0b14333869510061c4c3a481cb132e248a0e5c17d0a9a031c1e340a78e1a1c1c3c188ad01ee263c06e8a4101b2015c4ec80a7109616a42d1859b071a0e0402d84e30182001c01d81cb018e2b740a68abe80af1c1c386884b0f0622b402b80a700b608bc7cf9013017a030412f8b2b0f1e01fa117c0570e0e1c3407b898f0f0622b4425822f007a001c05e825f16422cba117c0a700ae016c383870d01ee263c3c188ad0e122944425870b149e16a42d1838d070218dc51d84af0182001c7ca803f028a248c5a2822f0242048c5088a4704ba120403f8881148108be5a8868d16b906e65848b0480b71c2c38382b708a5015e1c38381052e029c386870700ae16b411785a90f4a) (ReplayFast.packedGroup 6 0x29442a6831f02c21c2c52784f905b607c406389d90136022402b86fd0b5a16a42d1859b070e0e043a78719104a0e6c31a84b5052e07d40ae839f0852286c2ef80810da60974350811c83eb1c24383870d14a2153418f801d067a28ec0b08059115a1c2c52784f905b607c42d485a3073618d425780c713b20e1c1c0829701820a7425a85c300ae07d411983ff20ca2aca0fac7070e1a007419e8a3b02c2026c02b81f487371d2438988030e0e1c3402c88ad0e16293c27c82db0dfa28ba0facb49080a2a4a0f8c17b03e9058604480d90e1a1c1c2d4859b071a0e1c1bc8171131e04840918a11148e05840f8433d8136022406c87090e0e1c34528831f0a9a1c2c52786fd0b52168c2cd838d070e0de431b84f1067a05c44c78123148e14dc29986a108ea1b4441087150f9e128406481f0867b1c1c385870d149e1c24528808901b20c7c2a685a9071a0e1c0f884f102f60b6c06481f5822221cc09f409b8112036402b870d0e121c1c2cd838d070e0de40b8898f0136291c09185671526016445680db00fe07d406389d9067a2d8435e86b904ba413219ec7090e0e1c34528838106f21a843538a110503097418641f58e0e1c2c3868a4f05b613e43848a51063e15340bd80570dfa16b41c6838b027e1d2438987330fba04442c9801d0146286202cc08901b2016204dc08901b21c1c38685a9071a0e1c04d81f1823622b204dc09b0e0e1c341bc859b011203641c68171131e1c242d485a301ba036c520807f03ea07c451d84810a6a138c33e86ba83eb1c1c386809b02c228ec0f8c0c915b9026e383870d1096026c12f41618e0e1c341bc859b011203641c68171131e1c24528884b0e16293c37e85a90b4613e416d80dd01b6290403f848109c614d4333867d0d4216dc0b086350c7212ac4ec85c304ba21a20b0c31f0a9a1b44843869481371c1c38683790b36022406c838d02e2263c0908a110702026c186852f018503ce2dc842c8137036438687070b520e341c3826700fe046c06d88ac81131c24383870d14a215340448713070e026c37e870b149e207407985df078a27641c0831f0daa18d414e40f381e6015c3868707109616b42d1842902c2011400387090e0e1c3452880890e261d2402b8a8f01360e1c1c0871b017a22b414981cb13b105860b087070e1a015c1c0838b0136084c4dc85a30b5a03cc214884b071a012c0f68885162602dc022800703c6079405e822120d22d8a0b0c7070e1a026c0448713103a1c24528831f0a9a1c2c52786fd078a1b544ec8635158103ce04d80570e1a1c1c1c5838102ba03cc10989b90bce014455940f381360224389881d0e121c1c3868a510a9a1c2c52786fd070e0e042ef88a1078a0a744ec409b813616f40799064823b284429b81f481e71c34383870914a21c2c527831f01121c4c40e854d0dfa026c2ef86d50c6e28ec31a80f30b52168c1cf84b4813703cc04487130f9a1c24383870d14a2153402b884b0e16293c2d685a3013610b42148399073e28ec31b84f109460324456816104bd026e079809b01121c4c2d485a302ba04740f88281046612b405f8ad902662c3a140c1f101121c4c04d80f3023a0574383870d00ae212c2d485a307160e1c1c08379151e2a8c5598401095a2aa405f825f808a001a0f8c0890e26026c079811d02ba015c38687070e122944425870b149e16a42d18387070207c431a863913b212bc14b8631018208cc55986c50bce001c55e81db0d7508ce02b870d0e0e212c2d6838d07160134117c88520e202da0f8c09b01e60224389811d074620743a487090e0e1c34528831f0a9a1c2c52786fd0da208bc11988ad09f207c2117c6a10e121c1c3868a51063e15340bd805707020de40a08ab71f3e0c3432e8a9e83e31c1c386815d0dfa03cc1d1809b003a05ec02b870b149e01341198885115a260416d810f13521ce438c880b0baa1a6208ec15d103a1c24383870d14a20c7c2a6884b0e16293c37e8a3b0c6e13c436a81f1023a170c1d741f18f9a1d242a6817b078e101c251411d80ae1c34383884b07160e1c1c08379019222b40b0802b000e2214022804d1552100455140f381121c4c40e87cd0e121c1c3868a51063e153402b884b0e16293c37e85ad0b46286c27a80f3147618dc36a85df01ee10b40ae839b0bce2f14251865f031e047207bc5c3075903ce0c480890e2620743bd87090e0e1c34528831f0a9a212c3858a4f0dfa03cc08e80f713b218e416a80c70da20a044568161000e094c35087090e0e1c3452885a30b360e041bc830d14221a9c52380450a6d05861c683870b521c6c08d411d80ae1c34383870b149e177452f8ab081ef06240448713103a1d8438487070e1a294418f854d0dfa0e041bc818f137203dc08e86351f3e1b44350804102bf0c340f2411d8e1a1c1c42585a90b460e1c1c08297095e030483840f78e121c1c3868a51063e015c2d6838d071602dc442804b046a07c2079c18901121c4c3bd87090e0e1c34528831f0e16293c07989d901ee18d438587070b52168c1c3838115b20a5c25781b909b20ae434340f7813616b41c5838d00ae1c1c386870914a215340bd80890e261d241e3870b149e0c7c3bd818901e627640538885016e03dc0c785dd15f903de38487070e1a294418f80890e2620742a686fd0daa177c04d817b00ae)) (q (ReplayFast.packedGroup 6 0x118411e87090e0e1c2c52984f902f6201440588070fca1c9439c80ad022201340648a31073e28fa229c7090e0e1c2c52983c9115e13e41ea801d063a05ec31a80570dfa16a42cd8afd17d21a640648805101628fc40387e5073e1f7c39c8a31021e11642a580d90972138452143c987aa007418e817b011218d438487070e16294c02b86fd005600bc44389ab047a11842ec8be917a60cf45fa86930c3e201432d8807073e1c94518804d01590cf638487070b52166c33384bf09be290a0c5c7090e0e24a404486350e16294c02b86fd071a16a41c3827505aa279432f8399031622bc08f801d073628741cf88a106790e6e22e85d709ea199219ec08913ca0e341c385a9023e1c24385865f0e0e24a41cf802b005e28c444389f3009a0f24035809a83171c2c384870714a6015c06385d315f902263848707109a1c2c1c685a9070e0de42d985c10b72114c240818b137627d406080bf0906046c34088af058a02220c5c7070e12120432c89dd0b8216fc1c685a307020cf40a2818a867b1c24383870b14a616b42d4838b070e07541f289ab0bba128a0c5c33d0b8207a42dc85bf0b5a168c1cd8423007e018c38487071252120432c89dd0e16294c02b84a9143a175c5b88afd0316031c4d58029115d12a62e087090e0e1c2c5298057005a12044d586590bb22774251c18b16e10e6e0f487090e0e1c2c52980571462264c03585e517de175c2ec8a1d005a26aa19ec5bf0e121c1c1c685a307020cf41cd8149137628c404d8051125112062298381070e1704384870b0cbe0a4c06085b90b7e1c1c529884d00ae16b42d489f5000e26ec24083df143a175c5b88bef03da00f455844818b66114c3848707109a0e041c385c10e16197c14980c1091612342dc85bf071a16a42d1859b00b2135c01f81b702362c744ca8537115e036c35d825d13ed114e2df87090e0e1c2c52980570b5a16a42d184ad147e101c2eb85d9143a26ac1ef83e5005e00b400e88af110e08f402b84610e121c1c3858a5305b613c41c685a3070201640238fcb08a303240a28928880f2bf45de849717d1022604489f6804b26ac0128a1c846f15341e382370da90fce26b810081371c34384809b02b90f2e02b87090e0e178c0258928877f0e4c1ea83aa873716b42d1899f08590c762df831c81131c2438389a30112290a11bc82503d71f943a741d98c3e16da0b0c3d5006d022606f8b3080b30e4c1c0837901120f2c1868f9f0c4a168c1c0838d028e18d402b870d0e161c2438386fd07360584301815d08b2179c0ec8ab316ea249c49488dd00b207ac2a4823710b20efc36a43cb872618840b086210d4218d41c9839b00ae057422c85a307020e340a3870d0e161c2438386fd0c06179c0ec8ab3124e24a446e80590a921b3411b8859077f207438987ef0c3617642eb88d31302241a0b0c5ad0b460e6c4cf842d01e716fc2db40898b460e041c6814702c21c1c07980890796187c0f383bf07e6029e05389211206049c46643bf8726166c1c6837902e2418404583bf01f2001a1f9cb5d0b8e2d42053c0a712d6048c50643cb82c20e4c0f2839b8b6e0cf61c583810b8216e410940f38e121c1c31086ba811305842d685a30b3614d431181e501120cf42df80f2867b168c2cd85350c4608ce1c985b6845f2ac45a8813315f902261c987fd011107d61cf842c82c301040b041f18e121c1c35e416182c201142d6838b071a02dc2d18381028e1c1c4cf842902ba179c0ec8ab300b221620eccb55156604cc580416183b240ba0a0c3d50069047602b870b0e0e28542ec899c814f0494090898881130e2c1c088a104250166026804f11b9015e38687070b460e341c0805700b2051c491408187aa00ca02cc0570e0e1c342d6838d07160e1c1c083790112036402c80bb200a2214456808102ba0134532810b1519026e30185e715650206383870b0e1a293c1c5837907020e1c04480d900b2401445685ad071a015c05d888501361c245288081014e18dc31c8a3b13b2412c50d89710046299402589e91371029e04087070e1a0e2c1bc8381070e022406c8059200a22b4542810b160902062d680570136168c21284290b76177c383870b0e1a293c1c5837907020e1c04480d900b2401445682db09f20e3405d88850e12294418f854d02f61bf42d4859b0c6a0c7436a881d0e261f7440186950cce138c52084c3098a2ab453e80a30b25016604d808901b21c24383870d14a20c7c2a6805710961c2c52786fd0b5a16a42d1859b003a0cf451d8059115a13e416d80a70c6a02040ae904b085210942ef84a90daa207438988030d2a199c2718a410986131c1de8bce8103029c0bd87090e0e1c34528854d063e007419e8a3b02c202040a08059115a1c2c52784f905b607c406389d90112036402b884b0b5a0e341c58381009a014444289b9016e04741098041031e001c424866a823b0ffc45080a782f61c24383870d14a2153418f801d067a28ec0b0808102820164456870b149e13e416d81f1018e27642d485a3070e0e0425782970182029c119815c814f1c24383870d14a2153418f801d067a28ec0b08059115a1c2c52784f905b607c42d485a3095e031c4ec838707020a5c06084b5053a05ec040814100ae212c2d6838d07160e7c053822e81031c1c386801d067a28ec02c88ad0e12) (ReplayFast.packedGroup 6 0x11c04c8a1d071a0e1c2d4811f115e025c013870b14a6015c2d189971252032451f84b502b2016204cc7070e120e341c385a9023e22bc013870b14a6015c011815b150a0cf453440258e0e1c241c683870b52047c4578189004e015c2d1838102920f2c49480c9018e28fc4ee84b50132012c02689bb1462063c1cf802481330e6438487070e16294c02b838706f229940ad8021143a26ac1cf9007013500a62d680290b520f8c1e187070e1216b41c5838d005202e4443870b14a6015c50e85d7159a29fc04c8ab087972a345348099157d0f0e4cb85ad07160e3401480b90e121c1c2d483cb07920f841e18a1c87971c1c2d6870d0b36113c30743c9882e05d601f806482b713e4230823d02fe175c01180ad079e1cac3cb87a8827b0e3483040298e121c1c3858a5300ae0e342d685a90b460e0400e80290bae176450e89ab04760f7c017802d115e221c0be82db09f211841e480ad1f961ca439587270fca1e5c3fa87930fce1cdc087813d028a056601387090e0e0e1c1c089290192031c51f89dd073e0a740c7806a827b1c24383859b06f20e3406c8175132a1bf42d18381151205240ac815b12520dbc09e859287931c1c38480570e16294c01485d7143a17644d5802d110e00bc45785ad0b520f7c11d801d071a168c1c0804707920f2c0a489290096031c4dd818f13b90f2e023805708c21c24383870b14a622bc27c82db02fa009c37e81110e721f943fb861720de24a41e5804d137628c40c7839f13ba28fc31d8b048793011c02b87070e121c2c52980290bae28742ec89ab005e22bc1c58387039a0f24203c0270e121c1c3858a53070e0e040dc8b05053a2b8402d89dd04f62ba21e4c0270e121c1c1c685a3070e0e040a4829d073724a406389dc81e303242a38800805300a411d80570e121c1c37e838d0b5a16a42cd838b07be03c430c846108aa11644438a35146202dc20b844e81e300a40138bf10476007438487070e16294c1c383810fe61fe43fa87970ebe03c4457802f13560b640dd818904ff2bf414e827f13b903c639b880914ba2f4c38487070e16294c37e85a90b360b6c27c8697021e199c26380d901e108ee02b87090e0e08ec11e89ab005a221a014c01d004e1c24383870b14a6015c37e8a1d08ba13d41cd88af17e22bf419e83cf0f4e1f943fb86191f2208f44d58029110d0cf601387090e0e16a42d18399093e0cf21cdc7090e0e1c2c52986fd05b6287427a801d073603640be810f00ae117439d87970fce0e342cd83790792164c20381731329101e566815516a10f2602b87090e0e287422e801d0e16294c27a80d902fa0b6c087873b0f2e1ea41e783990dfa1ce43f2880b0d32009c2d485a309360cf21cdc7090e0e166c1bc838d02ea26545668b27029a2d4219ec4b5147d0c763f28728836f08f423080a8831705d40ad899481e3139c52140898e0e1c24457884d071a16a42d18381028a24a40648a3f095a02fc26b8007036e0402013c38d0b460e040a2802680b324444d540278e0e1c243858a53109a015c1c685ad0b520e2c1c3802701e2047c1f288af143a279c2eb83c3110e2bf40448a7f00b202e4085803b164e02fc00340f1804e1c1c384818b13ba24a40bd86350e16294c42680570dfa16b42d485a3070e0de400e80f105b613e418e85d70bb228744d583df005a01644438047047a11847e580ad01921c843948727147e20ac3f287f5095a1da440587370d2a043c33380d9067a001c0db899501ba036c52189f71f1e0b240d08a35033a271c0388343042d0cf61c3838100020304031818f05250c7638487070e16294c07884f905b60074013892902f618d442686fd071a166c1bc8afd01121a64064880b147e1f9439c810f01b20c7419e8007090a05c45a88a4d0246265219ec7090e0e06dc01d8995136e2d4218ec7090e0e0b46117892881e3007401387090e0e24a40bd86350e16294c02b86fd071a16b42d48387115e046c07883df005600bc02c88871356011c11e84610bb20b6405680890e52135c3f28a43101623ba078c7070e12009c3858a5300ae28742eb8afd00322ef2044c7090e0e16a42d184ad080e28fa013c7070e12062c4ee892902f618d43858a5300ae1bf41c685a9070e0e6418e8089143a11742eb84f515fa2fa4013801d07360f3c1af836905a20b6416d879f0f4e1e8c4fb89ab115e20ac3f288070052046c3a8880b0e4a221c06c80f501e21a440568a43132a04cc25d8162804f015c38487070e16294c2eb8be9071a16b42d485a30b360e2c1c3811f14fe22bc01380231356221c5f180bb1326105c5ef853316a214745264089863a0e64383870903162774494817b0c6a1c2c52980570dfa0e342d685a90b46166c1c3833d023e0f8c457805905b613e402380891462264c22c854b17c626ac2ec8be90d32200c402881f100e1edc3ef84090b262d441f385150a662932044c31d01121c2c38487070b46166c1cf8417147e196c064862115f22c3457a85310a36293219ec7090e0e1c2c529833d05b20b6c4d5802f115d0cf61ea801d063a18d438487070e16294c02b86fd0b52166c1e488af09f2114c2ec89ab005a221c11e846109021a5433384df1486128c518839f147e032457c833d15e1128e0bd854b009a02b439587270f2e1fd43f387370b261314087448180ae)))) (q (q (q (ReplayFast.packedGroup 6 0x123e1cb848e87ef0e541fb411f830a047a08cc1850231046e0c2811a87f70e541fd461b8e121b9230cc70b0d3d179e385869c8bcb1c2c34d4173830205ca2eec7070df5175638486e28ab31c24370452f8e121b7a255c03d095505260c281488a2b01141fe44f5900e1d6a278c36f0b2640d43ca44ed8f160dba263c36f0f2e1e52262c44d0e2112ee01d80af00cd12e620b8212871b0e342d48387023e041202dc04100b512ae10481e4895308840d444a38082025224ec2f11f55063613d818c89373e4c24d8b890b922e4a24dc5d10b962f4a240c7090e0e3ef222ec7ed1029116622c8bdb1699116628f851b16911156385870700ae292c2ec89a6879f168c2cd853680ff0f3c1e6870900fe0f3c35289ee88a71c343848057148a1a94503445197de10045de440983ae17fa203c52107dd0a9e1538b1511560a945c242a791560a8c1538b1887c32e545fe82a317590f3e384807f13be1a8c4f043cd8d521a9c01243cb8e1205744fe86a313f501d61e1886300ea21aa1e1c07100e624e21d6ca251442178c4d9439b82f6032416b8110867b008c11a804b1f950b6632286530b6d0b4612480b684ff11ac2a885b084771c1430c422f88e202da0ddc6570ab21b820dcc70905d2193434d418b8c5603042474159863e1b4a0a4c0f505c2009a0a2c4fd0af211942d8410b8b262f040b340bb82fe01342a58142810b05ec18d804b028500a616d84f90b2629e408640278a02046a012c381070e168c2d4838d0e0e1c244268027004a00a40208145115e12d40858085147e052449480d5017627720a2c145010b009402087090e0e21340428006828b00a401387090e0e0e342d485a3070212d4085814902b1042e3848707004a00ec42689971252001c01480270e121c1c42685a90b460e1c1c084b5147e021406a80c913ba22bc05dcf97052d02163848707004e16a401485a3096a28fc3858a53070e0e045828aed0c7612544ee902b15f100a6012806d0e121c1c3858a5300ae0e342d685a90b460e040148085147e13c405d85d70bb228744d583e3005a00bc00e823b110e22bc0bf846101560b6c39387f50e6e114408840bb95fa1c1c3848085147e1c2c529802717e218ec4ee810b109a0e1c1c08499052e27245f44085828a021457e802717e21c2438385a90b460e1c1c084af018202ea0a2c10b0052009403680270e121c1c3858a53109a015c2d685a90b46175c2ec8a1d13560f8c1cf802d003a08ec5188007110e11640bf80ab0e561e5c3f384af090612145218a4d0a7e415204dc3a9075a16ec2144029804a1c24383870b14a6213402b838d0b460e040148a1d0bae026c7ca814705a1026e0a280570e121c1c3858a53005228742eb8027109a16a42d180c1013612bc07b414580ae1c24383870b14a600a450e85d7109a062c08585c3000e015c38487070e16294c50e85d7004a21341c3838106f20514834830d172608841de85b7035203ec826414596a2042c5d480250e121c1c50b82f917f22e945c9805b8442079a014c7090e0e1c2c529805707aa00a42ec89ab0372009c3848707071a16a42d183870702047c02d8145052e0e6c45741b98e0e1c243858a5300ae00a42ec89ab07aa009c426838d0b52168c1c08085000203047cb84af00b605144578159947e032449440858e0e1c24012884d20e100a61ea87090e0e0e2c1c38029135602140e9410b80820092042ca7f004e2fc401287090e0e21341c685a9070e0e0457e811f115e042c593808501770a5c5d4827d13b9021605e82b5000e03fc04281a8805300a42e18025004e1c24383870b14a6213402b838d0b5a168c1c58387070206ac0cc819702b222bc48888870176017c7ca83af205641420acc38d0b520e1c08f40298e121c1c3858a5300ae0e2c1c381d51356176404d402582b2009401480270e121c1c3858a5300ae16a42d1838b070e0e0414e809b13ba17644d581d5039a0f540178407096a22bc0678a3e8317009c5f88b710e121c1c1c38381052a2ea40adc27b13b9056601287090e0e1c2c5298057143a175c04dc02717e22dc43848707070e0e0413f40898b7a3eb202cc2d90375009601480270e121c1c3858a53109a015c1c685ad0b52168c1c583870702009444380b9016e016450e85d717e2026c2e180f7075612bc02a805f000e40ac0cd4059804e1c24383870b14a6015c1ea802d013624fc4d540258052009c38487070e16294c02b838d0b52168c1c0802500b20524494808907aa12d404d8a3f17e22c1455b80d50bb2012c4ee89ab031e26ea044c7090e0e0e042d1838d004a01640a4892900ae1c2c5298a1d0bae08ba02cc01d00ae118411e817f00520ec438487070e16294c02380ad0e561c9c3cb87f50fce1ea439b8059143a175c27a83cc80b3007401480270e121c1c3858a5300ae1bf41c685a90b46166c1bc83d5096a28fc278805901362b4c5f88bc50bb212744d58593005e22bc04482db0316043a04dc7090e0e1c2c52980270b52168c25a8a3f00b20e1c1c08499067a18ec5dc8bbd13ba1a3414b8bc90c623e6a02ccb0515da06e424a809915f1009601487090e0e0e342d48387023e22bc012805914d200844d5805b804e2c1438487070e16294c2d485a307160e1c1c081b903a6016c14b89dd0c7628fc25780998c523e6a02cc7090e0e) (ReplayFast.packedGroup 6 0x17042e189a7011216b42d1842913de05742cd85370e1a1c2c38489e70d4628a42e98a2c93ef051c2e085c30b46166c4d38537011216b4214870d0e0e18440c881d713ea04744f349f59f26235e4f68bf8828f27bc2d1859b134e14dc1c08147011216b4214870d0e0e18441c5838706f2084c4fa83ad13ee2dfc5b08abd03da089c46b8173024624ba4fbc08907020e2c109815d0e1214843518b37136a07b454943ad8e1a1c241d649f581120e041c5821313de168c2cd89a70a6e051c2d684290e1a1c1c3088ab316aa300429089b31216012c11380b710f527be04489ef080a26ec5f749ef93de2ac24ddc0891f2626ea4f7c5cb1f262a6a4f6c5cb1741279e044870917de2fc45de8b510d8a10042908a2493cb0ad407f49e38a3a11f202bc9a7011216b42d183a10845009602b85e1004927864b0894f01be225a4eec6a312d5276602281e4939f01140f349c7807e105c1fc49c58402065a4ddc5cb172926e633386ea936f189c271499b838200da2ffc4b708fd07c60e08196811307c40448b710bfe16ec832842100262ac22ffc1f1177a022400d8b7083e317fc25589a7135211540f88089133604745c080131579266e044838b070e3e4c0e645ff934e26a422a81f1205e1c3438587090e0e0e041bc81d703ba17fc2d98683061a099c7f9849a88ab126c04c85a30b3614ca229c5cb17190f362dc85b6823b114c08e83cd08a9114e386870b0e12114c1e686a3141e284c2ec899a88a71c2422989ad0bb226943528998935b1c2c3848a490d4a28224d5c5a90b36030405e84e29353171c2e58f93173920be4178616934f419c220849a88130e542db41f1a05e1c3438487070d7207c42d98408901f203c23c49a38412408a4cfc0c1091d26761c38007006e03be0778026932716f42db498fa0fa19924c0c3ff09221cba3fac39900361fd21f4c42f07d120be3f8882e92e307040d2493f807e106c1fc4929925229fc0d88a72925306bc0da8b92924f0b8c2f34923816e02d412680369243153c29b491186ae05ca483c02f05d6047a481cac9159616c23afc2150ebd23be1a882c491bb2c9c592838e91a741f482148cd9aca002c62248af837e0aac0d348ad865208fc1c748ab84ea22023f3c6c10d76154c3f348a1955a2aac1c74885969a2d2c1c748818546095a439c5a50b5e060c0c3842300c921ae26f810090d312546cf4815880a100466b479b880212543a2c8150f361ebc1f5842f0e8a1c423c5c62f05161e2a42cc5070235213616f81989097119c1dd4843a03a1ba2415c28f04dd207e25b87108fbf173c3ef4291852227ca168c46d05a1207622683bb08de184a40ac39d07820ef43a2c4b70e89203e1e084b7077920261ff83ae900f03041394805801e315237ac2df0dea0b12401c5cd0ff7171c75747f58fea003c0058d7e8feb316400c8c268fe718b4246848b099614923f7c43d0f411fb636086b9064e186a3f3c32d0c351f9606082708fc3171c76242cb87aa0ef2163c2cb06e60b1a295c5c71d051496292852b0b611f7e2e685c71df91f7600b8d928fb7173c3ecc5c71ddd1f56316848e8e8b11ec3e287c10f5e1e641f5874507391f3e1f787cd9fbe11f23dfc49908f51d4628e87508f733f7c1f747b7854a1e4a3d4c3af092211f23d3c3c107391e961ea903e8f470b6c27847a187a20eea3cfc6e506dd1e5e37287868f2b006c0068c648f2709ec12b4791838206523c7c68d0c811e3636185ea8f170c04138478985be0b123c1c6210d821afc37a86db071d1dfe13e82568ef71abc2db4779837e0b12379c6f30c1d1dae10e81bd03491da620f83ae8ecf1b8c12b4763987e003c6f6476188ce093c30e475f853e06a23adc4b70eab10bc38847538a3a0eec1de842f096e1d461f78fdf0e4d1d3e22683ba8e93126413e897c8e8b0f0421783ba8e8718bc05e82b504e51d061c8862101e51cee1c9872a8e731f8c418472f8b860eba395c6210ff91ca612d86e30f691c9e28e847e8e37185c19ec7f10cdd08de2a8853482fb117c19e409b8722026a014c17d005105ee0bd82368e330c5c4d6471582f63f3a078c4f301e11c4e1c8906c873713cc1cd41598e0205621e2c70307890f1e0bd83c68dfb0b947fc46ed85be40ca34cc7030d3104fe0bd813e828705ec0a146eb8dfe1baa374c6ff0dd91b3e37f86e88d2b1c0c34a417f8e021b3a056c17f015902a60bf80a8822305f4088410d82fa0432087c17d021d1b4638086d08dab1c0436a46cd8e021b32369c7010da5185e38286168df71e5c3b346e58fca1d52371c7890ef11b863c487448dbf1e24397469f8fb21d0a34ec7f50f7d1a6e3fa87b88d2f1fd43b546938fea1d8a348c8070fa91a1e3f687408cfb203c3fd45938fce164a337c7e10b2519ae3ef85928ccb1f742c9465d8fb6164a1b7c79306dd196e3c8836e82f30e447ca416382f2058a0b2c17902c902ae0bf80aa82cf05e40b341bb8e1206ea168c18705a108be0c3822e83170e5c0c54027830a009a0dbc17f036d1966382908e8ca7140c4f146458302418a235c46b209518ee1728ffa816b061c05a40b9830e02e21d5c391075502de0c380b6828f060c0a343f9872a0fe20b8c18102e10ea61c883a8875f0e441d7448b872e122a244c39709110e9e1c883a6877b0e4c1de43bb87260eea246c3970919)) (q (ReplayFast.packedGroup 6 0xd441a489ce94331af436086210c35285e2e1804513ca066c0cb81e5064227b250ac32703c928462bf8a0f86aa17724f3c0450857279c2154a0d8c1e091630a82450c3927de2b8837b09fa13ec07b4145828a15e407b84fb06f5279e2e1872f07f60eac28185730a9e11941bd49d78856145413fc3bb0e2215c413f49c5840227144eb89e703351f3e28d87ce93eb263c36849ef842a078a4f5c1e503c6065c0cd89e5064227aa4f3c32113cd27b64ec81e313d70d2c4f3c241053527960cd82e5032d276e0e4819893af08044e282e50335275627d84e6938307044e049d38aae0dea4e0c197065206624dfc4dd020510ae02283f8884f10ac2d08426897313fc30c4415882a12e24ddc2ed03a926b628d892693570104110892d925a016a4d4c4bf0ea10c8e0f3832303c5269e00080450916248424749a58432093c0d2499d8446078a13fc4fd04fd249e1f786739fbe11fa171c2e3124e186433983cc932f081c499c30303c924a60d2892903cd23a610488e89263104c1e9837a925b0694494c1e30692249616f88ac9207079c45681e28e3f1c7c03c48d78446235c540835302e5235e2c085830c2922b61238323053522ae1db844e8fe72c445358761830e06143b04783830206144f24761838200c23a4c18703020884046473d8c62122a389c57d02dd1c3637886808e17184430a876103491c2631782708e0f0d342bb81708dfb18bc13744bb807602bc25d80650cdb0cbc82d463d85c618622ffc2ed0c3116c681681f285ab0b5431c86948b5b15ec2d145a9812603f62be80fd06a605c22d1c3550cfe17722cdc4dd0e21027637287e3013a0592286c50d0c3114c632385b68a4b088c4d1449b807a078c1a581e4890315442ab848c88b301a40328249017111567df872d00f21d6c0744025804a22b2229c0250f05114601287f2879f0094292427f804a09fa0a2c02502890e3e012903a871700948294387804a1bf21bdc0250b610a6e012838e85330a6c1bd829883fb00940f181a5035207f416f838e804b269c01243818106261a04cc123120101fe4df89c10d4626f2015c1c1034d0096015802509360e4c38487070b46166c1e7838b000d009624d8393004a1c2438385a30b360e0404c80bf0a662e942db86bd0c420bc405e807f1f262e1203fc5a3017e166c299807f1f2616a42d184af0e122e445cc8b3b15ca147424c8fb31471026604c8ba51f262c521c0c453004a126c1c985b70c420f3c24085a90b46166c1c38381174a14cc82d84af052e114422a8f93172111561c38381052e01fc385851d167e2b745ac849904fa274a228c70b146e24744ea863d08a1114e24d839300fe009438587090b52168c2cd8387070212041e785b70c4214cc82d84af052e29244928a3d13b6035456e851d15f105761a386e88133126c1c9802502ba00ae04c8bf9013200aa228c0d516090f8614f84b70e910f3e01283cb8c5a16da1d6c8290dd105762db862d0c4e3e4c24d80d90b3616a42718711085e01fc5d28b3b172205745ce43a5921625bc09089fa84d709ac2db438d852e066a1c5c5330d7a07748174379916624c4092892c859309ec4eb42a7815e00ca0aec4c30ea1051e31782328133126c0a380991352126c0a380991265051e03f814717d2146c383870d0c1e10bc1f787b10f8e1dd4012849b072616dc7c98b9308fa12440ae8bf109322bf20aec70b0e12187c312865f17ea22ac5d441479376168c350859b0a62126c1c981470b9626a40ae86c5004a3e4c0ec8b9882bb1c343858709079d051e03f851b1f26172c5c8413d87de10bc2ff8710823b0a8412b408989ba0b0a041ca0b0242247a012c9a7004a01fe7c9845317bd015e26b848e80573e4c4f64025804a3e4c1d688d6804b051c01e89a70b5a168c0128ff70402020c0f24025874a015c3508147007a3e4c4d385b50b660224385870707160e1c1bc80830796001c012868100560b2403f82a7018211640ae81cd023a1142015c49b077a16cc383870b0d021c3430882270b6a051c01e8007027a3e4c2d1838707020de405e905b05860194082802b071900962da8147007a001c35083cb00ae020c1d28f93134e02241c3837908aa26ac161807f07c20a9c05f845902ba27ac012866d135911560a3803d0e0e1c3424d86a10796015c04183a50c22089c4d385a30702026422c815d20b6019404b8455011216b42d485a30b362b3c200890288ab1c343838611042a183c21783ef0f5a3efc03b43a580ae126c383870d0c1e16cc38585a90b4616fc1d2868101320edc25783a8874b015c0418f9307160e1c0e689330d420f2c08e4083828e00f438687070c22075c4cb806880af3e4c1c583870b5a269c2d180890846073402b83a50d42051c24d870d0e0e184438483cb0106075c02f811d02822d443898bef16e224a429086c51349020e2da8147007a126c1de870d0e0e18443078997133a020c03143cf9492174c52243cb934e0f3a0aec70902ba289435283ca828f051c1d6c5a30e0e1c242d986b9134e166c2998ba50d760bc4287870d0c220854307842f070e0de47c982270902115459d8ac702e60b0c39e8fbb1629051e4d380890b5a168c214870d0e16166c29b89ef028e2d546008bef0a42288c2e98a20828f27bc2d1859b134e14dc04485ad085227dc4fa83ad028e) (ReplayFast.packedGroup 6 0x146600e83e289931cac0e643638cd21baa06fc1810306231419c8739062a037c48e82db0306061c42b81770b5e0e2430e891b047a11847e68183071216bc30e85d31235037e18a87010302060c4628339030e215c39c80a50b560e140bb85af0712037c053861d0bce186448d86670c6a08f4367882d106641f426386d105a6151447380e18ca2245a06fc6c30b5616741c2837701be17742f286210d7d037e0c08183118a1ce405281850cee19d4476810501b61bc459940a58b3a06040c1837f0b4a0ddc0c286a10baa1bbc2ee83630ce219dc33a8105014a132417c873901be0484041883b123223b4070851881bf06040c281050b4a0dfc35085d5107e261c4a8897f01be14665948b170d8a09b4596864f0b6d13260c081850b4a0dfc35085d5030e05dc0c185af0712258c43b8a0b11f6229450289df0e02153418f84ef0ad60b3c19f861d140e08f423084f0814b1a842ce83770bba199c2d2837f0baa06040bb81850a26147c28c86951116026438080a50246225c4f0896109de19ac34884c8814b1c040c08185020a061c0bb81831176214c47588f901b60b3c19f84ef09922ca43eb87c90d9641dc276865d014a043a34ac18103061a521b1c6ef0b4a0dfc35085d50302060c56683630d2b049c09286a711950d8e350859d06ee17743338187030623fc1b18695112e048c429846108ae23f430388f48d2b222c27c82db0b4a0dfc35085d501321c0428c8513030e05dc0c185af07121f8c405861d0d2a1b242788ad90246214c11e88fc95b3061c0c0885f047a25921b1c5a506fe1a842ea8099111616741bb85dd0cce2b641b148ff8302060c4b3812311fd02660c0818301312b660c38183112e048c1a1885311be118430488fc912f061c0c0885f08c2115c4b2860712b9222e0c08183030a222c091889686c70d841af83630a32144c0c08177030616bc1c484f90fc6202c3fb861d0d2a1b1430b8965024623f2566c6a10b3a0ddc37785dd0cce16941bf85d5030e06040bb85af0712061430e8add15b2258c43b8a0b114a28245038701063e0b6c27c823d08c22b342fe9077098e054c0a78ae1836e04cc0864ad9830e06040bb82f305ee1ce40908985130e218c56c898295bb061c0bb8183030a23ec48f891d10ae225448d82f305ee2b6638082db09f208f423084c7159b20343fc86950d8a185a539c91d0242261244cc1210a9a261a39cc1810306061444c812111291bbe2d2837f0d4217540c38181030616bc1c480a709720bb443b84eb047a26ea275c18311f616941bf86a10baa282c2a6831f0302258c2b783470dfe05dc2d7838909d6131c41986ef0cce1ce44ddc61d140d1ce60bb8185114a061c43b85ab070a118427884f90bce2822275c18112c615bc1a38185114a061c43b86ff0b560e140bb82cf05b60b4c4ef8a09139a1e7c50384610bce2b1c333867914061bbc50284eb0e711e7e2d783890c39183e05587170cb513fe06d82cf0f3e059a25cc18103061aa4352838085db06040c186a3013302644b442e9830e060c1bf83891f8e084a132cb47152210145a940ef856e18ac3788fd30d0629cc27f8265201a09bc00280c1017a06a40d385b7043a0bb414d904f01de12e40c384e10e5616e44dd846f00660edc30742658c560adc3788a730d063f4c1748acd04ca1ae418385710972193c2db8395072e14cc0d485a5043a0a6a566c6f1056e18ac341864d09730adc31586f10d0612e47e94265856e18ac34184ff04da201c35d86c10e8619341328acc94e70c04539832d04d9290620b89c707f629041c783aa8f7f12fc3df4ad594ba356a569cad31b16125c7524ad3892a12646bf4acf85fe417c1384a2f958228ba566c57109c12b2e009801b081915f62be8170958f0ba43288618958b089c0f34ac1877a11943884abf829a038a55ec61f07992ae631386c094bf297c28f90148daf188436b86be8cc70a3c3128662956f09c416e827293e70bc40f249258692066c49289f29567125c23e40f7872203da3cbc47d1f921aaa0b2c33905fa1e5c0b24089870a06041bb818501fe02240804ab18446184a556c187030a00ca555c4c31f552aa625b8100954717442e68b9a953f17445cb4a9b8d8a190a549c5d1171d2a3e0c381850061110e0c381810886023a546c2230c3a184a544c22701190fce0c08185017e0fca542cb390ba22d0a53bcb8f0ba22f320b1c13f02c629dc3a34a7f835a1c72474c187083623a253ec31f0da129e62e78ab88d63106c01f86030d620fea539c62f06021aea536c2e505ba069a534c5b306520cb43024a658422066a52fc51f08fd297668f814d1ad5294e01b803109fa11c41bd4a51847a118411d44e985b613e40878fa901551396274859709c9293e16f905c94970b6c34a4a478a3e11f2522c50309f60ef2132c6890d06133430c420f8b6609940cd420b8416083c14d41bb865a06ea521c32b00c52906021844307f1212e1c983b7028a0eac2ab80f688df11bc425861c947f0eec38884fd07c928f622483f885770aec0d44a3b8abe416a51cc99b146f0b840d34a35807a28ce10081e4933700c4117899a945f0f941de435b86b6160c0b947918f220b740154a29843e0a6a50fc201143d288e233860b03c607e4101861c944317040ec4a1f83c6079424d89c4943b0804101842c9437))) (q (q (ReplayFast.packedGroup 6 0x15944b084f5014d0c660c0810b0b5e0e24382839a83eb060408581831176016444585ab070a13cc27784f712be25844ac84f5014e1e7c56c81f50bce186456386790c96250c4a780990632031c16983410e2907d60c0818710be060c45d85af0b4a011c02681f512b51bbe0c0818710be16bc1c486cb88c20e6a17dc0590302060c08588bb0a8605dc3f18593104a41dc17d439b8c3a259217dc0590302060c08588bb0a86222c05285ab070a0bec31a861885f706040c3885f030622ec1bf85a514fa25a430d864b0c9a257c4a182d30f91042e0c3818300b2048c429879f11fa11840c0810b014e1bfc17d8567111602942d5838502ee0dfc2d286e910621b242ea80990a821f8c27c88ff07361862364c37f0b4a28621cdc635105a41f441881770306150436887e3063213cc471865111ed042e0c18059024616bc1c4810b0c3a23f2085c2fb03060164091888b014a16ac1c28181030a042c1cd88ff099213d4475810501b62ccc37885e68737061c0c1812310a6237c0378461047a1c142b3888b02ee13e436487e30eda1fdc10b85cb0475042e17d8059030e060c091885308c21c142b3888b02ee183447a80710d920e6c47f84c909ea23ac47c80db09de042a1cdc4f907351b260c1883906fe16942a0853d120223dc348c2d90c350e6e0c3818310a6118411e87050b5605dc2d787e30cba164c3fb87bd0bfa08ec21b80ab0bae0ec400e83e311e10bee0c3818300b2048c429888b03020d841a38153029e0d0c19f80a711be23ac30484c911fa23fc230801f09d1020e1a38343014e18244de405980b216bc1c48083137505764ff860b1379037e2b7815c8107061402c88a501be282427c82db05f621140c188fb030e21dc0c0896302ee0dfc2d2823d08c20b5c04185d50c3618841cd8157062e1b244e6439b830a22940c388770302258c0a9814f06860cfc27489bd13be06de00e8021149e26620abc15708c208f4278836f026e04ec18e85db036e05340864157847a055a16bc23d09f20b6c18f82d702af055c0aa815106de0c742ed8ae085af0c7c2a68461047a13e416d84f10b26054c0a785fd036e04cc01440df85f601640c288a50306061c43b818112c602942d5869101be0b5c16782d31332277c4e6879f0992281c05384610ade17fc0c288a5030623ec0c0896302ee18d4328864d1406020c2a384f313e90bee02c85af07121c144dd40df80b21b3c34880df030a22940c188fb030e21dc0c08963014a16ac1c2817706de410c2ed907d0d962664010839b14060bec30c46cb80b21b3c34880df030e21dc052879f0d96118450346cf8302258c0c18347067e029c26489de8d23060c02c88fb0302258c1bf85a5062e0c7c4e6869101051b2e0c288a5030623ec0c089630b5605dc1b790430bb641f42ff82fb1406151c27980c909e2054408646758bb60c7427b845e85f718d432580830a9a1b4206fc18710ee08f43cf8a0680b302940c3818102ee060c39c80df02420c4c43180590b0e163c2c584f309de13e44bc897f130a0a1427a80a70c1e195c17d84c68caf16ac0c082d705a624ac4a486510bfd183e2d58385030220cc41386eb0cce179431a864b0cad13d62d583850cea179a142c18103060cd419d89510992029a02cc18101be04840c3886306261ce4052838502ee060c1bf82851256008411c82d70d9e029c30789830e0a1184365833512a213244c285d90dde3f2c05680c70e4a252481884f50d32016431a89568ddf0b5c11c80210302060c1bf8389008e012c09983790222084c39b81890eba0162365c2d7047200841b786cb063a1bba307c1870302218c0bb86070c1225cc049893908ae0f0c19b8a570c1d1b3e39c82d7030e060409088630472008418981770dfe0cec36584c706de04cc419831d015a162437442858302037c090818710c61ce4052817703060dfc2d286cf050a0d7c16782db05a625444c289490f3e260c23084c9014e19dc333867912fe15a437588310fc62264348c64d0c3519de2d583850bcd13262d583850cee179a142c0df0242060441f80a503060a1419b8335067624e44a880a7034218244c184c90d221f5e2ce838506ee1774161862f0d7d1a460c086f10cee26142e98bf6899306841c2837f0b4a0e242ea84c90c350a1606f8121030e0604431828505f708f4348428581be04843678181062602942d58177098e209c142894905f626142ff86350c9a226432bc6d1130d0bee06f812103020a144a48739030e218c0bb86cf06261c740d6879f130613b43c284c7104e0dfc2d282fb0c36195c3e48978850b05dc06f81210d9e0c4c38e81ad0e72031c14281108f93032400f811085f7037c1898121014a06040c18899130e056436886390bc618d44a483790c76094c17d445f8046117c3bec1110ddf04cc05646cf83021c14348c79f13050a1606f818102421ce40c3801f10c5037e39c8385030e06040bb818306fe16941c488c510ae0ce406f891f0c3618d4348864d0c96239c48b830f05a6033c2798a590d9623443cf891b047a1c740d6877d02220a1400e818903a91b2e010823914fe0442348c5a506fe060c06f891f0baa186c3108181118a0ce441d87390b5e0e2448e861d12361a4418788e70d9319542db46918306061c42b823d09f20b6c381863502ee131c40685d30d31) (ReplayFast.packedGroup 6 0x1e1406d80dd05fa21c443c86a10d521a9c2d185d5110d08ee04e818300b20b541328093030a228c453888d0672150c11d81f5862607d409f423b86fe16940c286a10d4e175445440a58356061c0c280210149056e04e807f00b22d4c16a826506fe16940c4815b0c362d5c35f8b5f0d8a0ba44da415b8312027403f805905aa09940ad86bf16be0ba44d989b50d4e26ba0c5c2230349056e02c837f0b4a17543a0801b168102960188a6e813b060c2d785a505aa10a40c380591f8a2cd400b8ada80ff060c02c82d504ca2d1c5a98385030e0dfc2d785a507120ddc03f86270c3e18ac31485d516be2d5c59e88850d8a146c51284291f8a2cd414a82c880ff060c02c82d5168e099404985ab070a0dfc2d785a507120ddc5ad807f0d422864310862f0c5a1abc2f28885031610a40ad80a5013a28942a1890e82b7159c2b5867307d902965ab81870306056c052823b1521056e1c2818706fe21f431c829710d902960c180a500922432052c0a516ad02765ab826514b6061c0bb81830b5e16940ad8a91085227f44878a2d10fe0ce4189868f013a1e1c17e415b967a2d5c1c2818703060dfc7e2803d166a0a540f38ac504f6183456189d100e221ba03fc18300b22d6c16a8265168e2d4c2d5859d070a061c1bf85af0b4a0e241bb85d516be177403f8b570bca1b141518a4d1462146c21488851f8a18c459a8b3d052a056a151c05916a61b1415186a90cd2284a151c05916a61b143348a4880ff16741bb85dd00b22d7c2d2837f0baa2d6c16a8b47070a0e243118625110a146c151805905aa09942d785a500fe1a94512818b085101fe02c818710ee173c2758b390462088c03f42a380b22cf45ad82d504ca0e142d785a506ee289c214803d03ce088c59c82c3054627c216ac9cf0a2a01642208223150909960c3818307fe099411dc06b1f8a0ba20c5c03d03ce088c11d40938316024c02c86f116b6171c5a7423b8b9e2ce20c5c6c90125042e08586a70d4a2622085c9dd12c5024e0c0805916be2d4c08586c516ae024c2f0859d0b5e16941bb818b05aa258c41e895b126e1a8c11d896a85ab16740c085af0b4a0ddc35386a5107e25bc49c898904771774306861f0b6e16fc28a84228317060402c8b5f16a6042c3628b57012617842ce85af0b4a0ddc10a823b0d4e1a9441f896f0316262211dc215030201645af8b5302161b145ab80930bc216742d785a506ee258c41e895b0d4625ac0c5c5dd0c3e16dc2df89cf0845042e0c0805916be16941bf85d50126042c52d859d070a0e241bb898712d2150c3548313132a177411d82d5066e0cd417a893d12aa2cf4306867f03161454442851b168d0b560c0818710ce118411e8185113a16ac0bb8fcd06de07ac09f80c9018e25ec4a68ac70ba6264211dc1850302227416782db12aa13244c84093871216bc0c085a506fe024c2ea805916be18744b289830d4e2632049c6c90126042c02c818106fe16940c282d50f3e226c420898d0476186a16ac6f1030216ac1c2837f0d861afc31786210bca2d5c17d860712ea18e414b89448127042c02c80930b5e0e2430e85a506fe06044c6861b1082061444d823b8476252c0638ada81271b0c35e842f00b206042d58385030e1bc45ad86bf0c5e188459e85e505aa2b0c0498609045a2ce43eb82a312a50b5602c8b57070a06041bf82d505f6182449d8639052e24d217dc38503020dfc4c58639052e252a16ac385030e06041bf807310ca18e414b885c83eb1d1c3c282fc8217060c0c080590216232c2d2837f0c36060c0c08837030a222411d82d9116e23040678ada821706040c188c5117601642d583850d861a9c5af86bd0de21afc5ad86210bca2d5c46480a58d1a2d3a02cc5ab070a061c0c0817703060dfc2d28185014a01640858127024a2224428879f118e1c1423081f505aa029c364833b0baa1ba4465882d1052150418a907d0cba1b4427c86350c32232216ac1f5030601640858127030e060409288510f3e231c2308705106e05dc1bf85a505f60b5452887f70fc6150429e88cb0d22230216ac0590216049c09282fb03ea060c0c3818110a21e7c4638461047a1c140c28889014a16ac1c2817706fe16941c483190cce1bc42ea8bff1196150418a85e30cca19ac3f1837920fa40c436886350c32232416d85d905aa0dbc45888b7066a063c31d88b9056e073218cc183030216ac1c285e70ba6232217dc1830302061444484ef09f2230c27a88c883eb060c02c810b024a049c0c0883706fe16940fa8315061e232c45b861b0477195429841f58216016409381250302060c2b280a70ac622fc30688b5066e06144448561118613d446482db030e21443cf88c708c208f40bb85d31f99042e0c381810b5e0e24085885f0d961e7c02c888b03ea23fc27c81770302060c08588bb0a860c6411d80a70aca1f8c3fb818710be25945288181021601640fa88ff0ba6259211dc5af071218740c0810b0632016444581f511fe13e40c188bb0a8605dc17d87e30fee259456c85d304750e6e83b85fd0ef90bee02c81f511fe0604085883d014a158428b856312c2257430389650c1a0d0417d89cf17c90bee37882fa868306041db844112b2175c5ee42fb8b5616741bf85a509be139c31680bf0d7e1a4424641f586320604085805903061bbc0fa82fb0ac2)) (q (ReplayFast.packedGroup 6 0x60c1bb8185108a258c4528877026a032408682f50e0613e404185b90dae15ac05383470ade055c503808513fe182c4de8abd0b6e08c403786250cb613fc34b82d5042e0674161408582ee05940c08963030e21dc0c288a5021a0bd438184f9019204d40c18059010616e442286d70ad6029c1a38157140e15bc04285df08ae01c405d8235136217cc1c0854d0fc6209436a40bb8cb613c438b813b0151020e0c288a5021a0bd427c8703019204d40c388770302258c0b281770106281c11e846102ae054c0a78343067e13a44de81b705a9020e0c0896302ca060c041810d05ea1c0c0648085026a061c43b80590bbe05dc0c18143098e02ec41389b100962ad403585f10702153436a4143830a229408682f509f21c0c0428135030e21dc0c0896302ca01642ef8177030608d411889b1137a050c2fa8609070227ec053854d0daa116c2b7898e821b16ac1c2861900b216e442284ea8193021409a818710ee0614452818112c6059402c85df02ee060c1b582cf05b60b4c16a82f5139a1324053856f021a193432883811406153427980c90daa05ec412804b009a1f8c4d883a508c217d4503410d830a229416d82f5059e0b542d5863c810b061445285ab0c6a021416782db05aa18f417a408580b20dfc2d286350396282c2ac8185114a21142d580850192280c25a84af0b760f2a042c18710ee05744d88235026a0614452816502ee04342c7858b09f2021417a81eb0d9e0dba086c18710ee05744d8804b046a061445281650b5606040c185af02fa27e4086858d0a96151c7e583a514060b5e00e8ff4821b061c43b8185114a05744d8804b046a18d409a818112c605942d58177010a20043a581eb004206b44cc810d0bfe053c17a870306dd072e16b82f50c6e280c31c89cd030a229416d81cb030e21dc0ae89b1009608d431a813502ca01642ef85ab070a0dfc2d2829d096a06241cf81f713f219d43b242d78c6a16ac1c28618839718d42d5838513f60c5c0c3887708b605744d8804b046a18d42d5838506fe169431c8637139a280c14e84b503120e64813415d8c6a061c43b85ab070a0dfc0a18381017608e44cc861905ea18e44f489cc8177050c1c0818710ee06044b1805905ae281c2fa89fb08b6013405d8717015201bc038815c8177061c43b805902860e0416b8a070bea27ec02685ef026a061445285ab070a0dfc2d2874d0176072c06489cd052e280c257863101390b5e380818710ee0614452818112c605942d5838502ee0b5c18bc61905e9050e09a818710ee0614452805906fe16942f985fb0ab217e450389fb009a152c18b874d02860c7c06389cc863f21141c2837f1fb20a5a18bc18710ee118411e80590bbe04e63f88616826b059402c836506ce0c6c09c8317026a0c7c4d889cd141617cc50385d9030e21dc2308185114a16ac7e584f309f2280c56382f48bb326c44e6818710ee061445283850712007401090031331175636a845b131d168e0c1818710ae23ec0b28059046a08f446c85f309ed15ae2ce837703b21772250c5f105d90cf6230833d0cb1028e0b2856b1116016436b86350bbe061c0c08177030620e442988bb0852159c05386ff0b46192c32688f711c614f427982d3019e2c2c290851f15e6128404987d120522a2c83b8665014604422d1c181030622ec1a3856701320bb42a085a30d9915ae02c86d70c6a05942ef81810306049409388370852029c3548565067615ac465831502fe168e1d6881a8ad706040c281831112192c32688c1116e14c60678b0a850706040c1816500b21b5c41d8429014e231419c87390c6a05dc17984b905f2192c326891711ce0b4c067904320360a0a27bc1810306246c090898289d7076433b44298b3a0ddc55e85dc85eb059417a8a08870305940c0818307010c662d5838506fe169406480c7052e12bc4e542fd8406078217dc12111cd0bd60c0818314e50b560b281810306277c4a7812311d50b2601f83fa85470f7c01942958bee1dea11dc6f11571059611d822302c909960c3818112e6220c03789c2847701642558a9103c2080c0098b3483eb18a426a848e83df11241fe41659672172c5a7415b847a185a09fc23d08c21c6a052c4f90f4502761cb85b6812700fc20d83fa80ff16bc2d283950722108a02cc0a5013a060c02c82d504ca061c1bf85a503d201ac548807f0096242c47980930d421a9c2ea890e8127024c04e818300b20b54132818703d201ac548807f0096242c2b388f316a607bc1bf85a516be059450c807103c21834484407f80b202740c382d504ca21d443d807f030e0dfc2d286a10d4e175443f407f8306016416a8265013a061c41a8b5303d201ac54881ed166a01fc1bf85a5027d029604e807f030601645a982d5168e0994049818702b62cd47e28a91014a2d7c35f86c30bd61fac3d983ed07d608ec42a88750022150c19c81f4847710bc0c3818100e22b0c0b1c041011d029602c809d05aa09945a3838506fe0e241bb80a5072e211c28d8884814b016416a826500fe02740ad8b35014a16941bf86a10baa058c4da89a1032216da0b1c07f00b22d4c36287fd16ad029602c8183030e3f145488011014904fe5af86bf0e56186a052c05903060b540c3809d04ca024c2ce837f0b4a08ec052885510ea21ec2a18313027e0ce42b3874702c6) (ReplayFast.packedGroup 6 0x183447d8165014e037c0aa8339075a1cc2054c1810306059404180a5013a23140c3885700de238403889130c1a029c37f80df02aa053447d8339030a22542d5838502ee037407082f5015213b438e8829035a1bac087866709e61794325891681c313e416d873481bb037c0c18083030223140c38857013a05940aa80a511f60ce40c28895107601641c281770712007401088d101ba0bd438182db09da1c74414903101c21ba408580a681bf060c0418181118a059405288fb0672061444a883b00b205dc1bf85a501bd02760528183010623ec0b28181118a0ce40c28895107601640bb837f0b4a027406fc6a105e6156431a85b90ad6029c37f828305ea13e416d871d2062037a04ec1830106061444a818710ae007c04e410b8d5e264c0ea40e1830a060c041889511a2037417a82db09f20dfc2d285590c6a037e52585c70d3103760c281830106225402c85ab0bfe1b5c326864b11ce14c448b409d814a042c0c1808311f606044628339030e215c02c85ab070a05dc055831d01be027417a85e5015206e436b88e714c20c3c1b7409d8306061c0418857021602ac18e80a511f606044628339030a225402c85ab0b3a0e140bb83770e060b6c274836f01b2036c06e8311061e23b448c88d911ce0b1427185f904c2027206fc183030e020c42b810b01561c84414831d11f606044628339030a22540b2866701be0bd427480db01ba054447689190dd619fc05340df814a060c04188fb0302231419c883b00b205dc05480df06de0c4418788d911ce17e405d86710b6d037e0c1808311f620ec0b2805903021c1437f8a6109ee029c35785ed0b6d02a60c281830106225416782d311da239c26480ba814b042c0c1808311f605940c088c50672061c42b80a50b0a038405480a701be04440558721021a20a44dc4111830a060c44a8187003e215a086c0a501c2060c04188fb07020c543808181118a0ce40c2889500b2177c2d5838502ee1c8c18e907d06de05fc16d86350bca0bd206fc08303060604462818710ae01c4489806f11c2059405480a7014a038408588fb00b2177c30580df105e13da054c1830302020c462818710ae02a4489810d00de1834470410d8106060c0548913070202942a28917030205942a483a50b0a23ec18a87010216231419c8185112a061c42b817709fe23b426482f505b6196c1b787170dca02ac0b3801d004603744828919076e194a054c18301060e040528545122e06040b28549074a161447d83150e02042c4628339030a22540c3885702ee01c427f88ed09920bd416d865b0e2e1a7405580a9003a008c023890508d6194c1f383b1086903861c081810306020c462818710ae23ec41d816500b216741bb86a10d4a1b1c06480a7122617740388abd02c62b42052c183010623ec1c083150e02042c0c088c50672061444a818710ae05940bb80e10d4a029c064891300e215b427f80a511da132417a40c98d4216741bb8181030605941c0808311f61a9405385dd0cce20ec02c85ab070a032455e861915b903860c1808311f60c54380810b0302231419c8185112a059402c85df0b560e140bb86d3103620944138829098e0b3c16d82d311da0bd447384c9014e15bc37587e30cce13cc07085e48217060c04188fb0302231419c8185112a061c42b883b02ca01642ef85ab02ee16442c6845b08c2115c1d284f7122617d42f8838111b603243698827098e0b3c16d88ed05c60bd2064c1650302060c35280858c0e029a041c16500b2177c0c080830e720484064810b010a0d7c17b828505ea13e409a83811132056441081ad021a0314088410d82ca020c0908181030e218c39c80c90216021419b8939066a04344a8413582ca020c39c81210192042c042828505ea13e40c081830676029c19b8939066a25440c38863062601642ef81770c1213dc230813506f217ec4b7804d0a9604dc3fb831d0f761f8c054840b086618344b94137830e0604431846102b504d6230804b03e61d9418e80ad021b00740108a4f1255042e0c3818102ca020c090886300b2060c382870109ee261c2f885f312de01ac0268a548193061c0c08165010604844318231047a24e427b8609030e06040b280830242218c11e84f700b2060c11a83790bea25bc02685f307021af408584ab157502160c0816501060484189873902ee060c1bf85a5010a161c2c584ef09e613e44bf897905ea13d432b80a7098e183c35084b90c961562042c18102ca020c090873900b2177c0c18085059e0b6c169895105ea252426480a701760e0444c84b902b2206c41480c90ad225fc33c867681931bac3338676817716ac1bf85a50372193455c8558810b061c0c081650106048443183130e7216ac0bb81830b5e196c263904306de1a4c34d87f1104e176c33a896d010a02ec06484f10a9604dc2a383a502220b5c4bc40c982ca020c0908181030e218c18980590bbe161430b84f701920e04369810b0c0e18241e189728193061c0c0816501060484431831300b2177c0c185f30be20de44b7804b159607da05dc17701060c4c82180850cb61fc438b818703020594090886300b2177c0c180a9009601341bc83a50bea056c27b4085830e06040b280830242218c18980590bbe060c22d8461074a13dc2fa8379009616c2041c16500b20e140c3818102ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc00f8125030206140c1812711120b6c0c388510e0601640bb807306f200a404cc5410a7e232c2fd88bc805305940c1818100de007c093817701061c0c092818710a2061444482db00e60de427c80590bbe00a446580858be604fc4634073862208d4263402981060594037801f024a06040c28183024e222416d84f9030e214438180590bbe05dc18a86d3098e209411e82350fc6231c1bc845b0bea22f2011c08302ca01bc00f8125030206140c1812711120b6c27c818710a21c0c02c85df02ee1aa42b2833b0046232c2a083150da6209441387e3098e116c2308235117a231c2fa83788047007c19d806f0aca1aa40418165024a06040c28183024e222416d818710a21c0c02c8177004614fc45e85f10bf6231c1bc823d0622210a011c05902ca01bc00f8125024e008419d85650d52020c0c081850306222427c870302ee197441483628043060c0c3818110a2116c23088bd0be2231a00fc06f0302060c0b28059004216e436b8023024620f42b580a70aca061c42f85430c6a020c44584f90e0605dc00f845b0fc6202c014401f80de059401181230302060c02c80210b721b5c41e856b014e15940c3885f0a86020c44582db09f21c0c4ad801f00e617d41bc831b00962004063894301e216dc324895e80e706040c3885f02ee259456c84610141007e0c08187003e217a011c16500de222c0c3818310a6007c01140298cd2292a011c1810306059402c80210b721b5c41c856b014e01bc45d8567030e214c31a808311160b6c27c87030bbe05dc011802911fa01cc1b3823511aa17d42f988f30baa0262039c18302ee222c0c38853030222ec2b3802911fa0d1c04f845b00e612844794029847a118404f40238306059402c80210dae01bc2a0853f0a22144c04c88f317ca17ec4ec4021830601bc0b280290246222c042853f0a7a23dc011805902ca01bc04280290246060c29f88f30a7a23dc0c38853004223f4230823d0106222c16d84f90bbe028c0a6810f02721cda011c183004623ca051c1870306214c230823d0b561694055831d0fee19642eb84b5073e23c2011c1870306214c2d585af003a008c7fa88f0810b061c0c1806f02ca00a40918853004223f42b38083111613e438180590bbe05dc2e9833c8043061c0c1806f02ca00a409188530ace020c44582db09f21c0c02c85df030205dc0548021119e02142c9866f0fc617f434d8825015a235411a80a511e617c4051809911b61a8c27880a70686182446f40ad8152060c2ef838506fe17cc04c83c513d2238a052c1870306214c2d585af046a013c056840d003a008c1cc83e511e1028e05485df030617d42f888db0da60262042c06f02ca00a40918183030e214c041888b05b61c0c02c818108b6115c47988f50bea23543038235014e0d1c0518072804301640b2806f024602a40c3818310a6159c041888b05b613e4381818102ee029422d845711e623d42f8809900421a8c04240218246060c0c3885302ee222c2b380a9014a116c47985f1013217d446d80210472177c03986d3029e20840d6810e8153060c2a0853f013217c447940a5804208e404fc09f0b2617f40554073830e060c42985df02ee163422d88f30bea17c446d8099098e209c36940298302061c42f816500b2060c0398ad9046a08c41bc89370bea256c22d8609005101ce0378181030622ec2a1818710be020c0b2888b05b61c0c02c85df02ee01cc05380a30052116c230845712b625944ae85f50be2182c1bc8099126e0c6c369834511a500a60b2806f0302060c05380a30aca22ec2a18083111613e438180590bbe16ac2ce838502ee0dfc2d28377030a1f8c41281590132156455c86c10c5e18b418c802901b20b1427189e081470dfc2d286a10ab20bb2050c39b0b2501ce0378181030622ec2a1808302ca222c16d84f90e0601640508181030622ec0c3885f0b5605dc2d780a312ca181c44b860912ba19742c989370f7a17f483b839b00e610dc22f801d07620f8c4ac40a38bbe05dc09f40a183020594037888b010601642ef85890a2e158c2b0895d12c2181c4b28181030622ec0c3885f05b613e42d585af0682056c3fb87f90cea0e6c28c8958810701bc0b285ab070a06040418123024a259c30c808302ca01bc09281230302259c02c85b9030220f4275408380de05942d583850106028c30c409d89ba0ef2041c181030623fc09388c880df059402c85ab070a061c0c18083107623ec42b806f046a08f446c84f70bde027417a861903b2179a04ec059010601bc0b2818311f6061c42b823d09ee02742d18381046a23642fa890b0a92116c2f7823911a208c4470836906da06044628185112a20ec2ef817706ee13e4050810f01b2036c0a888ed0fc61bb441283c511ce09842db40a1810601bc2d183810306061c42b823511b201640b288fb047a13dc2fa890b0a92116c1b3836d030223142ef81770e6606b483e866b0da615b40648912813f05340aa8b7d021d02760c1818710ae08e4468823111c208d446c838507120074050809f03aa074c108822d150d01be0c08183010623140c28895030e215c47d8165070a0e24052809d029a01bc03888e112261834054836506220c3c46c88e701760bd427c80dd021e0074010900311a103760c18083013a0604462818710ae01bc47080711226) (ReplayFast.packedGroup 6 0x1f0c3e08fbf0f320e741e085d1076601da0dfc0eb08ea17442e685c10b66030c6cd8ddb057e008c0d3860d037e1a0c34484d10c3101e62e480eb0b8211d41cc817f01b200046ec849500f2349c22483fd068a003c61a4079898211ec3e18d7501b216f423a83b1000201b40a68079085e0ff41fc82d5082228344bb84e50de208da03cc4c100f20f162e88d9a812f03648084077986a366c0e08971006a085404b807686af0d8c1ab8ed086d702f41b543c38b923b821d6c10901cd0e9657d8d9b1bb60d5e17b8223054f0abc0d440799f7e1cb403c40eb8036172400c8d8680f301e43af80e8811f00040578f99054e023c1ab857701d605c20b2c0df044224b4254406182ca01821a3c1a503520b7c0ea4061868e018211ecea30b763b32033c2af115901860338d31047a018219cc6e7018d08f62df801b1a8908e611181e680cf019c030c23d0472017420b8d2f001a307a02ec00107f2018423480b908b20df402e432f853e2a02033c5bf06710186000806700ca0cbc0304339874a006c19c43a59a3e00646974347800228f211cc347047234c400b8d2285e7271c20b82c90ae60bca174c00105d20c521cdc6e310310bce291848505e60dec1ee83a884730d1c11c8347002e01ba1a3c165015e0004164834709750d8600b8dbe86bb0d741b04379801a0de21b3c00d06cd0d8619e85950b32165c25d836107420f7a1b0c0af06c10e062e48c8486f3005c619436f861607921b6c00d002e006c616436b8b9235921b4c5c918890d9e2e48c8086bb00041ae858102e20d3404581e686cb172471943638ba217247414361854e020e041803486bf172462e435d800202bc544434580020d121a3c55500c90d16057833d0aee023a19ec00106790d0e2dc82458de209147e84165882e05921a0c495092e371219ec0af1f32023c1ab81708677089c7cc43398b92352a19bc2b71501018682d8061066d017682d805d066f15541644117822e046c2858034840b16cc1028ace866b16542cf84e080c7018c033855d20b50c7e2b98920863b135c1de431b8b660c14139835103cd0c6617f832903c908de1fe83f90ae208da18bc00102b908f611e8156862b060c0c380628627146c54d42998d8a1aaa13fc0c10531056e2d9827e82af055c0ad8d3c86230d44012430f8eaa0fba17dc00105050bde0008285044605640d481e705eb0d2414d42f3807e10441fc846900ca19b403342e38b660b8a092c2f305ea22dc092894885eb049c17d42f391c62734091894285df0f641de42ed8c0601a41938a3a85c7132c522848a85b30b6414d42db8de21ae216cc2af05af07140d342d58aee05ba169c68905c61a02167c2e102350a5669b85c71a7105ee01e817a850b088c1914235818208d2141c223026909fe378868284c314741f641b9837208f61cc85250b8908e669185c91a4d08d615b826e846316cc15f86f101b6069c34184d10bfd085e362879683f70f5c1dd41f7818209ba0f9c54f0aae0fea0e8c51d07dd073e0e785cf0b8e35020e7cd430b96355a0e5c5b5000d06f60f489ee8373006c0d641b78a9e0dea0d6cd2d0b9634da08ec27b023905fe259859f0961055e2e8815682fb096c356829f0dce1a220bdc205126505de29a801e82cf0be428f8fb082cb106c2e24163888224fa0aec44107f209fc1fe415b8b96354a0acc1fb0436078a0abc5c91a8105560e0899a82a700fc5204151838228e20a7c5c1124905162e1884a828701144f6413f872227da09dc34b138904e61c88144826f0f444984135925206a2088c01f08a501ae231806a821f087c0d2410d8b82198a085c631133d03c60e88383039d015e05f805681c326ac25440df80821d2206ec0bd0f05036e3138fd28193189c38640c78446185205dc54d078d00862de8020815b010456240ab8086110a054c5bd14c9029e177850c814b030439e40a38a16241a050c631100d027e2e183aa813318c43f24085834e06a40df81bd1451020e175811a80e711a405b406f8b9234da035c5a10b4e11941d583a90b7e12ba02cc53b0b2a14e2014c21d0351008e15f81a8804308440cb401f8302060c02c85df02ca01bc00f8125024e008c0538073004216142c48563117e00a446583150da6208c3f88183030e0604428860702b6231a014c1810306059401180a700de007c093812500b201cc0108517030e214441b80290d5e0a542db88bd0bf20de4035804f13b22a9a014c37f0b4a00a2039c18103060494093883706fe16943508695005310a42ac40218302060c0b28023014e020c037801f024a0614093888909f2061c428870300b2177c0bb802906ba0cdc45a80730042232c36988250fc6118430488c680430164041870302ca01bc00f8125024e06040c28183111213e4014835d0046029c03980990df60d840c388510bbe05dc010866f0fe2027c45e80a1010a0de2050c04f03e5027e01085df0302060c04f40738302060c41b837f0b4a150429f853d119622f4460829505b21562014c18103060594041806f003e04940c28127111213e40c388510e0601642ef80290ff201cc1bc8311046a02642c685410a7e232c45e809f8be2185c4634099904e177c0c081770306164c3698021119501ce0c18187030221440bb80730b26116c23088bd0bea231a039c18103060262014c08302ca)) (q (ReplayFast.packedGroup 6 0x371c0078c2f00561572274c05d0b1e3692221c5c71e610d0e2ef839900ba13a42e283430802006c6c085d71ad609843d886870f5a14742ed85cb0885176e6b58adf0b6600040a6812f05e2079c0f2821508aa0a7c1368225051200922ebc01b0686175c274433d898a113426d833c8baf163c1cc85d70bb3172c73c45d787ce177c03045d58b963b722b1c5cb1b210d0e23a85d509d2177c1cc85c50ac603641a145d589d201742ae81598bbe0e642e2863502b116a60f4878c85ab1314226822d095221242d882d50b5116c6262844d045a12a442485a9005a0eea2d1c05d032236522c9c7ad042a115229cc5df0a71164600d8e828b1f094c04b458d8b9638fa2c5c5cb19b11626000844102ba16bc3b08a3e8b0f0004220815d07f216942d78183030e3f14216458581b2094c061457d8ad63aba2b7c2f9102d15b62e58e7e81fb0004262822d0952113407e809480c3000427f887300c10d0e000844102ba1c442d7859d0b5608dc1a184e28ad7172c73e456989fe11041c4846f1561159e000844d015a13141138095069a15f22b2c7070945056602e84ff00c216bc0ac8bd48ac72bcc2ef85cb09fe365a2b0cadf02b915762e58d948ab3017457785df0b9613fc6ca44cd899a0ef22a1c05d1b82000457d815c85df133417743b38a8603041d945559b5a03046e9454d8ae214ca2a5c00b18f5152628e8f9c896712cc05f80c11bd5128600b84a08a87383c05f8f288943128406085428a8f126423e403584a2093c01a4545880213ba2a1c4a1017e357a29ccd7b15be13fa28bc30903cd131e2d987ec80bb145c02e84c70b9208f2263c4c70b86177c2e885c90a2e2dbc27f8e82898f17442e4851700ba131c7514517802e14e428b45419ac202fc6da453f9aba02fc6cc453d9ba202fc6b24539802e17240c483c515f614e229dc5cb1b2d14e62ef84fe8a63172472145198b923c6a28bc05d0b9236dc2dd8dd68a270cbc074451189821c9a286cd9702ca349227fc2f700c113e627c85bd0b823df21dac3b50b7a16e46c544f99d7a16e475f44f79b0e16f46eb44f59bea170471042cd859a1c62278c5c11bb103ae6ad80bf1b09017602e85bd01d5017600c805d09e113ce6e980bf1acd13c62e48dd6876b36242e08dde86bb3ddc2de8eba80cf35cc05f8d5880bb1724075800f00320054033805d080200041da80bf194a359461a820106ba078c6938215086205347f443b580ce0174200801901d617042788015076a3442278cdd909df14747f084ed892a278a274c01b1b0d017627485d100ba172478444e9832213a2275c01b002a3322274c5c909d201742ef85d100c23c221aec3b106b913a602e85d10b923c245ee82f689cb38a42de8e5289a313442de85c31a01134666285bb199d13262308cc4898f064477744bb85e202b225cc5c91d2912d613e825889673a4c05e8df2896312c476385c31ea112c62e085bf1d4112866b180bd1b51121665180bf192905c62c0817088f73e0c2df8f4e88d717247284461802600446bf445f8b92333222dc24d00e503b600c800f1932301c0b2876b0382055407681a6832300040c8445788ae00540088d6088af32c400c8c9488a7114c00a80111b71114e6808019194d01860008060888735ec0b28d1e8867125c24a8dd8885332440b28cc0883317042dc8cce8497092c30e405d883201742e885c90852005400480110b9210cc2218d86837f05340df44438b92170c63d8437844625c221ac6f10e1508f611e85bd0b863d5a219c3630b860f7a03cc0791d9d10a60008ccd19be064611181e30322069220cc01b0026062402e80010ba2172467f8cdf0b760182208c5c919490e9613c8ca885e71bc4111870a85d3367c0b28d2880cf17242e685d10002390c5a78e750446078c0f381a9034a0d2403340778446008a030c223050a078c0d28247042501761d285c30b7e16ec20b82e900c201b403b82f300b9103675080171b69102e097869f0eed01861d88060868b00041a283fc87cb17246cd43e383a606521e3c5d10b923c721e0c01b06af00646bd4093927e024c10484ab134615cc30583570d6214d21d9c0bd1c250bb6000841b127e082425589a30c160bb203bc07707690a8e2e48ea282b300040ac85c105ee088c0c281870b560a8c1a343a58ba217342e483b300320e921dac5d10b923c445f382f686af000420c82c90aaa01a20b2c00102c9023e22480ad044e0ff435a861480ef023c05e80770b9a17241ab85c10b86397c79583df1eb63d646db827d046212640b38f5c86af17242e68077076a0f1c2dd841705d2005c1ab43b58b9217441da85bb082e0ba417b8d9a876b17246db408f878e170c04785c9076a005c6fa43b5811e0f1c2e185c90b9a0f042e8847509820ed406180ef002e3a0a1e0c0171da10ed61e38417138e10bc164850f08fe1f0c3ce83b5078200041d481f308ea15cc29a43df8ba20f662e48eee878f01dc2e485d107672eec17b8eee811f172404742f785ee088c1b5c1a905be069216ac24d068d06fe17c8a5e811f17442e683a480f3170c7ac402b856e00aa03bc01900f201dc07585c10b9200041fc83ff07fa143c6ec8d27092a11f400787c1186a1e643d3808e80f3172403b84491a4d01de03c836b0b9203ac2e080011bb212540df83fd07f2003c28783ff08fa) (ReplayFast.packedGroup 6 0x2dec00f82b706191566744861f1d0d14e6131800116d60a0c73f42378882057438885b7046e16742d589b684c7098c27bc0190b960054015800101f23292086c28f021a16a40cd44f18402066a1f4c25b1f561ddc25b87b307d21c42262cfff0b6e188476a43b58b963aea051c3b5014613c426244f58a420fb2278c02b00022f9c00a8a1f1a21131605183b51d89128e2e78f8483e327044b881c103e2069c0cc823f06a229b414d43b5801e00ac00c80a31b0e30d41da84371b350ed61da844d8b9e376a07ec377070a0b12051c5c7003203f422685df005600045408223014608ca226c5cb1b3103f600c839901fa083c2c480010b9613c2107c0010ac103f600c80fd041e171c015818b038211340078c3a889b18a4119420f818200ac00285cb0b8e35b46c88d970a7e368426a8fff0e2213146d1842f1a42148417c814d0e1d03f605f80c1003200ac0028d7d1b0635ac2e58d7b0b8e363407e84d51ffe2b543888d8f085e148417c870e81f3287c100831481471c2c09a867b17d5022e07c8566810b09a410781ff0109008e05180230116166c2c08910876b00141a1c6290b6d0c5e01580051ffd0bee26e84d5018500ae00285b300ba00ac00c82fb1b86264c00d8d8085f7006402e802b05f615646e042fb80ba006401585a285ef125c3a2408b8b36028c04580228323137426240679ab602f46be40619c5202f46f1402b80c20064015801b1ad500ae01580610032019c2e08d790b7a0c5c6bb40ed8b66137434240618036018400c80ed0c6a00540c885450b6600141cc82f705f6264c64b85251af50bee2c985c485ef172c27b42d78b9614fa0c8c019005603ac29e85cb032214fa076c01b003200ac00782d7089a00541da85cb0a7217040768d9f16060bda16bc4f50b960b5c3f982fa859b04b4166825885af37a42e08e0880c3006c00085b3000a01844c982d700321582030c01900c20d0c00d8d8886870d0c16bc01900c216cc0028dcd1326006c6c142ad855a0b5a030c4a300c200642ef83990b0e177c000856909e32b8c0ae40a3857e1374051809c894701842ef8399094618d42c385c4894700642e5801b089b13c46c340618032018422681911b2d113600c861682b30bc412d40618032177c1cc861700c2365a07cc44d044e131407c84a28147069c051810480570564015805d0032168e6e085cb0b4505662f9802b82b200ac00d8001003235ec2ebcadf050513fe5b984ff1d090566015801b04c500ae2de802b02b200642c9c1911b39056601585bd0032181a015c593003200ac0c88d6c8057164c00c80d9005606442eb402b8b26056401580c1001e006420085c10002053400a85fb1b3630d465281c1040228cc30181948bf700040c885fb19321c44100842f03c60fac10a871e8c071e4419082968b2700ac30784010032180c15080d90002172c6ba85cf1bb6159c00a84d51a4e3294388814d040210bc0f1859307d5180e00c86030055183e00c860f0c2f172c6e5460f8032172c2a145e5802a332a015c5e50056182e00c83568c13172c6e046078b96375a301c0c10b9636aa2fec5cb1d8917ee26a85f98b8e3682176cee10b8e3b9a0acc15905da17e42de80191b3917e600c85f90bbe0bb40ac83990b0e365a2fcc15900ba17d600c8d9485db0f040acc1590bea0bb400c85bd073216246e642ed82b2006400d8d831b120bb42fbc015192d17d60ac805d0be616f400c8dc28be7006c02e80191b0105660c881590bbe0e642b4806082b306440ac45f1941a09142bd84e28bcb179401580191b3117be36289868bdb16f43b5822d103917960c8801b005600042f1cb6d050517862e58f748bb7135406d45d78ace34822c7c5cb1ca10d5e2e58dd08127172c7b4402b805616f4049801b06ae098e00c82628853172c719440b9af6098e2e58d86837338cc0b2c5cb1c4d058e2e58eae8127006c0158093002a06742dc85bd02ca06e4214409384c612540498001081614740a68163202d154e2a985328817005400d802b0b7a149465a4263805616e42de801b16ee005417b8cd08473102c12d416385e208e2015c163001e0064049802b073200042c7809708a635dc61b820114660bfc1318063032a00b43a9458f8032006c0158d8882c700640b144f98f7213b2187c51d0f961ed439384b7061d0d7628e87b915650cf626d82d988961c42049c02b012616f416c80191b990b6616c85bd06850b6600c85bd02c700ac02e8dc2812700ac06c858f0036003c04984eb09f23af41ae8c5b092a38bc2e38ec102c60cf46994163829a2dac23a8001134612ac17890170b96147c7618e7f132e086416c4093802a006c1cc80930c6a17140008163152a0572049c02b08ea175c2dc809319a1175e0008b7302b9163e015847500ba006c00a8eab1d62024c663453b8b963dba16cc21f05b114362e58f6489d3195435d439d802e38b2015c01900550d0e1cc858685d3203c1ce402b868600ac27485c10b1e175c29d82e90a8a172c28642e98a760d0c2e0802b09d2163c2eb85cb05d1175e6e585451bb114ee1a1802b09d205342c781910bae151429d8dca8baf17040008dcf0802147413087b1002a1a1c654812f05e228ca2c7c343005615761cc85df0b0d13a62e08d79062f0c5c3cd8d70862f2b6c18b402b89d201741a18dc10b8e))) (q (q (ReplayFast.packedGroup 6 0x287c66c4317862e057a11bca1f1a0d057e01580b902be005400d85e3046e00042e885c91c6603e41fe8cb688d711ac72645f38b9a382a2f1c001168638b450f8cba84530af411481a88b0f171c73442178b923c820b3c5cb1ee5057e11b83fd02ce057c0158001003600542e88e8b173e287c673416782be02e400d8eb717b200ac0008015143e342a0afc16702be085c11b8019003600ac00080150ba22e0c6bd8a1f19a9059e11b83fc82bf08dc1fe8167042e057c00c802b000a17340ec8da082cf174410b415f85f2085c28f801b0b0e125452381670f8a09f4409823700560a642e88d9d02be35ea2c3c2170ba200646cf4217803208dc05c802b0002161c1fe82171746005400d8ceb143e3a3a2f0c5cf1e61085e28f80b90056001417c8dc31b2a173c6e381d90682085c6e243fd80020ff22c3c019017200ac2ef801b07190ff6540828504460ff40f3440984420c8c2044453854a2aaa204c05b09520ff61a4830c82bf0004131820302bd0e365778d8104c6370a134c62b081108de01580050fa608dc0158005150209a42db433f8a3e3d9a11bc019017208dc2e785d11b8d08de00c80b901fb36542e68da0817311d400c80b901fa00140158fd90036005405e806700560e6404582371b1236346ad8d8f192e35ac52e84c309560bc452f4237800208dc0008aff143e114a11bc26304060c5454540fd805600143e980b98032006c00a80a3017235f40158263067e23a454e40b980360054033802b000233cc74b8bab143d02a612680b88147161c0548017014502a6015806707fa000407e85e30056019c1fe80a901fa00041c682368b0f0ff405485cf0b0d175e2e38f168b531f8476442379f12171c7c040a38036028c015806701520ff42e785a88147006c05140fd971e3c4c1318e80814703f406c83fd0152094c033802b000a000405182371e260cfc74045a99d922fac1318f888b0f172c7c240fd87fa02a407e85c70a790ff600d85870b9e161c05483fd0b47172c76845878032161c05485608b0f006400d83fd0002175a2b4c00520ad14ae2958e888acf38d42aec5c71c65108e3ff8fb487fb108c129802b07321024000815d0882161c1bb837f07fa080c4ec86b7061914e60a6845489f33c3427bc5c71e11124e2018ce08847108c054849304a6019c19f8f7f0b9e3c2a249c493092e108c054825300ce00ac27c85cb067e13dc28e82771566100c3e586e30a72220413a819b0402344a29cc0671f1513de24980a9084613e4279c5cb09ed0cfe0158399000a0004131820309e60cfa27cc4970056000429c8277080613e41318203062a2a6227cc0670056000407c8ce0898b131472184f78b9e39d2262c5cb098913ce2db85a50b5e066c18a84250c8e1812249c0a90846124c6ed85cf1b35124e2e585f8890b14cc00f415f86ee0dfc0af442380020e3401581f10032019c0078c36871b080c4ce433f84c6080c1bf838507190bde2f08f0685d3172c68842d7829a04ba166c32f04b50aa6101819a84ef14743e6826083d7172c687410d84b603ae371830e8153161405440bb88061d12054c25300ce00ac0028001002a006c00c800f017603ac24284f30422008405489e5157a043404e8c33052e00b4521410d8056310c0f882d71c3902ee13b859b005600142db86270c3e005400d8019001e02ec0f5842f0552110400c801b09ee360c0868d8a855300ac00285b70c4e019c6c78b0b04c6378213bc1eb002a006c00c800f005600142db86270c3e02ec13b82e90032006c00a85cb1bea32cc6ec80a9092a159a13bc02b000a16dc31380671b1e2c2c1318e2483d7005400d8019001e00ac00285b70c4e187c82080bb8cce00ac17b8423092a02ec16680231b4502ee17c851f02ce291c80b82770f8a1f2c39f86e3025a096c19f82a90f0207ac05d87968847367c6c581f118710bde6b58c2503e235b2174c0670b96387a166cd8f1c1a07c462442638002080c4f5417786ee16941bf830d02ed083e13e8166821b147c27c40fd9baa02fc6b440a380020a0c07e8a8080cf006c0334097960e287c65540678032019c107855d00cf025c0338019000215a2033c02b00ce025c0f880a304c6108c00c810d0146098c03384230a3a15243d5879908021ec43e382e9092600643ba86870a8a00ac04b81f1000a003c61c80150e5630f461582f90599025e051826300ce025c17b80bd0b2700646ae42f78146098c03384230802164c17b8d6c8b270014051826300ce108c20085450a921d143d88493092e1a1c3ba8d91002a0b3417c8d9f0e56368a2c4c0191b2d159e13a8166812f108c00c802b0002159c0f88097021a15a656d8282821b1004015851d0a8a15243d587b10f321fa43e382e9092204340078c388acf100401580971ada15142a487451b3e1eac24887e9021915862fc8d9a8a73390c262c5c71c91108e211802b03e200040078a7b0505108e015800101f2005466d43e9861a007a0f8c76103e1019e051802b000a108c00c80671b0635ac20085450a921d146c587b109261a1c3ba8015059a0be482b8d8e859b147416683e88847098c2ef800107321314713828304460e242d285af06fe060c0c381e30846019410944c58056028c29c826308ea001400085450a921ec43e38727098613142db80590ab20a0c540828506ee) (ReplayFast.packedGroup 6 0x7c17881850302040425b80ff053e01c434a85d104ca3eaa065c5ab0b3a0e140c08377030a137c1618104811301c402e856880e3094c1c2838900e205dc0658089004613743a080cf0e760732067c5ab030e06140188a2e811319d40448071012e094c0bb87410245032e12980890cea025c03880cf176102260c0818501fe03ec1ca808915de01c433a8253070a06041bf81850242187c080867902ee1cac1498b6904f2032c24884970cc216fc5d841218b5616740c0818510d503ee090829f01f504860c0818501fd03ee0448675030206145548bcb0b3a16945a185330a3a127400f408980e2094c044802301f60484091cbc70b8e2eea090c07104a619d40c08185020212dc7f981770cae006457f804515e6100422a8ada81f7094c067c74102ed032e0c0818501fe040414f84b712f901c633a82530b560e141bf85a5095e0a5c0388aef15b603ec0678385030e0e240c2809715d6020482c80cb03a503ee581825306fe0e1414b8187030a2b7c13d8121092a2bac040800d14cd033e04480cb80464122055c181030a03fc1f0810080e3094c1bf8385052e16942d584af0cea060c0c2807116ae09f424c88e5018a227a038c675030e060c091827904fa2ddc5ea807102663f1455a407184fa09e45bb85a50b5612bc1298183030a01c4065889080e30dfc1c282970b4a16ac257859d030e06040c18389030a125c0678bc3109e222439780f70b8641642ab819b01f6225429983f10156223c0388ad081f706140c1818111121474093888b08ee2f840eb889304be03ec0d4412384a60dfc1c282970b4a16ac2578187030a048424b849917862f54040800b150504860c0818311ca251c09181211f6119d65e6867500461a420bbc59d02ed19d633a8b8e8d2b06040c280ff02020afc26e8a768d0706040c286828d27189c4c9469197d6171c5f3468f97ae171c5e8468d8b922372341c2b901fd19de22786128ceb172c5f3426597162e3c28e8b3881730e141bf80bd017101d60c3818100ea0992339c385030e0e240c281cd006112162d5859d030206141c98005072e03fc08082bf09bd076e2ce85a503b6121220ac37f07121052338c5af0b4a0e6450e801b00322b7a16dc62705b519be00c8015151519b62e88aee8cd700ac003413d9f5e1ecc09e461b8c4a20aa2abc3d503a5009e17580268493155c25740398b86071c124803882070d4c081816e8abf0c04384433f8abe399419f8f628abf157c7b585211ccd157e28e851b1cd9065e2de819688e7170c0cb436f8abe186a128c47304a10c660fc828f838e065a0a7c625051e053a124c249032d0bd616e82f486230b741b783111fad083e24c820e840b00f418c82048cd308ac15d465d8082022c0034225844a1972331c6630ccb199428e851f1e9919967aa85211e85198e7318e5d0a36396a32ac9a50c21192e3018e371c62146c71746039d86148428f8eb88bef0114182900e8b2318c4060848c8b1701140f1451189862e9c074449f893e3bb477984991b25127e24f88691b31127e24f84971e2905c60ff81e4812302340b8809083ef18c40fb425184a202da0a7c14f04e113ee22586f288c3032431e80da88ab1c9c7ef8260879715cc1bd43c5a07e0eac27d89d28707105c1d5415187060542131c5bd04c508d61cb83ca842b005423041558c5208d207cc1550b92003c00c8015078a085404b858b000e16d40f880f91829016e020805a878b05542e48019078a055210ac1550b92180c0aa8215002a006c6668ebb0a221f143d785490a4a3b3206fc04101bd08560aa85d10b2107be02181ee82bf171c669415582be0e4c0078019002a03641298097042a001c01e8455180e00f402081c112e2069c10f821902a2055416282ef0235162e01e8ca488ab057c1c98097000e00f4114c019003617da10ac15f0726025c8098015042a172c00c8c98842b057c1c9858b012e41c430180150c96343c11482a10a3a053411c82f105f234643958d1509da15143e18d1308aa085417e458b82be0e4c04b90130036005466684098b96330211bc5cb1829057e0af800f002a08dc20480030b6a07c407c8c108813025c8098437182108de0af86030036005406c8253012e11d47558cc70a3a00f400382370a4a0bcc32a405b8952212402d80df06921e2211bc0d904a601642048eb71a620be40a688451fd620fa0afc01b002a162c00185b502be08da2c5c015012e404c2c58d0684bf0e5412f4603872a180a32ec21b0535196e2e58c7e8aa7154c35d4659849e11ba32bc6210b7208ca32ac2231502069437a870a8ca7088c54085ad0e151946786864d8b963de2153c5c71d6908a68098c9281bf088406f82a70451192e8098cde8c933bf42e38f028c8f172c7c6463b8b963dc211bcbd1046e3aba047c045011d18e61ca8ffe8c6f0be422946358b9a3b02070c0df01c118662e68c708c1f17347444607807a03e2301c09704bd08a642482210452240a2fdc6c30c8517e612c839b87361aaa204c0410811178e2e48e7487fb37c405e8e90871b02f46f44317940224540908976812f006404b415f8b960ff205cc2970331025e05c85cd0056006c18b8d8d002a000404b40b9805602e400d838d02be001400085e31b2a088c38581e70d6616da2f1c0b9062e173c6e3438d8bbe0e321fece7d170e)) (q (ReplayFast.packedGroup 6 0x16cc05c848e84bb16cc12e84e885030c841a48280878b1bc430843af860e1b041aa8272873f0f541dd4389848602da198c52f06622852116c4a7075e129c1c483a9076e1cbc2d0859f0b2a16cc2dd848d000202fc02e83fb09ce113c116838f1b2a005c73e438f8c12005c0b1422d895208b433f870a871312242d983ae870f1ecc1f5401f803e186a1a5c3210696033a1c2c22303ce2a041a4818286ff03fc26982d886f7129407f4377801e005460441b39af606cc6c341b1836230a218fc5790af6185218ac7d91de90c462e58f3c85eb10f407f4103820605ca161c52707f50afe201827680a7014c01841c58386071406742a98af20eac23182648537122c18f848e852716347374283886226b2133c27304de406419080ce829f16cc02b84d70171007e00f814e844b007c1124265803e0f12131c01f0621093e00f82f4810b007c042420d803e0a0a105c01f04c5057600f815c82a7007c0a941fd803e082a0edc01f14a5051600f81448287007c0a141d7803e22b209fc01f027d04ee00f813a8273007c09c41b7803e285a0cbc01f13cd04de00f8136830f007c4eb4135803e04d20c2c01f0855060e00f81fc804b007c0124181803e11420bbc01f079d05d600f838e8267007c1c340ff803e0dea067c01f0535032e24a8fe28173007c38885731582122c17181b681130834127847280cb007c2a784ad09aa2b041e5871080a30404170811e809f0f5418e404d872216fc0ec404b84ea4022024c51b07d9007e024839100ca0e140c38377030a012c0cb801f009a0b14027803307423ffc00f80490306061c02583c90b3a0dfc2d283770a6e0fa2026ca810099007e026804b00a2007c01e831503ae06a4025803d00a2007c024839104ce001a028c04d009601240c181870792065c03285ab0b3a16940c285330a6e18c4060804f010200cc1cf848b01de139a026c04f009a19ca027c04d009e29c400b8a66809f01341c2837f07120ddc006800b20890136044804b80960134008800914ce1d8457181850092061c040866c809b01240c38185155e1724552808114c6002c545404b8092061c0c2804d00260034557804b14c501360248385030e0dfc1c48377030a2a5c5b7800914e2012e04085c901fd0126026804b0092003c027805108360054531404d809e0124028841b0096006c00a804d15290146025804f0b4a16bc02480cb0859013e024804b0b4a16bc0ed8424809705dc5508aeb030e060c00b8fc516cd01260c38183009e012402581751541012e02781768093013c5a080b9019e2b240c3814d0302012c43081971542060c02488bc8097013c0258bb5032e2a842028bbf040604ca025c04f032e2a84025804f0172033c564814d1681013e00d8015001e065c54a8a63009b1d84132404b809a061c0c08183009e22f40258860809f061c0c0818300a2013c42842659532172c55740cb808a032a0edc03d0195065e0c381831f8d01360c38181030624bc459804d10b505de0088aea8267004c5b3412781823f6a07dc067000d032e06580fa82470e447f641218b7a0aa205cc06501722c6c00c8ad681bb010c51e40cb8ce20c5205cc06515ae02e4032800b14d502e60328385030e0dfc1c48377030a02043468b1e8113061c0c18fc480ff080c0cb40758c5e0c2c1394071861602b2032c071017a061c0c1806500e202f406e868301960024044807500fe02e4531801314e103fe552801316d101fe03880bd030e060c032c03d00ca0c54104807f000d02e603880dd0ce501d603880bd01ba16740c38181030616940c28fc50cde04841c983f3020203fc12f80070a6601040ed801f061609740ee819b0172170c5568ac90cc60edc03a4121954a0044577408980e2022403880bd0d0503ee0c3818300c901c60388187030603ec54e8fc516ca005c57340fb80e2004457340cf830e06040208a88819729e454c40b9870a0e241f140ab87ea001a044c0dd154501c6055807107e602fc0c08185011203fc15f868e811301c405f8253070a06041bb818501120402055c071017e06040c2810109b217242e68bf2811303fc26c82c280e30224129807101722a4c0658176811302e403882530112001402e8fff02ed02260388089015602e40c0818501fe0afc2e88ae2811302e4044807104a605dc54f80cb8302061424282bf01fe01747ff40b9811201c41d882530b5616740c0818509be032c0828485053e0484000805d0172048c04b80cf0b9a300a067c1230b4a16ac257825302ee1674067825b0efe0bc4575801f10220eba067c7770ede3ebc3ab80cf0a1e007c11185b7034a078c35981ab03d2184451180fa824717345f540b984a601c41d880cb024205dc02e84850172007c2db86b3018d03ee0c68adf0f7e2dea05cc25300e20ec40c281810b56167426f810502420174000829f019602242d2850f0a660fe407d82f103ce07940d0867101722a3c20a8b67001a29d207dc18703060dfc12d80fb0eee0f240318faf0ce2033c5db40fb870a0dfc1c4837704b61ddc34f8faf019e2d2c4508fb515ed033e23f847d097e300c24c8b068113094c0bb80710762022409085af00e20ec41298177011216742d28389019e16d42dc861d000e097c299801f0082077433b40cf84a605dc31c8181030a094c0bb808901fe0afc2ce85a50a66) (ReplayFast.packedGroup 6 0x67e2d98fd7061618342a986c0831b0304264818d002e0d5c6cc418d805a0f541dd842f059612dc000815d0992005c0c685cb1b2e1d446b6418d9b961d446ba416f87a6133209ec5cb1dbd0426389816f0b021c42076c2eb146d00ee264803a818b06a41b5834706ea0b12053c5b309ba0cf407681910d12029c37c84de807703142e5803a81cf0f543a940e58a3a04f2071c41f075100ee062801701c6095408e876f0eae1dc43ac872d05420364072802d0b8600040068013066600ec17d84b701ce04240c681ab02c2065a0c6c19f037a063201dc05d1aa631fc68380ad044e00ea199c2a1005a170c02e814d01d212dc1c782fb805a0b2c61a425581ca00b400b853d05f6095425b800d186a0f541dd842f0ea2150c6e542fb80ba370212ac02d059604c60068c3481cb005c6ba40e381c60392094c2cb02c212dc1d640e5805a16fc00b8dd881c7172c062c4c90189034e199836e818b005c6cd85c71b42094c062800d1851031602e8d95005a0bec16540af89aa0b2a016c5a50aae005c016802b09923bcc2e08e7a805b191405f802d005613242ab8dfc805b00ac071802d0992172c71d402d81c6172c32b864f0c36053432280c10bda038c2d2827d005616cc2ed80af04b21dc43bb876f0e5a1a7c008867d025204c406980c50f1e19040728abf0d1612dc14f82550d0a0ef40168ea71f8a340a057c5db0c8a03042f6802b05e20be405785db0c9e186c32280c10bda1694000877f0ee23f7429c45db805601742648ee8815f132414f8ef70bb602ba32bc0170b49191607185cb0c89033606680e483a314743e187c50e5a1cfc3d7812b0eb60742322c6570bda169405e86450992193c30d802b00ba00047748dfd1c760574775851d0782170477985470f861f142fd872d0e7e10bc40f812a8caf1914264802b00ba000433085cb1dd239ec0ae8eeb0b4a09e471d830f0b8e1b8c77a865704b119ae0a683f48cc3172c2e084c900563bcc71d802b09920174774800102ba3bac322830f0b8e1b8c77a865704b209f42d2465785e20be40f28ef68c8b132401586448cab171c70b412b829a0394062812a8c9f155c015805d0116038477446458b963bb230dc0e3005613242e58d3a8bdb00ac2f680e28bf71ee42a345ed899216be2e58ed88b570c2c0f2c5b303c9169601584c91b26155e2e580e2869b171c6db4255853e0a8415281a71f863bd2057c2a10aad02362e78ea680770004057803b069a02320f2c33d0de2154c11d40e38056000407182f103ca36dc00b80111d46080467f40e3805601747a085ab1c2a16bc7a780c11e56397c6db85a509923bbc15082550ee21ddc396869f000a19746a5814d01c6031409445af8056397c015805d1e8200040ae8f450b56385428e830f0dc20b5c0458d4a8b5700ac02e8f41000202fc05e8f4f1cbe36dc79585a504b21b8c0ae830f1e89169613e82791eb21704751459d800205722cac52301fd163619082728af715e4455423f847e090c03143eb85960f5403583eb077501ae03587a0869f07fc1a741bb83764022120c00304810ebe31783ae870b0a141c2457785ca40821bbc01b06ed086610c865488e30bfc0b8414f817e053a054c0e111ad00b6238802d015115ce10580068377170c51581bb0c0915c62648eea8aaf0a9477a45158002089c04a44e79ca20a8472144c9800208320eac1d501e20b7c0d441db802e006426440b5806603fc28080b7016a09340ed448f8b963392207cf030b923c7a0d9c1770fa906c62bb8644835f1afc2ba86ba832f06c40d781b2827f172c72f40f787ba03dc28380328273065c2078413027e04e428a415582aa0adc24744af8ae2139c2cf8536855f0e4c3e9428d857a0abc067428985120a3406743a584a60e9413e827b192d11161f583bc8847147c2118a4683fb144480981fd1bfa00ac30341fd9c0a11142e18511077e1e94702841f03fa171c70582ef14420b2c24184ae83fb170c3d283bf07aa001c7fe805513ca216401941c7819e07f40e38194827716f4255813b1345032e20080ca8a5f171c70545119c0a0e4c222c5c91bfd0c2618480ce87830f043ee8e7a81231664222403b807602bc04844e98726028c0034231872e0d0a0dac2311ffd06be0d781b51b35137e0b9810489b317447a04445888a28320d8cc350362309a1d2ccd1074a33d225fc0bf0c620ad4256c48f04dd12a62cc85a709c1127620780fe891f0c84050447d88721e82190c321203200a423e448d89a6129c07f44858bda0b521f7c2f90a420fbc3d886870eea04b4068825888fb29b4067443b8b661a14327826e87f310ec1fc42f588960bd2115c22b0e160d540d444778b923082239c5cd0b923232228c78b0ed6033a220c03d0c0e16d4335443d8b8e30d2216c019001e1fd41cc841b007a30d42e48c2f0726001c1058067186d10ae61484258b9630d220dc41b003200540078c068837106c61680091939106e008800b181d10562d3902487eb0a9428843f389aa0fc6247835989161c4456085730a9e291407f424f8642093a1a7c1f9019e0d3c1ac81e687d715e413243e98b8607c21f1c5c919bd0f862de819b0c0a09d42fd43cf8b9238f21e5c271004a09ca0c3c441030d009616e89cf13b2286c01242418b6a07940f1819b13ca09041a543c987760ef423181448173)))) (q (q (q (ReplayFast.packedGroup 6 0x38c07f80b3004e0202071c4a701c50f6e2538768875b0f441d484630f410e961ed80fe874700ac81f43a188261272021c04307f108b611680fe871f080c804438d8b963a8a1c5cf610b9e3bda1bdcf610b8e3d721aacf5d0b963bda1a6c0110026002461343318cf6283a183cdfd0b96385217dcd3b0b96352a172c01b0bc90b7616e85cb0bad0b762518f1085ab14a42ca42d38b8e31b2168cc950026356a163cd7b00263262144c34d1b7909fe2e38ca484cf171c7a7425d84ba004c0048c5884bb33140068c0e84ab16bc79542498b963212121c5cb1eb507de2e58f4e82d7171c72f40dda07e09241d540a18726288204ac04301ba07bc2248551012a05ac29a40998c5e0c1c050809906aa09743f341d18b6a16cc16941ad9d2238bc75c80f91be1068636e86d90b8900c6018818c822f0bfc08b418d858e07420bbc6110c2604ae2bf85dc822f0ca40f0403180520acc01881a502a601ee01585b305fe04aa018c5b50056001c01481a1055605dc01882cf022e169c03d838882bf06b40c6824302be07dc67942438b6a16cc4c981ad04aa33040d682670486334a133c1ad02be01e4661425584ce06b600d82550b7606b4144815f05a201e413f42d18b76006c67442c78b8e123a144c1ad04aa171c2dd801b1a0502e601580b8845f14a4291837b014907de2e581f719c1057e12a85bb035a057c117801b04fd08be0af8255035a16d42d989930811057e0d685c90512006c2da85b304aa264c0d68cc702be0a2400d85b50b6609544c9802b000e32d402284eb15020a7c2dc8cd109da1f2c117876685130a2412a42a7865e1e4a144c5b50b7616cc4c981db193909fe2e58cd684e7171c681415f9996067c0af42678b96063212acca7002e0064268417386e605ca0e5c02b0395090e2e3818c845f10642da85b3045e264c1d2422f8832346c13e8ca683ef01e42e38d1c80c30a240304031806e00c403d8243045d07ce2d68a110e21074666f85cf1a2d06e615c80a6833f00ac0cf41ad831a344c2dd801b19fd06ae022820c833f135405c418d8b6a16cc6898993199905de15a802882cb1634137405f80be0b420aec2df05ca07da0a9c1c5034904ce01585b305c20b9c137412b83c204cc13840e5934a1872045c5bf048a169c2304079856e00a6014802b0b66099c536826e80c3157c37e82ab019d017631782730d7e09c419682dd019d00ee0158152805b00ac0008fb70706271c0f98503088e03fa015c05d00c200b42e1803b005637bc05f8ead1c5a01e42df8eb3017a3a3c1078eb71d5e00142e58e7d036a0a9a030c079005600ec01685c3000205740308e331bea02fc0928ec480c300040ae8079005600ec01685c30116018425983fd0b8e172c3a983d501ca04ac0058c3e825700ec01685c3017a008c74d40e5805600ec01685c3071a39e2045c03b005a170c2648165099200b4015803b0b86022c07281098b9637a2072c4c9007600b42e180bf0211022e04584c904a601e401d802d0b7e170c23a80e50186171c2e587771d0e3a243bf829f014d022e264800102ba00ec01685c30ad901e601d8078805700ec0158079805a170c6c385cb099235ea015c02d0b8600ac01d8e330b961324713402b811601e406c803b005a170c0158e950186002c62b82cb09aa171c74d40cd87a6132c1de402b80760334060802d0b8600ac69a808b0b863b1424281098b963a02015c0cd01160304095802d0b8600ec0a680d900da042403c802b031a16fc2dd800102ee06ac225819e82ef3b2c198860300b217ba095c59d011500ae01d802d0b7e170c0158e99018212c2066c08b00020574045803b005a170c06681259d761d4c1ea800b18b90336066808b007600b42e1856d0ea6172c1ea80d380163152066c08b005a170c16a808b007600b42e180cd1a661d4c1ea800b1839033601d802d0b7e170c06980cd00223342069c08b007600b42df85c301a6126475f800b01ce317a069c14d01160364084802d08ea01ac01d85bf0b8600040668ebf0a3a034c25b83bd0e220b2c1d083d3074611641c5897881a7147404581d108f1033606c8475018600ec01685c3019a147432580ef1fe10336045803b005a170c2a387c30f8a1cb439f800b0256074417d408b805a170c02e803b1d5e13242b54079807600b42e1805d00f2022c2648e7c811700ec02e8079005a170c0b14079811600ec01685bf0b86033403c84c91d0d01e6015802d0b7e00ec03c40cd807600b42e184c903721614163818d0992095413e80d9021200b42df85c304fe00ec2dd85b302ee12dc243848309aa0dbc19980d305e20332069c12501a61afa066c27d04b206b43b8814d0e5a03344a3436f85f21b1429085f886673b4c2e38ed682ef0b1c2c284c904aa00b42e187ef007616cc1de871105960f4c1d1842f09120fbc0bb800b18c50b1e06c8585021200b42df85c304fe00040ae803b1d7e38bc6998d8304fa0534264825301b239fc150894100160b1c0578c5a85f712dc1658c5a80f3172c03c4255807600b42e1840a847b17f4740418d805a16ec01d85c3005608f42e584fe807700ec02e80171b8201742e584c91b2900ee0c684c90076095400b856284ab063401d80171b5506f60068013181906ae3f785bb0e220eec1e985f0831b06342648017001a10aa0d4c14d1255) (ReplayFast.packedGroup 6 0x1782174cdb71b820aa461a40af815e172c00b802b000a3ffc226423780560e8a057c0af068903768098cb0815f037431685cf0ba2005c00983970c1201948098caa80cb02bc03241f5802e185a032c1f509aa0bbc032848a834b173c71140dd81ba06941c8801320260ba20d2c013003633f401e8ff30ba23cfa06ec5d101b9022e1c88fff009a118420a808a81bb0e0c06e8393034a039c809800d002608da1d4c00d05a90e9e2e58c74834b0d940d242fd86ca340a06ec2fd01ba0e961c89012870f089428b80ce8707004c01f850d06ca07aa01ac03508dd0d9601e8ff2868b003400b842485fb006c05342d58b963232167c3ff0f51090e2e782428593173c32640758c5e01d2161c22503c10ae62e58f44856b360400c8e9c8563174475640938ba2024a0bac17507050a4e015844485073a9c00a8cd284770d34604800b192d00fe2e8803f030e058a10cccc7002236020dac395068a3e5201fc5d1007d06962e5815a822b133c08a8102807f061c01f415b8036010e0098cfe805b105c021802c807f003432d801b01ba00fc053841705920b0c29683a505aa3f5206ec0130b96341a06dc5cf0c75029e2e58f40806f03dc05380db072200dc06e81b5066e088c264846b02b606945408007038600f4146822315020e4410c870b0cf616dc11d85c9002632ea10cc29f044616ec09182070cf6078406382f1064e10bc12d86050eee0ffc1c341b585fa037601b80dd01b6029c03c822303162a0415e807d03aa04ae1be8247023b0c340f0407d85520b2c2dd865280a3132411186290722194c38580070dee269a01bc07d006e037406d8101014d00de028803700a20472062c2230cd20d1c4d2821902562ac2028c1b504a6037406d80a700a202a6062822080a3033402780a900a106d60da8037036a0472131c9a502ed06d60da80a701b603741318101844204045404263814e036c06e83a70c62048c329424d856a2a020adc15b0b920ac20adc00d189d037606d80a701ba056a062c2230b760aa4062423b8056004c003803d1979056e053815b0476171c106803d002632fa11dc20d007a004c65e41b58572395a0adc0db014e159c06ec62702460bca05ec0bd01b9037e1c88741036901f608e80378bc639aa013c0c1075a0e9c066839107aa272416783bb006600dc126807d004e01ca02bc62d00ad036e05380f704c6056c1b280db1cc6037c72c80771bca130407082831a55037e1c984c90525036e1b2815b04c6029c07b80df1a560ea472c843100ee379426089270a1e1bc4111823b018e08641e2830308ce113c146857901b50ea63138393046600ac149c2931c550d9600d83650036098c0ad80a71c5a025c06e8e2908ea0054274803d19690c86181815285830c2c8058709044606940f08117038a15da15cc5c71ca1098e1318e5d003638c2131c15b014e0ae472f84c904c50aee26483a88573056c00d819f05f9098e1d485c91cb1060e05e862f056a0c843a1405b8306016a110c18b1502088c32c81f30c21060e110804105760c8c0c1415b82b638d400d8e6082b705ac00d855c823b17342c340c9885e2ac2053c0a71c4e032472183cf001a312c08e82a882530ea401585b6823b00ac1c88007007a004c65b40c9814e38ec00d8e2680eb098c03a40a7898a03dc06482b90b960f2471980a71cee04741588e32823b0b2c1ea84b7077610bc4d640a788ea0e443a08fff1ce6029c6f383eb1ca2139c08e800d0ee2314c39682ef025207942ff82c102b50fae1c88fff08ea16aa1e9c42114550ae606484c50b960f247198e7109aa0b2c158c00d18a50abe05e82ae80cf019c1d4419f833e08c2064c0c9027d0a4e0098292855f137415c843b055d032600d8428814f137404e80a701920ac428443c98b96174473443b9833e08d21acc35900e90aa616583d505520eea1acc359074700147ec43598c5e098c0018fd884c70c2c131827085fb0e8c7194293a02632e202bc4d700ae02fc1ac42818b8e390a132c2fd0502066a080c5bb020106e60148fd88203088c1f581f3034a08640ea40f781ee0a4c08083e907a6314204fc3c9013d040672d829301ee003c21b8c5081ef38bc00b8d7080f30e4403c4061a016018203cc0790fa5037631582b702c901ae1ea83bd00d6136c132408783720aba01cc5c307aa1e941df80dd099e03dc28383b900aa00e4080808700e50fc610381e087a7002c6b843ad8c6212b21d5c5c10c0d0ea631483f281f70e4c07d408b8b76022a1d1c5c91c5907ee07f82f503f502ae1c8852d0a4e0e941d483a301550e961ee83a486931bc4064850505c10c86190826e8107020c019424b84961842160c34905be0b02081c10302010cc62bf833086df025c03380a31e6d0cfe33183eb067d0b8e13d836e8377080c0dd42e18d0218f4344405189ae02fc0284119823e046417082e2820f1374083422d85f209620aec22d02b90e9e31880c107e10b8e05f8fb885ab00ac1d541b3891a06cc14d83b8845b12941e983a305c60e9a0aec47d02ba0b5421f822c80a3014408341d79b8637243628dc48347088c0d141438286134c26583a108720edc24683a882871e8426984cb0742050a0aec47d02870b541fb40b38c620f2c0ae82ff060a075c0a1409b87aa0eb43d283a30752026c2d98480804f132c26b84d307aa)) (q (ReplayFast.packedGroup 6 0x14c0cf806504ca1942032c053033e009c01882650475014e01383f90062014c1c981290591015e00c80151941014e01380310726014c02b8eeb1e1a18a44c9806680af015c013819f04c9015e029802700620e4c31683b9046a264c02b8f0d005608ac032818080cf019c78540538062014c04084f70726009c31889930cce0882040c0310726009c0298631132603040a3809909ee0196457845080a700c402984f70cce09940134053817200c401380570cce014c2168064804f061c013819f00620b22013c1a50062020409b802704ba39fa013c1a5010204dc01880a9033e3c3425f8027001a320a09bc47d028608bc08540a9815202e601884f6815302040d284bf004e00c40574081834a04dc0ae80310172067c78681a5010202a20aec1a504fe04de0a1815d077a1c4421f813684ff069401880b9010202a427b40b98172069212ec1551fdd08ee2e385cf1e1106960c38031034a3a7c00c8d82834b00c40c3838281373d2c032c5c71e89017e13c822c809f13ac67d80131d3d00c6018805f0c62013c2e18232809f00c40d281db009e026a018c1a500be0304318841b00ca08ec01882328477004400a8288834b0e4c02f80c12025017e02f83b9034908a61148c2b001a35f2114c0170759085664c80091851076e11d834d001a005c60341a580be02e40d281db0032005413f8caa83b706940ed85c703fb33fc0088db683b7340c0088dbc839f364c0e5c01119ad069602f862d034906ce0d9801b0032356a0d3c1a7003600646c641b39bda005c6b041a79d4e005c6de41a5872600f40e585b682a339ec0098cd6829f0bd430341038b9e0b52076c2d318e1017e0cf805e813f33fc0048c7a80bf0e4c02f80bf000e00f402f809f010203b41bd814f03e20c540a781f100321582076c31d00bd038e2168c650012335a04fc39300be02fc003809f009e00f4066c21503b608a464e409f80be02041c9805f017e001c01e825c811b1e54081405f811a03342e182a9011a03342e1809f00be03b40d38c22819b023402f80cd039e014e0298150819b017c21681a4811b02340fe809b87aa0f9c1dd80cd055216cc015808308d206cc071809a852b1ecc27a41fd80be07f414a437f8b8e34da0fec05f003606966a785c71a95023602f808d183a005c60d408d801a002c68f405f80be02341bf83a900a606940fe43a9811a0dfc02f8151034a32bc0088d5c86ff017c1bf8c47001635a21bfc5c711990bb632a8e1481f7164c6fe40dd98820024657405f811a03741bf805f00a60bb407184750b9e3cb400c8393007a404c09d80fb0aa90a3e2e38ee080bf0dfc06e808d07ce05441d483d10b860f5404d83bf094a020c23680b700be0a3a1e8c5cf1e5a005467b43a999aa00446c8437f81ba0b442e38c77001636ba168cc75001636aa06ec0dd05a20a8408f84f286f7173c0ce85cb031a00547ad42d18b9e191a06ec08d01ba170c15482d086a331cc0048ce685a3023406e85c305a2027e1ed809f019a0f441bf42d181da0a060d38c17002230ea0d3c009001632aa076c0ed087a00442e38c1481db0024005827e81bb023406e828106f6005416883a900a707c40e089710396069c1a882c50f2203b402943a99e46171c79042d182a2339a140c42d06f5037604680dd05020b441d48ef500323682168c151054b3bd400a8ce485030a9408f82d105020ea61c981f105eb00ac80942d182a205ac3ed4151838205444b888ef034d05ae00a818c81bb03740b5842d18f905ae005800f1b790376152811f01ba10b462640dd801e05aa046c08d01ba37dc2e38df481bb005c00680dd05a20bd462342d181c60b4217ac00d0b8e311206ec0170026006c23a83930a8203720adcc6100163632081c8051cf5023604681030232056c07185cf0751056e00b8013208d040e046810302b6003417a80e318ee171c63a42f5802e004c64d410382060232071c3d5019a0eec07182f4820702a429580171b42368c152811f1ad9023608183fd011a005c81b43fd8206006400d85cf1b19047e0a682f9023d040e08182af05b33cb42e38f2a855f006c0adce9b0b8e3a52081c1030782083401e815b0506004c681415b82b605ce2e38ea282b7171c0ad410382060e4c31183cd04420f0208fc5210471040e00a801b07ce00dc0a681030782149466685c70505040e1108e8b1d0e3a14290856e8103135c16c810280ab0e4c1ea83bf0102001c2368055124504662e785a2820702fc26b804f019a040c08c8173023d0876067821d02a506065408779031502e611a87ef005602e41578180825318a4094417d8a42101c17c87b10eea11740be431d89ae02fc18e8a2f0b2e142c0814265844216f4101822304ca2a021fcc5c304690fde2e182a887e71b1420285e8875f171c7444377805608c21b8c42f080d04562cb81148693189c1a441b9872606e202ec3af00b908fe1be823e80cb18a4032407b86e201ea157c4a50919036e2e880da810f0abc04340b3818202ca12ec37704b90c6e232857a857700ac18d403f831200fa054c2bb0151031616c83bd03160314017810283e72a040f980c687d70be4394840685cb0e4c80982e4879f0e4c32e43ad8016315a1d1c02b0ad109ce139815a834b172c0d243838036005c6d940af802e0034618403f807e02bc01b43458ba2) (ReplayFast.packedGroup 6 0x351a04dc02f009e0e4c7ff809a81733bac0f8802707260ec482b833f1e9a0be40ec80739dd63d2c2298e110ae216c403940a99c0207c46f840579dd607c474f4053805e0ae201ac3930056001c2d9802705de079437881dd0c2a0b8430883b70069013e027802f057200ac1c9901300ad013e017804f00a600bc013818b03823a7c75d81ad00463fc2029c5891dd5013e0158393202600bc0c4804e8087010c154802f004e010c1c9802b0b863ae480980131a19010e013802f05ee00bc0138f43003610dc75c402f8086039c0174043805e009c0218f3500ca04f2021c02f05520f541dd87ef077a0514149874f0732009c1c9901300ca02e402982dd0b96355402180a881733a0403ec01319b9019615485bb07aa0eec3f78293077a1d3c03e8a81031608ac07282f305be02e416240538b9600fc76240439d8a09ec23d402f879e010c01780c901a216f40f880c5024209d40298393157a01942de851d0b963cec24a801509de190c06a8cf080cb16f42ef851d00ca125400a84ef0c86335406ac3ff0d86084430240538b7a07c402940d1819200bc02180c501a210dc05080d50b963ce42a28f3a81ab3b8c2a28ee481a310dc02940c5805e3cac06285ae819300bc02180271e523cd406485bd03e204f2064c02707260dbc00a901319dd00be02180c901a2035409080f504ea03e401380a30ea60c3c3718257053e04ec03f802f137e115a06ac043018a032406880d701aa0e4c349830f0dc6172c7ae822d04ea048206ac3930d26147469d8ef705f20c3c37086e305ae04bc12d8dfd02960a7c105810681a30324062804301ea034406a82ef067a07ec2d085cb0ea6042400c8dd70a8a100422a84b70e2210bc6ec861f02fa377206ac0c90086031407a80d101f2009c05182ef0a3a1d4c18783d70dc21b8c08480eb05f204bc12d814b053e041c2c940d185f60bbc28e80d5067a07ec2d08753061e042437086e30b963d7417c822d025a03446db40d585de14743a9830f07ae1b8437181091dee0be411682d7025a37f42cd842f1b2603543e741098c4e1cec378824506360b8207ac0c501ae0e4c01380a3000e00f40b540d784860c52064c0c9018a035a054c0271f0e02a41168e1d0eee166c3d9837081af035c01380a30726172c80980151a21035e01380a3072600548098cdc819303140138eed004e07da062c437008501967728abd1dc5010e02180650726031404b8172818b009c00d8e928087019402180270146035c062851d01f2032407a82f9061e1b84371812f04b6052c14f81070036042207ac01b0032363a075ce0d0b3610bc1ae8da28193019406b801b0191035e032802701460e4c06280f90036035c011814281af010c03280c5003603e401380a3021a01cc6fc40c5804e028c1724073855a19a410e837d0726404c0f98a810232031403980f480cb009c021866500ca095408a811f1d5234bc73d82f9015237b40758ea70b360c3c2178d7f0dc61f3c06b825881d70be40758fa2823f045408f82fb061e1b84371835505f208b416b8fa104f20c1c2cd84dd085e36ec30f817c823f045418786e3071608b413c9038822b009c20640a98542047a032c027008619940328ea91d423a3469782f90ea60c3c37082d71bda008c08c4065804e010c3328115015201940098ce9028f00f4106406580ca3544086ca8105f20a7c086406580460e4c18786e3028e019416641478dc20b5c00982f91a0a04a626490128153010c08a82d9004e199409482ed0152353c31b8d5081eb03d401941298ea604660f984c906360312054c14d07ea02a47b04115804e3d546a48f290252008c70980a9865e047a021c043004e0e4c0548119022a051c7ff81e505e20e4c7ff82ef067a07ec37881a105b606c40a985d91d29054e04b82ef01f2042426e810703a20a7c12d87770f6600642a48d88821304246fa4147822a04641c68e7a8233045401f83c0822b010c0138393022902a60218027072602a476285cb1d0204567ff811103c902a6021802707263ffc0f28111003602a2088d01904460c8205cc3931502062c8098ab101ea116c18d8032808702e40a381530086032608c852a8087010c04b8115055a179c08880c90a8a3b3c2e38ed481930e4c0644111855a19a410e8097022a0442064c0970192404c00a8cce82230df41c98621079a1b6c23784fb022207ea0a9c1470172006c021411184460c0c0f081110652153c32f404385b2057401f8315055a19a410e830f0dc6010c0a985c7054e3d620a9c2a71ebd010e1d181530b8e05ec021415380260bf2064c2230cd203240a94147804e16a400d812881930c0c1f840b9817203240a382ae82e7006c00a90131985051e07c80970726006c0a1d013026f005465640c9826e02e606480270172147418786e302ba0bb416c8147028505760b98ea6828f00fc3db8793065e3bd20a1cd4d0cd63d7a064c62107460324157813701f2050c2e3801b1bed050e00d8df4826f009c09b85c700363b2209bc02700363b12064c393079a04a43a983d705da032417e80131d4d03263ed84c301ca03243a84129804e02e61338f5281533bb401f8ea08133006c00a8cc0810320542494027879e009a033c5cb1bb5019670c82f91bc9014e02983111dcd014e2e7828e80630d6c0b683530d11009e0c380270062))) (q (q (ReplayFast.packedGroup 6 0x172c75d81870b96016c7574061872e188c079405d804e00a42be805b80520d8a028c5d10c1d00a6028802900c20cdc03a402980c200a402d805d0b510186030805b0052009c06440618052016c076405d80a20cdc014805d1a7200a41bf405d805201740758eb507263a9c04b9013050501762e684750052014402e824d044637b409a803d026d01760148077006e017432584c3029a11fc3e1872d0a25017602882372016060c317807700ea00a401b816d00de0594155821d06fa0c042af806100ba0cb4195817f15a606bc299859f09c60c5c26181b280df060c3b180370986053403c81b9053e10b4074806f1d3d01e62168e9c80ef00a40c3880280eb01dc014807501da3ad203bc0750052200a037c6df061d00a6028802902aa0144014806f00ee12fc31880c1004e088c04584af00f20292045c02702160c7c0544079853601e203bc06f00a201dc01440798a9e14dc2ba80c680ef02cc03b81a28053006c01440778446011414285f70556098c067405b866e0142014c07700b600341c0800d08ee00340288079017a03bc014836708620da426089ad0b92323a03cc00d08e5016e0288a8103160cdc264822300b60acc0e282ff022e078413882070e16283c198859901ca2ac203bc01700ee36c402883370722004c0948d090b8e044203bc07500a2004c0a3833704e500a615b802904d101d6028807900de0402039cfd9005601d2037c05100b708dc160405180b6035425c805101aa01bc02d405180a2016c06a82a30032361c2e4805a80a3016c06a80770356022c1c88129006e01442dd8231066604543bb87b300e602aa03bc0d50116041c0d5805b1502062c01b829f0386037c03b863508620fac04e40df8c96037c2dd8a81053e088c076828d040e078417883270472096c302814d0eee0ffc6f882951bf1037e54082230ca608ac38580df0bba16642bf8a8c81bf19ec2e48ebb1da610c40be408b8116016c06a80de8117016c06a808b00a3014407640ab999200446c1408b81aa016c1d8808b020e016c06a83b101da04243a080ab0c71041e0a381068117022c076410780b60354083800908bd041e02d80d506bd037e1c885bb1ffe03b206ac14700b6005c009841080a30bcc02840ab8de20354048859f0b4e0f7401784c7069202aa06ac0df08c212a427085790be101ce218840680b7051c06a805b1d1e01cc75b8e2d05f22a04083829f1d56096c1f585210ee610bc40983390d59016e06a805b030e014c62b8009028e330a08ac03705f20b32088c0131a0d03560a380d501a104361cd8fa0821303e47ea4107808a267414283850426091c0c540d580b6061c0a380530379016e0c3807300b6088c0c5834706ea04aa045c7410de20e4406f808b1ffe0cd42a684c680e7132403981071d1e035400d8f2481ab01cc0838f2f04460354221410780e60e4c80981071986061c029800918ad041e1c9818700a6404c0de40f9805600044e3841702ea0fea057c01b020d01ce2648073015e0ad405783911b0200448098cc6815f061c02d8393000e00f40ed407381f2061c07c805b00e602ba07cc0f9002e00346174107802e36c207cc2230222079c01e80d081eb005c0068c3a81db1734075c5c91da1039e3d98faf01af00ac130851d059d035631381230869026e01582591f621ddc24887b3013503460098017193d03160628e9281931fec75a40c580ca3ae205ac03d016902e60698d7a816b0f6c210820909560c9403440a98b222754085409d8b9a3b5a04dc80907d900d604e809b001a0f9c129803505a902762e7809b801a0f9c129803501da01ce03283e704a600d4111818b150200dc0ea829f061e091c371815903c1019601380650bfa01941f38253006a026c01380731d01026e01385a900cb0194006802707ce094c01a824880cb0f9c1298035004e01940068c6a80cb01941f38253006a01ce111818b15020d1c15e837d134a091c1e2811c80cb00341f38253006a009c64285c7190d014e03280238086016c011858e8087014c021807300b6008c72581891c7207c42e084e50f363952039c05b0046009c7274065804603da02dc023006a03da02bc1cd028100d601a805387ee010e0118036806b010c0118035072600dc0a78015197900d62e58034808700d4011813e806b010c01a80270146008c1c99013009f005465b4043806a008c71d4035806a008c0f88036806b00d40118043006e38ec2e085bd1c8e1e6c7224043804610dc01b4035804600dc01384371c8100be280859f0169008e01780351e661754011802f006a0fa474880171b4d00d61c98023004e010c035802b2026170c01a802f076a004c0f54043805e0b2401ac023072600d4838802b055100d601183d5005e010c013804f00d6027416585bf0b7612dc01a80651e1e34fc0df8e00809f008c017806509f1008e021802f00463c9c04b8393202600546764023805e010c027802300a6015c1c98fff004e028c80985cb1ef6343c04d8dca80af00bc164802280a7014c011c04f008600bc013839300ae028c07c901300b602a403980231ffe365c66d8f0f0137125c17c842280e700bc027805b09f207c47f7405b8036015e0278043005e009c1d88eeb00ae07c405c8f4904f6026c19f8f4d05f208b403987770ee6008c34f88131c220a6416b8f4700b6) (ReplayFast.packedGroup 6 0x1dac457808508e2033c18282b3043e043c136818f03bd045601580050fa504460c380ea821b061c12980530f290096127802481131ecc7d7854901123ba2083c097001e034463340ed84621922052c0f3020e39f476d80ed1c7a029477f83a5005608d41718f04820f0e5c0a741019dbe025c76c40bb98ca02ec60540c9842a0324080410380c60a72080c0111815012e013804a81f7009c07cc2171e0903de6ca82791db503d61ef8ee881e703dc07a80eb01f203ec637804301e503ee00780091de602ac67140d181a2404a07bc0f701f33a1c00b8d9e81ef04246cf801119c503d60c380f3878e3c02075c5891dd603cc73f85c31e12172477c8d97055203aa079c0171b2d03ae0058c6881a316d430380eb07260342075c0eb07220f02076c01b1dd103ae2da81f1005102e605c8abc81cf005c02e40dd80c600fc02e40cb85ce0bac0cc40c9803a002c10a40a18b4e16641d08184808b01140ff834f01910256015800504d602b2047c3030611012e77085c91db50126024803f01410126031803f0179011e0318fa30eee039c7164035844e02b4047844903de02542b240219bfe03ac0108de91bfe094c021800d1881008607d80211c1a170c70285111ffe14ba010cdff030e37fc0138e030a2238040108e090b7e00d40238de8806b076401a40479bfe38140138e030a22170c0c38e010042171c70481d91c1500866ff8047004232ba023c0fb008e004c025402181f6032c3e7842f073e310400680491bd2008470340cb89323572024c0fb00920034025c5c31bd1011e02380151bf9011e02382a901b90126702851b0d8a032c6fe80ed195e101402487ab0fd219f41f985eb0ba607a40f6863f009637a2076c607001a37a2075c1871c01039677d80db8b923c4206ac52105f20432069c189002e0b1a068c0c50141031e0318162818b005c08840b38a3603da050c0630189027e22481b480c7018c0c380b280c7031c059806300a6027c0ce80d2813f02cc050809e816702cc063c3ab013d02ce05981008173000c03f40b3813e17041c881d901b502c60e48290813f02c40c3809f016602ac2e584411b6d02ce04f80b30172031c65080151b65031e2e580b1013e37646db8ca5092a02ea05cc0b10762027c1cc85c30b960ba40048ca4816702c404f802706ad02c6088809f8162027c303802b1fa902c604f81870ba2172c0088d06813f027c05885cb0ba23d941c9814e8163027c2e580111a1d027e00c809f00c602ac068409f813e172c03180b1004602ca058c5d10a75027e2e88063013e126405880b901da080c2de80630722048c1c7869313ca0a5c53483ff04ee13ca05cc0b1013e12642e885cb01d6018c0768123037618cc1ff841d04ee031c73440b180c602c405c80d181ca008c2e5854a817306741c885c31ffe00440c640b18162027c13e84990b96018c05c8023022e0c4c06840b98ba2172c7b6827d09320c4c05c40b18ba2172c03180b10046035204fc0eb00c6024c011809e81db106c02980f881d703b4055801901d503b6079810281d7174407540df8b8608c206ac06305a102c60318f2e815310b4058406380c618bc054830b01aa00ac138828703260b0a06ac62f0b6e00141ac40a9851607fc567409f81ea0454619406380c6019e2e086250b6e001400f406380c6019c1f383950ba2172c08380a90c561f4c015810907960bc40c380930792341c08880b90682108a033c18701d9018e04f80630232041c2e5811d0c1610cc06a839300ce1f4c06f874480cf0064033411d8032044208cc09f0232018e03186068233027c2e580ed0232170c0fe411987260aa43e98242813f10b407683930b96042404f85cf0b861f4c14040ed8ba2172c7a080db072212f2058cc79001636ca031c02b040200f41028a3501da018c0f1828701620d2a084c201007a11c4303802b0576078c076823f0211045e008800b1831045607a8011182503de28f80f682231744304410b850e276a033c5cf00cd041e08380f38b8603ca084c287019d041e07f8103804e04062e880f881ff00f409340f981f2327c00c8cf881f300540088db081eb002c0048ca281e7009c1cb834301b503be01382311c3503b62788201007a08142d981950936078c13782df038e293a075c027014d01fe101807f048215ca074c5cb030e3d12072c5cb09b103860c38f4281bf1004201815e81ab005468740d3820600240c6408984c226044f140218b861084108802113ca180404481d281a3344c0048c8881930894125858a818f05bc19e87ef01fd03162e585d11d5d01460ce85cf00a23ad205ec3cf00b902e62e88166816b002468740b39916002468a40ab8b86181a054c2c9030e036a052c5bb016902061cc80808147009c172409d804e031204cc0f502b5022e04c815080f3034410c402d805a03e201ac1890069010e1f3804280d7009c035407580523a0202dc06d00b5008e1f3802280e7009c051402981c200a2037c6250b7e08ca02ec05d00b600a411e405b80b600a403780751cfa061c6bd807300a6034a039ce7d072601cc01e80778022330203ac02900de016c73e83c1030e39fc745851b1af601d474385fb085e0e7c05c4075817216fc154406f80b6172c75785cb00de361c00c8ea280df01bc2e5807480631c4c018407587ce00dc0928d8680df)) (q (ReplayFast.packedGroup 6 0x7c350805901d6003c28d80010b9a0a9405c861f0b6e109c024884680130024002800107620034025803f01150036046804d0c31002600e800d0012002c009808d00ba00d46604013800a17043038c988023000400285bf07220ec402d400f800200ec06d40058076001406d8000800b001400783630001003e00280f3001e00443038013009e38ea009c607003e03ac28e805f092a13bc00a83ff00aa0f8404040118002007c07585bd0a620f642a28518801f170c30380250001001600b83e500030014000801100360062000c005005a006400f8001006e003c075875307aa00340098c0a8033000405e8004801f003c000803b00ea00b403e400f800a0004036801080030014000803b0312003c00c8d988003001401d801f0b860f3c03080530f4a0004085803910b1018600280190156085201cc393000e00e403380528033018400c801080c3170c30382a901910016030800519b1018601d8efb005a041c774403b803e03ac013803b00e6018403b8cd901fe029203bc03b004e0012039c03b004e17d47744069872e01a202ac01f01d6100402a8cc10406020202ac20104123a1201dc03b07be172400c8d9a80770f9401d80df002e0d8a01dc02700750006000805480db0004051406b80023f9201cc001007101a60009070800f00040034065800209ba02fc01101e9016e0ec803a807f013401dc7df081d00ae07d802b00763a2c2e1803f005a0d4201dc03b00573bdc78c802b1d16085c02f8f048057016c0c4802a80b7016c673405f87320624007405b804203e2017c4fd005d014605782b480970004068404580022ada021c06d00b900be2cb802e807f085c1548f048077004c0168ce6806b00040bc402d80020e92015c0131d15003e00883cf001d007e000825e801f0174010800f022200040158027003e127c00c8d6d057e3262015c3e700a602ec24b8c28804300041b2401180020d940e7400580223652000c00500420004013808500760d12000c02b004200140318027000208c40284001800a174400b8021004e001401f8dc91ade018c00080af00f20184034802d03ae371406a8dbe800b1324010804307ca011401080350056002c0258c55000a08d4745400580ba389c00280d900b603ac04f807680b701741f7842f00220cec660404b8086004402d83e28093020440a8ef0808b008426480850095010e2648027005603b201ac4c9006900ee1bb8020806b0084013802b0462005c07e4021800a03640614005804202fc00280350076018c02283b300863cfc03280e0808b00ec0318005004202fc04280451d2601cc1584045800a1284039803b000a008405f80928087174401dc021017e00142648085006a0404776807301c900d601a8005004202fc01d804300c60ac2021c4c9004202fc002803501c900ee01d80050992005c29f403b800a008405f801706ad00d6015803b006a01ac0c38005004202fc031808506f2027201dc4c90222008400284c9017e021429f8043001631aa01ac021017e001426482dc800b012426480050076008401a805d1d0606441d74035806a02ac022405b8056181a022c049000a1324042804500a6032201dc049006a0014264808501a6005c006803b00a630a2024c005030e018c002808500a6012405e8085001a0e9a024c00500c601240fa80bc80930214002805300c601240238037061e1b8c00685cb186a017c647404780c602f2022c187000900d601a8005030e021403180bd00a60db201ac4c9012e00d473d8d930056181c0e54035810a132401080bf02020434002c005002e029c26483e5008d001600280a70992011c0158607004b172466f80111b35001605384c9004a03ac02d8089008e025c0108085005600140008d7b00ba39ec04d8227015a1ddc2db832305e212d407985590e8226a4186842f02d21452012c021017e025401a80470992029c06081b703f20004050813900fe0084015804506e6032c01284df020a160c04840c1812e0f6201ac021017e00d2012c02b004a2132053c5d1008d026e26487b31f5e035c1e0405b80b6011a044c4c9008e1744298405b899202142e883c2808f13240238e3d1ade018c1ce4047812e132402380a71dd1011e264804700b6018c6ca80c1036d016e023802d00f1011e044804706c23aaa023c05b0112021401580050a3a026c062805d1d1e360402480ad1d6e0bc410780471d66076475a409b8992021473e8edb01ee34f425d809a80b7022402d84c9002e03146ca408989920214015800100c603ac76d8d9500fe3bfc044877701ce066c13a89f304b1039e03180c18402043a010c0852022008401580010182083470182310be5008604280e700c6132401040e7810a039a060c5d10182030e04280c281cf00a401080c3018300ac2e780ee804300846fd4095806a0172042c0850182039c04a80631b3200ac303801119b902560738085018202546cc801700e9025607380c1005600143e9809500ba173c00b8dd480d30f4c21084ab0412156c03440e781ce042401580050fa6018c2e781a68213039c04b80851dde00ac00285c70fa63bd2073c11501ce02146cd801700223a0c0848cde81cf045c031809501cd045e08a802b000a1f4c22641158b96045401585c9010a171c2b0800b1e060aa4638410f80223362042c0010052) (ReplayFast.packedGroup 4 0x24007800100c6061c00180530451000e00480210002000c03180cc800700040048005079e01bc00182a905960f5401687ef077600bc003800b0282058405b82510266046c1ba808702ed002e01685b3000201ec22d80330106044c0a4810300c9001e1c980070fde00b415485b3079e0004031819d043607741c4804500ad000e001800100c600241e7805d001a061c00285cb006e0164008862b010e00c400580b3002e067403180f11aca349c0cb81a88017323c0058ddc8023018c2e78098801b003400180111ba10036004800d000100462e5800080130024000801100c6004c02e804100d5004e0628000802300040318050801f002400780110c120002008c0170012003c0638000801f003c0088253004610b2008c253030e014c1cc80a8801f000400780e9030e00042e5825300a6320401680b4801f000402382530046172c098800d802e011a004c5d10001001603880dc8007000c000819d004e01a40ab4003804e000403180c500850006004800100061dac1118a81000a066c12781e0800b0004111836b00061dac0ff820300090026000820d0002088c01e80030002170c4b8841a800b033c1158000800700a4000c00500121704000802b0c0e1d0439580e300060c64058808f02e20e1a000c011000a00242e086070076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31732 : (runProg 6 (evenMask 217) (s31732,get4 s31732 0) p31732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h50 h51 h57 h67 h74 h77 h85 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31732 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u85 Z1127 85),Z5732,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1930,Z6688,Z1930,Z1930⟩,⟨(R Z2783 u117 117),Z7324,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z335,Z4875,Z335,Z335⟩,⟨Z1329,Z6012,Z1329,Z1329⟩,⟨Z2110,(R Z6857 u116 116),Z2110,Z2110⟩,⟨(R Z3046 u115 115),Z7494,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z560 u67 67),Z5146,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1499,(R Z6216 u74 74),Z1499,Z1499⟩,⟨(R u112 Z2275 112),Z6996,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7602,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5302,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z6400,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R Z7206 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3578,(R Z7818 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨(R u85 Z1186 85),Z5807,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1969,(R Z6742 u116 116),Z1969,Z1969⟩,⟨(R u113 Z2924 113),(R Z7385 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z365,Z5001,Z365,Z365⟩,⟨Z1374,Z6062,Z1374,Z1374⟩,⟨Z2159,(R Z6909 u74 74),Z2159,Z2159⟩,⟨Z3105,Z7524,Z3105,Z3105⟩⟩,⟨⟨Z621,Z5186,Z621,Z621⟩,⟨(R u96 Z1546 96),Z6260,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z7040 u74 74),Z2315,Z2315⟩,⟨Z3392,(R Z7622 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z967,Z5388,Z967,Z967⟩,⟨Z1750,Z6448,Z1750,Z1750⟩,⟨(R u112 Z2478 112),(R Z7225 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3653⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4240,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1232 96),Z5859,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2015 119),Z6766,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7416 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z452 65),Z5066,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z6108,Z1407,Z1407⟩,⟨Z2204,Z6946,Z2204,Z2204⟩,⟨(R Z3157 u117 117),Z7544,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z695,Z5235,Z695,Z695⟩,⟨(R u32 Z1579 32),(R Z6310 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R Z7101 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R Z7735 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z1018,Z5541,Z1018,Z1018⟩,⟨Z1818,Z6552,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7259 u74 74) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3697⟩⟩,⟨⟨⟨Z293,Z4775,Z293,Z293⟩,⟨Z1284,Z5951,Z1284,Z1284⟩,⟨(R u48 Z2050 48),Z6804,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2996,(R Z7451 u77 77),Z2996,Z2996⟩⟩,⟨⟨Z531,Z5110,Z531,Z531⟩,⟨(R u96 Z1445 96),(R Z6180 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,Z6966,Z2237,Z2237⟩,⟨Z3207,(R Z7582 u116 116),Z3207,Z3207⟩⟩,⟨⟨Z746,Z5262,Z746,Z746⟩,⟨(R u32 Z1629 32),(R Z6348 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z7178 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3528,Z7768,Z3528,Z3528⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5661,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1866,Z6618,Z1866,Z1866⟩,⟨Z2748,(R Z7286 u74 74),Z2748,Z2748⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3862,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u85 Z1131 85),Z5744,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1946,Z6717,Z1946,Z1946⟩,⟨(R u119 Z2822 119),Z7329,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z342,Z4904,Z342,Z342⟩,⟨Z1337,Z6032,Z1337,Z1337⟩,⟨Z2130,(R Z6869 u116 116),Z2130,Z2130⟩,⟨(R Z3051 u115 115),Z7499,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z565,Z5157,Z565,Z565⟩,⟨(R u85 Z1507 85),(R Z6228 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2285 112),Z7007,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7606 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z5306,Z883,Z883⟩,⟨(R u96 Z1655 96),Z6416,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z7210 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3613,Z7825,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,⟨Z1191,Z5812,Z1191,Z1191⟩,⟨Z1974,(R Z6751 u74 74),Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R Z7400 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z377,Z5027,Z377,Z377⟩,⟨Z1385,Z6072,Z1385,Z1385⟩,⟨Z2170,(R Z6914 u74 74),Z2170,Z2170⟩,⟨Z3121,Z7530,Z3121,Z3121⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5192,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z6274,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R Z7050 u74 74),Z2332,Z2332⟩,⟨Z3397,Z7690,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5414,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1760 u66 66),(R Z6512 u116 116),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2482 112),(R Z7241 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3660⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4620,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1241 96),Z5866,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2019 119),Z6778,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2982,(R Z7421 u77 77),Z2982,Z2982⟩⟩,⟨⟨Z472,Z5070,Z472,Z472⟩,⟨Z1411,Z6130,Z1411,Z1411⟩,⟨Z2212,Z6951,Z2212,Z2212⟩,⟨Z3165,Z7550,Z3165,Z3165⟩⟩,⟨⟨(R Z723 u74 74),Z5242,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1599 96),(R Z6320 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z7130,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,Z7745,Z3452,Z3452⟩⟩,⟨⟨Z1029,Z5597,Z1029,Z1029⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7264 u74 74),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3704⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4783,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1296,(R Z5964 u74 74),Z1296,Z1296⟩,⟨(R u112 Z2065 112),Z6810,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3004 51),(R (R Z7455 u77 77) u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5126,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),(R Z6192 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,Z6982,Z2241,Z2241⟩,⟨(R Z3233 u55 55),Z7588,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z767,Z5266,Z767,Z767⟩,⟨(R u32 Z1636 32),Z6366,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R Z7186 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3536,(R Z7776 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z1095,Z5686,Z1095,Z1095⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6632 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7307,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3868,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1140,Z5749,Z1140,Z1140⟩,⟨Z1954,Z6722,Z1954,Z1954⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7354,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z349 u67 67),Z4914,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1348,(R Z6042 u77 77),Z1348,Z1348⟩,⟨Z2136,Z6887,Z2136,Z2136⟩,⟨Z3073,Z7514,Z3073,Z3073⟩⟩,⟨⟨Z591,Z5164,Z591,Z591⟩,⟨(R u32 Z1521 32),Z6238,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2304,(R Z7016 u116 116),Z2304,Z2304⟩,⟨Z3326,(R Z7612 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z922,Z5310,Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6424,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2468 48),(R Z7216 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3885,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z5816,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,(R Z6756 u74 74),Z1990,Z1990⟩,⟨(R u113 Z2939 113),(R Z7404 u77 77),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z391,Z5057,Z391,Z391⟩,⟨Z1396,(R Z6080 u116 116),Z1396,Z1396⟩,⟨(R Z2186 u74 74),Z6922,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3141,Z7534,Z3141,Z3141⟩⟩,⟨⟨Z671,Z5217,Z671,Z671⟩,⟨(R u96 Z1560 96),Z6288,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,Z7086,Z2342,Z2342⟩,⟨Z3432,Z7703,Z3432,Z3432⟩⟩,⟨⟨Z993,Z5459,Z993,Z993⟩,⟨Z1765,Z6534,Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R Z7248 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3666⟩⟩,⟨⟨⟨Z267,Z4751,Z267,Z267⟩,⟨(R u96 Z1247 96),Z5871,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),(R Z6785 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,(R (R Z7438 u77 77) u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u2 Z476 2),Z5083,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u32 Z1420 32),Z6158,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,Z6956,Z2225,Z2225⟩,⟨Z3181,(R Z7555 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z737,Z5253,Z737,Z737⟩,⟨(R u96 Z1603 96),(R (R Z6328 u77 77) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),Z7136,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,Z7751,Z3460,Z3460⟩⟩,⟨⟨(R Z1039 u116 116),Z5630,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1845,(R Z6578 u116 116),Z1845,Z1845⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7272 u74 74) u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3715⟩⟩,⟨⟨⟨Z309,Z4840,Z309,Z309⟩,⟨(R Z1305 u81 81),Z5974,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2074 112),Z6816,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3026,(R (R Z7468 u77 77) u116 116),Z3026,Z3026⟩⟩,⟨⟨Z544,Z5138,Z544,Z544⟩,⟨Z1466,(R Z6200 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R Z6986 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3248 119),Z7592,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z773 u77 77),Z5284,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1643 96),(R Z6380 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R (R Z7194 u74 74) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3555,(R Z7785 u116 116),Z3555,Z3555⟩⟩,⟨⟨(R Z1116 u21 21),Z5701,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1899,(R Z6664 u116 116),Z1899,Z1899⟩,⟨Z2774,Z7312,Z2774,Z2774⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3872,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u85 Z1175 85),Z5760,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1959,Z6730,Z1959,Z1959⟩,⟨(R Z2865 u55 55),Z7361,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z354,Z4932,Z354,Z354⟩,⟨(R Z1357 u74 74),Z6050,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2146,(R Z6904 u74 74),Z2146,Z2146⟩,⟨Z3078,Z7519,Z3078,Z3078⟩⟩,⟨⟨(R Z613 u74 74),Z5178,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1532 32),Z6252,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z7026 u116 116),Z2311,Z2311⟩,⟨Z3337,Z7617,Z3337,Z3337⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5368,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z7220 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3632⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4148,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1218 32),Z5845,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,(R Z6761 u74 74),Z2004,Z2004⟩,⟨Z2959,(R Z7412 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z404,Z5061,Z404,Z404⟩,⟨Z1402,Z6094,Z1402,Z1402⟩,⟨Z2193,(R Z6936 u77 77),Z2193,Z2193⟩,⟨(R Z3152 u117 117),Z7539,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z679,Z5230,Z679,Z679⟩,⟨(R u32 Z1575 32),(R Z6298 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2346 u77 77),Z7093,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3437,(R Z7718 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z1010,Z5505,Z1010,Z1010⟩,⟨(R Z1812 u115 115),Z6544,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2553 113),(R Z7252 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩⟩,⟨⟨⟨Z283,Z4767,Z283,Z283⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5887 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6796,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2992,(R Z7444 u77 77),Z2992,Z2992⟩⟩,⟨⟨Z512,Z5097,Z512,Z512⟩,⟨(R u32 Z1431 32),(R Z6172 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z6962,Z2231,Z2231⟩,⟨Z3190,Z7578,Z3190,Z3190⟩⟩,⟨⟨Z741,Z5258,Z741,Z741⟩,⟨(R u96 Z1607 96),(R Z6340 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R Z7173 u74 74) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3500,(R Z7756 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u85 Z1071 85),Z5649,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1853,Z6598,Z1853,Z1853⟩,⟨Z2646,(R (R Z7280 u74 74) u116 116),Z2646,Z2646⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4870,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1315,Z5996,Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),Z6840,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3035,Z7490,Z3035,Z3035⟩⟩,⟨⟨Z551,Z5142,Z551,Z551⟩,⟨Z1485,(R Z6208 u74 74),Z1485,Z1485⟩,⟨(R u48 Z2261 48),Z6992,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3255 119),Z7597,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5293,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z6392,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R (R Z7199 u74 74) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3561,(R Z7806 u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u85 Z1122 85),Z5712,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1920 u117 117),(R Z6672 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2778,Z7319,Z2778,Z2778⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u85 Z1128 85),Z5733,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1931,Z6702,Z1931,Z1931⟩,⟨(R Z2784 u117 117),Z7325,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z336,Z4878,Z336,Z336⟩,⟨Z1330,Z6018,Z1330,Z1330⟩,⟨Z2113,Z6861,Z2113,Z2113⟩,⟨(R Z3047 u115 115),(R Z7495 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z562 u67 67),Z5147,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u85 Z1501 85),(R Z6222 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2279 112),Z6999,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7603,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5303,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z6406,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R Z7207 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3579,(R Z7820 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3877,Z159,Z159⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5808,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1971,Z6746,Z1971,Z1971⟩,⟨(R u113 Z2927 113),(R Z7386 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z366,Z5003,Z366,Z366⟩,⟨Z1375,Z6064,Z1375,Z1375⟩,⟨Z2162,(R Z6910 u74 74),Z2162,Z2162⟩,⟨Z3108,(R Z7525 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z622,Z5189,Z622,Z622⟩,⟨(R u96 Z1547 96),Z6264,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,(R Z7044 u74 74),Z2326,Z2326⟩,⟨Z3393,Z7632,Z3393,Z3393⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5389,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1752,Z6498,Z1752,Z1752⟩,⟨(R u112 Z2479 112),(R Z7226 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4512,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z5862,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z6772,Z2016,Z2016⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7417 u77 77) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5067,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1408,(R Z6110 u77 77),Z1408,Z1408⟩,⟨Z2205,Z6948,Z2205,Z2205⟩,⟨Z3158,Z7545,Z3158,Z3158⟩⟩,⟨⟨Z697,Z5236,Z697,Z697⟩,⟨(R u32 Z1580 32),(R Z6314 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z7105,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,Z7741,Z3447,Z3447⟩⟩,⟨⟨Z1021,Z5561,Z1021,Z1021⟩,⟨Z1821,Z6558,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z7260 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3699⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4779,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1286,Z5954,Z1286,Z1286⟩,⟨(R u112 Z2058 112),Z6805,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2997,(R Z7452 u77 77),Z2997,Z2997⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5116,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),(R Z6182 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,Z6968,Z2238,Z2238⟩,⟨Z3208,Z7583,Z3208,Z3208⟩⟩,⟨⟨Z747,Z5263,Z747,Z747⟩,⟨(R u32 Z1631 32),Z6352,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),(R Z7181 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3531,Z7769,Z3531,Z3531⟩⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5662,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R Z1869 u116 116),Z6624,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2749,(R Z7293 u77 77),Z2749,Z2749⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3863,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1133,Z5745,Z1133,Z1133⟩,⟨Z1948,Z6718,Z1948,Z1948⟩,⟨(R u119 Z2823 119),Z7330,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z346,Z4910,Z346,Z346⟩,⟨Z1338,(R Z6034 u74 74),Z1338,Z1338⟩,⟨Z2133,(R Z6871 u116 116),Z2133,Z2133⟩,⟨Z3052,Z7500,Z3052,Z3052⟩⟩,⟨⟨Z567,Z5160,Z567,Z567⟩,⟨(R u85 Z1510 85),(R Z6230 u74 74),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2286 112),Z7008,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7607,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z5307,Z894,Z894⟩,⟨(R u96 Z1656 96),Z6418,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z7212 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3614,(R Z7835 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R u119 Z1192 119),Z5813,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1975,(R Z6753 u74 74),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z7401 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z378,Z5028,Z378,Z378⟩,⟨Z1388,Z6074,Z1388,Z1388⟩,⟨Z2183,(R Z6915 u74 74),Z2183,Z2183⟩,⟨(R (R Z3130 u53 53) u57 57),Z7531,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5203,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z6276,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R Z7072 u77 77),Z2333,Z2333⟩,⟨Z3399,(R Z7691 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z989,Z5417,Z989,Z989⟩,⟨(R Z1761 u66 66),Z6514,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2483 112),(R (R Z7242 u74 74) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3661⟩⟩,⟨⟨⟨Z261,Z4720,Z261,Z261⟩,⟨(R u96 Z1242 96),Z5867,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2020 119),(R Z6780 u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2984,(R Z7434 u77 77),Z2984,Z2984⟩⟩,⟨⟨(R u2 Z473 2),Z5071,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1412,Z6132,Z1412,Z1412⟩,⟨Z2217,Z6952,Z2217,Z2217⟩,⟨Z3167,Z7551,Z3167,Z3167⟩⟩,⟨⟨Z724,Z5243,Z724,Z724⟩,⟨(R u96 Z1600 96),(R Z6322 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R Z7131 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,Z7746,Z3454,Z3454⟩⟩,⟨⟨Z1036,Z5601,Z1036,Z1036⟩,⟨Z1840,Z6570,Z1840,Z1840⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7266 u74 74) u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3706⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4821,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1299,Z5966,Z1299,Z1299⟩,⟨(R u112 Z2067 112),Z6811,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R Z7459 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z539,Z5127,Z539,Z539⟩,⟨(R u96 Z1456 96),(R Z6194 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6983,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,Z7589,Z3234,Z3234⟩⟩,⟨⟨Z768,Z5267,Z768,Z768⟩,⟨(R u32 Z1638 32),Z6370,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),(R (R Z7188 u74 74) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3540,Z7781,Z3540,Z3540⟩⟩,⟨⟨Z1112,Z5692,Z1112,Z1112⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6646,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7309,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3869,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1147,Z5750,Z1147,Z1147⟩,⟨Z1955,Z6724,Z1955,Z1955⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7355,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4915,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1354 u74 74),(R Z6044 u77 77),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2141,(R Z6895 u116 116),Z2141,Z2141⟩,⟨Z3074,Z7515,Z3074,Z3074⟩⟩,⟨⟨Z599,Z5167,Z599,Z599⟩,⟨(R u32 Z1522 32),Z6240,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,(R Z7022 u116 116),Z2305,Z2305⟩,⟨Z3331,Z7613,Z3331,Z3331⟩⟩,⟨⟨Z927,Z5311,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6428 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7217 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3886,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z5834,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,(R Z6757 u74 74),Z1992,Z1992⟩,⟨Z2942,(R (R Z7405 u77 77) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z392,Z5058,Z392,Z392⟩,⟨Z1397,Z6084,Z1397,Z1397⟩,⟨(R Z2187 u74 74),(R Z6926 u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3144,Z7536,Z3144,Z3144⟩⟩,⟨⟨Z676,Z5221,Z676,Z676⟩,⟨(R u96 Z1561 96),Z6290,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2343 u77 77),Z7087,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3433,(R Z7706 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z999,Z5476,Z999,Z999⟩,⟨(R u51 Z1771 51),Z6536,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2508 113),(R Z7249 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3668⟩⟩,⟨⟨⟨Z276,Z4757,Z276,Z276⟩,⟨Z1254,Z5872,Z1254,Z1254⟩,⟨(R u48 Z2035 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2989,(R Z7439 u77 77),Z2989,Z2989⟩⟩,⟨⟨(R u2 Z477 2),Z5087,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1425 32),Z6160,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,Z6957,Z2226,Z2226⟩,⟨Z3182,(R Z7556 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z738,Z5254,Z738,Z738⟩,⟨(R u96 Z1604 96),(R Z6330 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z7139 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3462,Z7752,Z3462,Z3462⟩⟩,⟨⟨(R Z1040 u116 116),Z5635,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1846,(R Z6580 u116 116),Z1846,Z1846⟩,⟨(R u51 Z2633 51),(R Z7273 u74 74),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3716⟩⟩,⟨⟨⟨Z310,Z4848,Z310,Z310⟩,⟨(R Z1306 u81 81),Z5980,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2076 112),Z6817,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3029,(R (R Z7476 u77 77) u116 116),Z3029,Z3029⟩⟩,⟨⟨Z545,Z5139,Z545,Z545⟩,⟨Z1476,(R Z6202 u74 74),Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6987,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u119 Z3251 119),Z7594,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z774 u77 77),Z5287,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1644 96),Z6382,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R (R Z7195 u74 74) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3557,(R Z7786 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R Z1119 u21 21),Z5704,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1901,(R Z6666 u116 116),Z1901,Z1901⟩,⟨Z2775,Z7313,Z2775,Z2775⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3873,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5785,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1960,(R Z6731 u74 74),Z1960,Z1960⟩,⟨Z2866,Z7368,Z2866,Z2866⟩⟩,⟨⟨Z356,Z4933,Z356,Z356⟩,⟨(R Z1358 u74 74),Z6052,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2153,(R Z6906 u74 74),Z2153,Z2153⟩,⟨Z3101,Z7520,Z3101,Z3101⟩⟩,⟨⟨(R Z614 u74 74),Z5183,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),Z6254,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z7028,Z2312,Z2312⟩,⟨Z3339,(R Z7618 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5371,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,Z6442,Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R (R Z7221 u74 74) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4172,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z5849,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,(R Z6762 u74 74),Z2007,Z2007⟩,⟨Z2962,(R Z7413 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z405,Z5062,Z405,Z405⟩,⟨Z1403,Z6098,Z1403,Z1403⟩,⟨Z2201,(R Z6937 u77 77),Z2201,Z2201⟩,⟨(R Z3153 u117 117),(R Z7540 u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z680,Z5232,Z680,Z680⟩,⟨(R u32 Z1576 32),(R Z6300 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2347 u77 77),Z7097,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3439,(R Z7720 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z1015,Z5508,Z1015,Z1015⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6546 u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2554 113),(R Z7254 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩⟩,⟨⟨⟨Z287,Z4769,Z287,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5895 u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6798,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2993,(R Z7445 u77 77),Z2993,Z2993⟩⟩,⟨⟨Z518,Z5100,Z518,Z518⟩,⟨(R u32 Z1432 32),(R (R Z6174 u74 74) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z6963,Z2232,Z2232⟩,⟨Z3191,Z7579,Z3191,Z3191⟩⟩,⟨⟨Z742,Z5259,Z742,Z742⟩,⟨(R u96 Z1608 96),(R Z6342 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z7174 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3510,(R Z7757 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u85 Z1076 85),Z5650,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1857,Z6604,Z1857,Z1857⟩,⟨Z2647,(R (R Z7281 u74 74) u116 116),Z2647,Z2647⟩,Z3758⟩⟩,⟨⟨⟨Z329,Z4871,Z329,Z329⟩,⟨Z1316,Z5998,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6842 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3038,Z7491,Z3038,Z3038⟩⟩,⟨⟨Z554,Z5143,Z554,Z554⟩,⟨(R Z1488 u21 21),(R (R Z6210 u74 74) u116 116),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2269 112),Z6993,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,Z7598,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5296,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z6394,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R Z7202 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3564,(R Z7807 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u85 Z1124 85),Z5720,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1922 u117 117),Z6680,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2780,Z7321,Z2780,Z2780⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1129 85),Z5738,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1934,Z6712,Z1934,Z1934⟩,⟨(R Z2785 u117 117),(R Z7326 u116 116),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z340,Z4900,Z340,Z340⟩,⟨Z1333,Z6020,Z1333,Z1333⟩,⟨Z2116,(R Z6863 u116 116),Z2116,Z2116⟩,⟨(R Z3049 u115 115),Z7496,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z5152,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u85 Z1503 85),(R Z6224 u74 74),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2280 112),Z7000,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7604,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5304,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z6408,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R Z7208 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3589,(R Z7821 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5809,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1972,(R (R Z6749 u74 74) u77 77),Z1972,Z1972⟩,⟨(R u113 Z2928 113),Z7391,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z372,Z5007,Z372,Z372⟩,⟨Z1376,Z6066,Z1376,Z1376⟩,⟨Z2164,(R (R Z6911 u74 74) u116 116),Z2164,Z2164⟩,⟨Z3109,Z7528,Z3109,Z3109⟩⟩,⟨⟨Z628,Z5190,Z628,Z628⟩,⟨(R u96 Z1548 96),(R Z6270 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R Z7045 u74 74),Z2327,Z2327⟩,⟨Z3394,Z7688,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5410,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1755,Z6500,Z1755,Z1755⟩,⟨(R u112 Z2480 112),(R Z7239 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3656⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4536,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u96 Z1236 96),Z5864,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2017 119),(R Z6773 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2978,(R Z7418 u77 77),Z2978,Z2978⟩⟩,⟨⟨(R u2 Z470 2),Z5068,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1409,(R Z6112 u77 77),Z1409,Z1409⟩,⟨Z2208,Z6949,Z2208,Z2208⟩,⟨Z3163,(R Z7546 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5239,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1581 32),(R Z6316 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z7128,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3449,(R Z7742 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z1023,Z5583,Z1023,Z1023⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,⟨(R Z2574 u116 116),(R Z7262 u74 74),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3701⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4781,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1290,Z5956,Z1290,Z1290⟩,⟨(R u112 Z2061 112),Z6808,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2998,(R Z7453 u77 77),Z2998,Z2998⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5120,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),(R Z6184 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,Z6969,Z2239,Z2239⟩,⟨Z3210,Z7585,Z3210,Z3210⟩⟩,⟨⟨Z748,Z5264,Z748,Z748⟩,⟨(R u32 Z1632 32),Z6358,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),(R (R Z7182 u74 74) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3533,(R Z7770 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5671,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R Z1870 u116 116),Z6626,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2750,(R Z7297 u77 77),Z2750,Z2750⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3864,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1134,Z5746,Z1134,Z1134⟩,⟨Z1950,Z6720,Z1950,Z1950⟩,⟨(R u119 Z2833 119),Z7331,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4912,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1340,(R Z6036 u74 74),Z1340,Z1340⟩,⟨Z2134,(R Z6872 u116 116),Z2134,Z2134⟩,⟨Z3054,Z7512,Z3054,Z3054⟩⟩,⟨⟨Z588,Z5162,Z588,Z588⟩,⟨(R Z1515 u77 77),(R Z6232 u74 74),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2287 112),Z7009,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7610,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5308,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z6420,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z7213 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3615,(R Z7842 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z186,Z3882,Z186,Z186⟩,⟨(R u119 Z1193 119),Z5814,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1976,(R Z6754 u74 74),Z1976,Z1976⟩,⟨(R u113 Z2936 113),(R Z7402 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,Z5053,Z379,Z379⟩,⟨Z1394,Z6076,Z1394,Z1394⟩,⟨(R Z2184 u74 74),Z6918,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7532,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5211,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z6282,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,Z7082,Z2335,Z2335⟩,⟨Z3424,Z7695,Z3424,Z3424⟩⟩,⟨⟨Z990,Z5453,Z990,Z990⟩,⟨(R Z1762 u66 66),Z6516,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2484 112),(R Z7243 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3663⟩⟩,⟨⟨⟨Z262,Z4732,Z262,Z262⟩,⟨(R u96 Z1244 96),Z5868,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2022 119),(R Z6783 u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2985,(R Z7435 u77 77),Z2985,Z2985⟩⟩,⟨⟨(R u2 Z474 2),Z5072,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1414 32),(R Z6148 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2223,(R Z6953 u116 116),Z2223,Z2223⟩,⟨Z3179,(R Z7552 u116 116),Z3179,Z3179⟩⟩,⟨⟨Z735,Z5245,Z735,Z735⟩,⟨(R u96 Z1601 96),(R Z6324 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),Z7134,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,Z7747,Z3455,Z3455⟩⟩,⟨⟨(R Z1037 u116 116),Z5603,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1843,Z6574,Z1843,Z1843⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7267 u74 74),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3708⟩⟩,⟨⟨⟨Z300,Z4829,Z300,Z300⟩,⟨(R Z1302 u81 81),Z5968,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2071 112),(R Z6812 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,(R Z7460 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z541,Z5133,Z541,Z541⟩,⟨(R u96 Z1457 96),(R Z6196 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6984,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3235 u55 55),Z7590,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z771 u77 77),Z5272,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1640 32),Z6374,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),(R (R Z7189 u74 74) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3542,(R Z7782 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z1114,Z5697,Z1114,Z1114⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6648,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2771,Z7310,Z2771,Z2771⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3870,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1148,Z5751,Z1148,Z1148⟩,⟨Z1956,(R Z6725 u116 116),Z1956,Z1956⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7356 u116 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4916,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1355,Z6046,Z1355,Z1355⟩,⟨Z2144,(R Z6901 u74 74),Z2144,Z2144⟩,⟨Z3075,(R Z7516 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z600,Z5172,Z600,Z600⟩,⟨(R u32 Z1523 32),Z6244,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,(R Z7024 u116 116),Z2308,Z2308⟩,⟨Z3333,Z7615,Z3333,Z3333⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5312,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2472 112),(R Z7218 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4016,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z5837,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1999,(R (R Z6758 u74 74) u116 116),Z1999,Z1999⟩,⟨Z2946,(R Z7409 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z401,Z5059,Z401,Z401⟩,⟨Z1400,Z6090,Z1400,Z1400⟩,⟨(R Z2188 u74 74),(R Z6932 u77 77),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3147,Z7537,Z3147,Z3147⟩⟩,⟨⟨Z677,Z5222,Z677,Z677⟩,⟨(R u32 Z1573 32),(R Z6294 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2344 u77 77),Z7088,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3434,(R Z7712 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z1005,Z5479,Z1005,Z1005⟩,⟨(R (R Z1787 u3 3) u33 33),Z6538,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2509 113),(R Z7250 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3670⟩⟩,⟨⟨⟨Z277,Z4759,Z277,Z277⟩,⟨(R (R Z1275 u9 9) u17 17),Z5879,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),Z6793,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2990,(R Z7441 u77 77),Z2990,Z2990⟩⟩,⟨⟨Z478,Z5091,Z478,Z478⟩,⟨(R u32 Z1426 32),Z6164,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6960,Z2229,Z2229⟩,⟨Z3184,Z7564,Z3184,Z3184⟩⟩,⟨⟨Z739,Z5256,Z739,Z739⟩,⟨(R u96 Z1605 96),(R Z6332 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R Z7152 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3465,Z7753,Z3465,Z3465⟩⟩,⟨⟨(R Z1041 u116 116),Z5644,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1848,Z6590,Z1848,Z1848⟩,⟨(R u51 Z2637 51),(R Z7276 u74 74),(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3719⟩⟩,⟨⟨⟨Z320,Z4850,Z320,Z320⟩,⟨Z1307,Z5990,Z1307,Z1307⟩,⟨Z2083,(R Z6833 u116 116),Z2083,Z2083⟩,⟨Z3031,(R (R Z7477 u77 77) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z548,Z5140,Z548,Z548⟩,⟨Z1479,(R Z6204 u74 74),Z1479,Z1479⟩,⟨(R u48 Z2259 48),Z6989,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3252 119),Z7595,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z775,Z5289,Z775,Z775⟩,⟨(R u96 Z1645 96),Z6384,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7196 u74 74) u77 77) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3559,(R Z7797 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R Z1120 u21 21),Z5706,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1906,(R Z6668 u116 116),Z1906,Z1906⟩,⟨Z2776,(R Z7314 u116 116),Z2776,Z2776⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u119 Z1181 119),Z5788,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1967,Z6734,Z1967,Z1967⟩,⟨(R Z2892 u116 116),(R Z7377 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z357,Z4935,Z357,Z357⟩,⟨(R Z1359 u74 74),Z6058,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2154,(R Z6907 u74 74),Z2154,Z2154⟩,⟨(R Z3103 u116 116),Z7522,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z616,Z5184,Z616,Z616⟩,⟨(R u32 Z1534 32),Z6256,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z7029,Z2313,Z2313⟩,⟨Z3341,(R Z7620 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z936,Z5372,Z936,Z936⟩,⟨(R (R Z1733 u33 33) u50 50),Z6444,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z7222 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4212,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u32 Z1221 32),Z5850,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2009 119),(R Z6763 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2965,(R Z7414 u77 77),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z5064,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z6100,Z1404,Z1404⟩,⟨Z2202,(R (R Z6940 u77 77) u116 116),Z2202,Z2202⟩,⟨(R Z3155 u117 117),Z7541,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z690,Z5233,Z690,Z690⟩,⟨(R u32 Z1577 32),(R Z6306 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z7098,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3443,(R Z7721 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z1016,Z5537,Z1016,Z1016⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6548 u116 116),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2555 113),(R Z7255 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩⟩,⟨⟨⟨Z288,Z4771,Z288,Z288⟩,⟨Z1281,(R Z5930 u116 116),Z1281,Z1281⟩,⟨(R u48 Z2047 48),(R Z6800 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2994,(R Z7446 u77 77),Z2994,Z2994⟩⟩,⟨⟨Z519,Z5101,Z519,Z519⟩,⟨(R u96 Z1440 96),(R (R Z6176 u74 74) u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z6964,Z2235,Z2235⟩,⟨Z3192,Z7580,Z3192,Z3192⟩⟩,⟨⟨Z743,Z5260,Z743,Z743⟩,⟨(R u32 Z1627 32),(R Z6344 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R Z7175 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3512,(R Z7758 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u85 Z1082 85),Z5652,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1859,(R Z6606 u116 116),Z1859,Z1859⟩,⟨Z2648,(R (R Z7282 u74 74) u116 116),Z2648,Z2648⟩,Z3759⟩⟩,⟨⟨⟨Z330,Z4873,Z330,Z330⟩,⟨Z1317,Z6004,Z1317,Z1317⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6846,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7492,Z3041,Z3041⟩⟩,⟨⟨Z557,Z5144,Z557,Z557⟩,⟨(R Z1490 u21 21),(R (R Z6212 u74 74) u116 116),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),Z6994,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,(R Z7599 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5297,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z6396,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R Z7204 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3566,Z7809,Z3566,Z3566⟩⟩,⟨⟨(R u85 Z1125 85),Z5723,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1923 u117 117),Z6684,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2781 u117 117),Z7322,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3861,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u85 Z1130 85),Z5743,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1943,(R Z6714 u74 74),Z1943,Z1943⟩,⟨(R u119 Z2821 119),Z7327,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z341,Z4903,Z341,Z341⟩,⟨Z1335,Z6030,Z1335,Z1335⟩,⟨Z2122,Z6867,Z2122,Z2122⟩,⟨(R Z3050 u115 115),Z7498,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z5156,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1505,(R Z6226 u74 74),Z1505,Z1505⟩,⟨(R u112 Z2281 112),(R Z7003 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7605,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5305,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z6414,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R (R Z7209 u74 74) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3595,(R Z7822 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5810,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1973,(R Z6750 u74 74),Z1973,Z1973⟩,⟨(R u113 Z2930 113),(R Z7398 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z374,Z5024,Z374,Z374⟩,⟨Z1380,Z6070,Z1380,Z1380⟩,⟨Z2167,(R Z6912 u74 74),Z2167,Z2167⟩,⟨Z3115,Z7529,Z3115,Z3115⟩⟩,⟨⟨Z634,Z5191,Z634,Z634⟩,⟨(R u96 Z1549 96),(R Z6272 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R (R Z7047 u74 74) u116 116),Z2329,Z2329⟩,⟨Z3395,Z7689,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5411,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1759,Z6504,Z1759,Z1759⟩,⟨(R u112 Z2481 112),(R Z7240 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3658⟩⟩,⟨⟨⟨Z247,Z4604,Z247,Z247⟩,⟨(R u96 Z1238 96),Z5865,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2018,Z6777,Z2018,Z2018⟩,⟨Z2979,(R Z7420 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z471,Z5069,Z471,Z471⟩,⟨Z1410,Z6120,Z1410,Z1410⟩,⟨Z2209,Z6950,Z2209,Z2209⟩,⟨Z3164,Z7549,Z3164,Z3164⟩⟩,⟨⟨(R Z721 u77 77),Z5240,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1582 32),(R Z6318 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),Z7129,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,Z7743,Z3451,Z3451⟩⟩,⟨⟨Z1027,Z5586,Z1027,Z1027⟩,⟨Z1828,Z6562,Z1828,Z1828⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7263 u74 74),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3703⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4782,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1292,(R Z5962 u74 74),Z1292,Z1292⟩,⟨(R u112 Z2064 112),Z6809,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,(R Z7454 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5122,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),(R Z6190 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,Z6970,Z2240,Z2240⟩,⟨Z3211,Z7586,Z3211,Z3211⟩⟩,⟨⟨Z749,Z5265,Z749,Z749⟩,⟨(R u32 Z1633 32),Z6362,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z7183 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3534,Z7775,Z3534,Z3534⟩⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5679,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1871,(R Z6630 u116 116),Z1871,Z1871⟩,⟨Z2754,(R (R Z7301 u77 77) u116 116),Z2754,Z2754⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3866,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1138,Z5748,Z1138,Z1138⟩,⟨Z1951,Z6721,Z1951,Z1951⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7343,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4913,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1342,Z6040,Z1342,Z1342⟩,⟨Z2135,(R Z6873 u116 116),Z2135,Z2135⟩,⟨Z3055,Z7513,Z3055,Z3055⟩⟩,⟨⟨Z590,Z5163,Z590,Z590⟩,⟨(R u32 Z1520 32),(R Z6236 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z7010 u116 116),Z2295,Z2295⟩,⟨Z3324,Z7611,Z3324,Z3324⟩⟩,⟨⟨Z920,Z5309,Z920,Z920⟩,⟨(R u96 Z1658 96),Z6422,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R Z7214 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3616⟩⟩,⟨⟨⟨Z187,Z3884,Z187,Z187⟩,⟨(R u32 Z1203 32),Z5815,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,(R Z6755 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2937 113),(R Z7403 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z380,Z5056,Z380,Z380⟩,⟨Z1395,(R Z6078 u116 116),Z1395,Z1395⟩,⟨(R Z2185 u74 74),Z6919,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3132,(R Z7533 u116 116),Z3132,Z3132⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5213,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z6284,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z7085,Z2338,Z2338⟩,⟨Z3430,(R Z7699 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z992,Z5455,Z992,Z992⟩,⟨(R Z1763 u66 66),Z6528,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2485 112),(R Z7246 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3665⟩⟩,⟨⟨⟨Z263,Z4733,Z263,Z263⟩,⟨(R u96 Z1245 96),Z5870,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,(R Z6784 u77 77),Z2025,Z2025⟩,⟨Z2987,(R Z7437 u77 77),Z2987,Z2987⟩⟩,⟨⟨Z475,Z5077,Z475,Z475⟩,⟨(R u32 Z1419 32),Z6152,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,Z6954,Z2224,Z2224⟩,⟨Z3180,(R Z7554 u116 116),Z3180,Z3180⟩⟩,⟨⟨Z736,Z5247,Z736,Z736⟩,⟨(R u96 Z1602 96),(R (R Z6326 u77 77) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),Z7135,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,(R Z7748 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z1038 u116 116),Z5624,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1844,Z6576,Z1844,Z1844⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7269 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3710⟩⟩,⟨⟨⟨Z308,Z4836,Z308,Z308⟩,⟨(R Z1304 u81 81),(R Z5970 u77 77),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2073 112),Z6815,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R (R Z7462 u77 77) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z542,Z5137,Z542,Z542⟩,⟨(R u96 Z1458 96),(R Z6198 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6985,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3236 u55 55),(R Z7591 u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z772 u77 77),Z5280,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6378 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R (R Z7193 u74 74) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3553,(R Z7784 u116 116),Z3553,Z3553⟩⟩,⟨⟨Z1115,Z5700,Z1115,Z1115⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6656 u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2773,Z7311,Z2773,Z2773⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3871,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1173 u55 55),Z5752,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1957,Z6729,Z1957,Z1957⟩,⟨(R Z2864 u55 55),Z7360,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z353,Z4926,Z353,Z353⟩,⟨(R Z1356 u74 74),Z6048,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2145,(R Z6903 u74 74),Z2145,Z2145⟩,⟨Z3077,Z7517,Z3077,Z3077⟩⟩,⟨⟨(R Z612 u74 74),Z5173,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1531 32),Z6250,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,(R Z7025 u116 116),Z2310,Z2310⟩,⟨Z3335,Z7616,Z3335,Z3335⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5362,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7219 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4124,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z5844,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),(R Z6759 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2958,(R Z7410 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z403,Z5060,Z403,Z403⟩,⟨Z1401,Z6092,Z1401,Z1401⟩,⟨Z2189,(R Z6933 u77 77),Z2189,Z2189⟩,⟨Z3150,Z7538,Z3150,Z3150⟩⟩,⟨⟨Z678,Z5224,Z678,Z678⟩,⟨(R u32 Z1574 32),(R Z6296 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u77 77),(R Z7089 u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3436,Z7713,Z3436,Z3436⟩⟩,⟨⟨Z1008,Z5480,Z1008,Z1008⟩,⟨Z1796,Z6542,Z1796,Z1796⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7251 u74 74) u116 116),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3672⟩⟩,⟨⟨⟨Z282,Z4763,Z282,Z282⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5883,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6795,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R Z7442 u77 77),Z2991,Z2991⟩⟩,⟨⟨(R u2 Z479 2),Z5093,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1430 32),(R Z6170 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z6961,Z2230,Z2230⟩,⟨Z3189,Z7566,Z3189,Z3189⟩⟩,⟨⟨Z740,Z5257,Z740,Z740⟩,⟨(R u96 Z1606 96),(R Z6338 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R Z7161 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3488,(R Z7754 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u85 Z1070 85),Z5645,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1851,Z6594,Z1851,Z1851⟩,⟨Z2645,(R (R Z7278 u74 74) u116 116),Z2645,Z2645⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4854,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1311,Z5992,Z1311,Z1311⟩,⟨Z2084,Z6837,Z2084,Z2084⟩,⟨Z3032,(R (R Z7478 u77 77) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z550,Z5141,Z550,Z550⟩,⟨Z1482,(R Z6206 u74 74),Z1482,Z1482⟩,⟨(R u48 Z2260 48),Z6990,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3254 119),Z7596,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z777,Z5292,Z777,Z777⟩,⟨(R u96 Z1646 96),Z6390,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R (R Z7197 u74 74) u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3560,(R Z7803 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z1121,Z5707,Z1121,Z1121⟩,⟨(R Z1918 u117 117),(R Z6670 u116 116),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2777,Z7318,Z2777,Z2777⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3875,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u85 Z1185 85),Z5801,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1968,Z6738,Z1968,Z1968⟩,⟨(R u113 Z2921 113),(R Z7383 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z4984,Z359,Z359⟩,⟨Z1360,Z6060,Z1360,Z1360⟩,⟨Z2156,(R Z6908 u74 74),Z2156,Z2156⟩,⟨(R Z3104 u116 116),Z7523,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z617 u74 74),Z5185,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z6258,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z7039 u74 74),Z2314,Z2314⟩,⟨Z3384,(R Z7621 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5381,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1749,Z6446,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R Z7224 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4236,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1229 96),Z5852,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,Z6765,Z2014,Z2014⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7415 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z5065,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R Z6104 u74 74),Z1406,Z1406⟩,⟨Z2203,(R Z6944 u77 77),Z2203,Z2203⟩,⟨(R Z3156 u117 117),Z7543,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z694,Z5234,Z694,Z694⟩,⟨(R u32 Z1578 32),(R Z6308 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z7099,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,Z7734,Z3445,Z3445⟩⟩,⟨⟨Z1017,Z5540,Z1017,Z1017⟩,⟨(R (R Z1817 u67 67) u115 115),Z6550,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2556 113),(R Z7257 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩⟩,⟨⟨⟨Z289,Z4773,Z289,Z289⟩,⟨Z1283,Z5934,Z1283,Z1283⟩,⟨(R u48 Z2048 48),Z6803,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2995,(R (R Z7447 u77 77) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z522,Z5104,Z522,Z522⟩,⟨(R u96 Z1444 96),(R Z6178 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R Z6965 u116 116),Z2236,Z2236⟩,⟨Z3206,Z7581,Z3206,Z3206⟩⟩,⟨⟨Z745,Z5261,Z745,Z745⟩,⟨(R u32 Z1628 32),(R Z6346 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z7177 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3515,Z7766,Z3515,Z3515⟩⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z5658,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z1865 u116 116),(R Z6608 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2734,(R Z7284 u74 74),Z2734,Z2734⟩,Z3760⟩⟩,⟨⟨⟨Z334,Z4874,Z334,Z334⟩,⟨Z1327,(R Z6008 u116 116),Z1327,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6850 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,Z7493,Z3044,Z3044⟩⟩,⟨⟨(R Z559 u67 67),Z5145,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u85 Z1497 85),(R Z6214 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2274 112),(R Z6995 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7600,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5298,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z6398,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R Z7205 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3572,Z7810,Z3572,Z3572⟩⟩,⟨⟨(R u85 Z1126 85),Z5727,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1924,Z6686,Z1924,Z1924⟩,⟨(R Z2782 u117 117),Z7323,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31732 ok31732)
