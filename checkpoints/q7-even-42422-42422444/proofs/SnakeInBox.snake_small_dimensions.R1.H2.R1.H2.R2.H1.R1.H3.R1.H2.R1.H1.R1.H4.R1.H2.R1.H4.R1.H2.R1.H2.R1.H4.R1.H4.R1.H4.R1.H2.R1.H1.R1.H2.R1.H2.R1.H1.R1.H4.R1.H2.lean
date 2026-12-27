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
private def s28081 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8043564121643404345360) (lf 1204363) (lf 1204363)) (node (lf 64325255864371) (lf 1157560353292206088) (lf 64325255864371) (lf 64325255864371)) (node (lf 185823505580115) (lf 891810587452260364) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 9076861042636729712710) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 936836693155233928) (lf 8043600157037493141532) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 17247830042) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 882787994900316182) (lf 16711885013) (lf 16711885013)) (lf 17114816703)) (node (node (lf 10478164998020239958028) (lf 8043708244528061857822) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564857) (lf 1126010968322555978) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 111057654333466) (lf 17114587295) (lf 17114587295)) (lf 3162419)) (node (node (lf 11745468555) (lf 8043708259921224646714) (lf 11745468555) (lf 11745468555)) (node (lf 120410282221707) (lf 9002758780282980319240) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127393965) (lf 9002893904764476096550) (lf 139104127393965) (lf 139104127393965)) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 7526974227183351070744) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443154597) (lf 141301337702412) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 108858631045132) (lf 121510330785989) (lf 121510330785989)) (lf 136905775554745)) (node (node (lf 14295670941) (lf 9298077833243826683932) (lf 14295670941) (lf 14295670941)) (node (lf 4094124085) (lf 1157554857613033508) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 6567788570245471715350) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 999903581619609750) (lf 9371765736944066543656) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630403) (lf 1157562559026380908) (lf 1630403) (lf 1630403)) (node (lf 1810649) (lf 9224119724561060380708) (lf 1810649) (lf 1810649)) (lf 3473729)) (node (node (lf 15906349229) (lf 9372081006510169096264) (lf 15906349229) (lf 15906349229)) (node (lf 121509793849541) (lf 1098953083654569992) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132188794928) (lf 945847188192903206) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3244411))) (node (node (node (lf 42333143965709) (lf 8043699234030272217112) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642841239) (lf 1157540562485264398) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 137447141605388) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1144052860663513306)) (node (node (lf 118209782161559) (lf 8043555122140730982430) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 1098969579348983846) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 891795196571336726) (lf 8389369941) (lf 8389369941)) (lf 3375385)) (node (node (lf 125905692598437) (lf 9298077842039919706156) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839118407) (lf 6051171642093026263048) (lf 5839118407) (lf 5839118407)) (node (lf 15906676901) (lf 9002902910864219226148) (lf 15906676901) (lf 15906676901)) (lf 3342667)) (node (node (lf 12819226791) (lf 9372081014206750490710) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 90162369609740) (lf 14027448519) (lf 14027448519)) (node (lf 2007157) (lf 9076680887656518287410) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 927828394321764490) (lf 8855148809891132719132) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639543) (lf 1098966829831716886) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 7453232281387094294542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792886373586534460)) (node (node (lf 119307280507017) (lf 9150404802561591132190) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 141300398358596) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1125990074983677978) (lf 6376087631) (lf 6376087631)) (lf 3359007)) (node (node (lf 57727112241161) (lf 8043618185729653817398) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 74773770223624) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 9076897052742051069988) (lf 1941613) (lf 1941613)) (lf 3539287)) (node (node (lf 11879653521) (lf 141296371073032) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 90166933094412) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 9224281871739832057924) (lf 139104664461493) (lf 139104664461493)) (lf 6715299469142098378768)))) (node (node (node (node (lf 106505) (lf 7527109330774125920272) (lf 106505) (lf 106505)) (node (lf 11363716799950966136882) (lf 10804740108) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8043744303020015894674) (lf 1098976173398310924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310192311) (lf 9224480033421971603530) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237139) (lf 7600896313666168111132) (lf 1237139) (lf 1237139)) (node (lf 67624193450035) (lf 141303619682330) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711884953) (lf 1062931982679490582) (lf 16711884953) (lf 16711884953)) (lf 2105473)) (node (node (lf 34636696870935) (lf 8043744273325080887326) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 1157559258746617938) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 135247849914394) (lf 761945) (lf 761945)) (lf 3309875)) (node (node (lf 11678351498) (lf 9150566947541339553850) (lf 11678351498) (lf 11678351498)) (node (lf 981897982089117834) (lf 7748434226463977652232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399170220) (lf 7748524314949199642662) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3309941))) (node (node (node (lf 110512261177481) (lf 6862900447727854010392) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638307680279) (lf 141303082745868) (lf 34638307680279) (lf 34638307680279)) (node (lf 16443416787) (lf 1126008766681628684) (lf 16443416787) (lf 16443416787)) (lf 1153058410180837560)) (node (node (lf 116560313417874) (lf 8043744272225569259548) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094074925) (lf 1125990077601628196) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 7748380190965030502422) (lf 138003676356811) (lf 138003676356811)) (lf 3211535)) (node (node (lf 270367) (lf 9371846801737359360040) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 738665108095467528) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 7748434241857140441124) (lf 1777873) (lf 1777873)) (lf 3178821)) (node (node (lf 1433647) (lf 9298140910026889052236) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 747675606019325964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153054011597390000) (lf 9224317884044176670758) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3375485))) (node (node (node (lf 1171471) (lf 9372080980121890029592) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 1157560353694859278) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 675618016410648590) (lf 135804250415303) (lf 135804250415303)) (lf 1144052310303523002)) (node (node (lf 819742003801809042) (lf 8855220868584682405918) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341807) (lf 891810593559330866) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 8707773012386257649686) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 125356406538405) (lf 9371765740242601426990) (lf 125356406538405) (lf 125356406538405)) (node (lf 117661167575234) (lf 9076437670186895654920) (lf 117661167575234) (lf 117661167575234)) (node (lf 1099008066820014244) (lf 909817291662245924) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457359)) (node (node (lf 3288702993) (lf 9372063002007264231514) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 108856348983308) (lf 13893198023) (lf 13893198023)) (node (lf 68727329169461) (lf 909824988243640370) (lf 68727329169461) (lf 68727329169461)) (lf 981891931620196380))) (node (node (node (lf 1187857) (lf 6862945485923151052828) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 90170758299674) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 7748515294555805351950) (lf 8120901719) (lf 8120901719)) (lf 139105067180253)) (node (node (lf 32437673631771) (lf 7527109338470707314718) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 945864784204152902) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 909818389160312858) (lf 6376054815) (lf 6376054815)) (lf 3309861)) (node (node (lf 101716168335525) (lf 8043699250522946633782) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 7305649318299359805448) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 7453286337776762372134) (lf 68726792233005) (lf 68726792233005)) (lf 3408225)) (node (node (lf 168228903354419) (lf 882794046778015752) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948559) (lf 1125990074983677964) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618382004) (lf 1062957271447568452) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7526974222785304559632)))) (node (node (node (node (lf 565261) (lf 9298077826646756917264) (lf 565261) (lf 565261)) (node (lf 12685058227) (lf 91270269943820) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 945863679390810124) (lf 1744981) (lf 1744981)) (node (lf 1144050661371592886) (lf 1126015363751673938) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14161207443) (lf 8855274910680699322396) (lf 14161207443) (lf 14161207443)) (node (lf 12685107379) (lf 141304022384666) (lf 12685107379) (lf 12685107379)) (node (lf 52232909840411) (lf 7231862349700968775702) (lf 52232909840411) (lf 52232909840411)) (lf 1056881)) (node (node (lf 52231030431771) (lf 9371927861033094037534) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 141303619682408) (lf 1515697) (lf 1515697)) (node (lf 1056849) (lf 7231871364596804927524) (lf 1056849) (lf 1056849)) (lf 3506485)) (node (node (lf 59926403915789) (lf 9372026955618059157562) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 9076680864566774104072) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174932143) (lf 9076689888258703278118) (lf 16174932143) (lf 16174932143)) (lf 3408249))) (node (node (node (lf 109962438246537) (lf 8043492068447412797464) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633159703) (lf 137449758998540) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 1098989367538040844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727731871803)) (node (node (lf 47830836387863) (lf 9371927859933582409756) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 891803996489564198) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 9076545764274534137878) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3440913)) (node (node (lf 1319071) (lf 9371927866530652176424) (lf 1319071) (lf 1319071)) (node (lf 125908377215173) (lf 891787497707765768) (lf 125908377215173) (lf 125908377215173)) (node (lf 1712289) (lf 7453367401470543560740) (lf 1712289) (lf 1712289)) (lf 3457353)) (node (node (lf 1450159) (lf 9298276018015710412876) (lf 1450159) (lf 1450159)) (node (lf 1062970472097464516) (lf 1062927584632881164) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 1125991174495862822) (lf 16443662515) (lf 16443662515)) (lf 3473789))) (node (node (node (lf 43433863667727) (lf 6641539521041959993372) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 1157516373765963798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068499) (lf 7305649321597894688782) (lf 135804653068499) (lf 135804653068499)) (lf 68727732084797)) (node (node (lf 963870386419851410) (lf 8043591150937750011934) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 97867340251186) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1107967979624923158) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 100617059377319) (lf 8043708253324154880046) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 7231799291609604079624) (lf 40136939708425) (lf 40136939708425)) (node (lf 974919) (lf 945846088681275428) (lf 974919) (lf 974919)) (lf 3277139)) (node (node (lf 7583703057) (lf 9372081032898448162936) (lf 7583703057) (lf 7583703057)) (node (lf 14966972615) (lf 135247849275404) (lf 14966972615) (lf 14966972615)) (node (lf 139104664576181) (lf 1062947375842918450) (lf 139104664576181) (lf 139104664576181)) (lf 1144021519950659638))) (node (node (node (lf 26939175854089) (lf 8043555121041219354652) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 97867339808794) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9224254820455253835790) (lf 8120901705) (lf 8120901705)) (lf 9445872510601273245884)) (node (node (lf 1270064574955225115) (lf 8043618172535514284062) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1056831) (lf 1157554859894734918) (lf 1056831) (lf 1056831)) (node (lf 14967070927) (lf 1098969576328445978) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 97318121808009) (lf 9371927874227233570870) (lf 97318121808009) (lf 97318121808009)) (node (lf 972891882211803272) (lf 9076536749378697986056) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104396091621) (lf 9002812839971183280166) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)) (node (node (lf 133602945179827) (lf 945844441561317384) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432081) (lf 909818389160312844) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 9076897070334237114436) (lf 2023543) (lf 2023543)) (lf 6862900443329807499280)))) (node (node (node (node (lf 4899086345) (lf 9372080975723843518480) (lf 4899086345) (lf 4899086345)) (node (lf 12416622757) (lf 107762944606220) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 1107993268392067084) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440393817) (lf 1126035154961088616) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14295670931) (lf 8043681221830785957916) (lf 14295670931) (lf 14295670931)) (node (lf 138001528610995) (lf 909817295487451172) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694811) (lf 738672809240461334) (lf 67626072694811) (lf 67626072694811)) (lf 2105585)) (node (node (lf 86441664369572614550798358) (lf 9298275992726942973982) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 141304022384744) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 747687705076613156) (lf 1827033) (lf 1827033)) (lf 3350935)) (node (node (lf 11879686309) (lf 9371864833728054919240) (lf 11879686309) (lf 11879686309)) (node (lf 59928551661581) (lf 945830695518486536) (lf 59928551661581) (lf 59928551661581)) (node (lf 16107815086) (lf 8707773021182350671910) (lf 16107815086) (lf 16107815086)) (lf 3506553))) (node (node (node (lf 1663115) (lf 9371765728147973521432) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 141296773840910) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 1062964968028782604) (lf 65426781003799) (lf 65426781003799)) (lf 140204713140467)) (node (node (lf 1252047979033067543) (lf 8043537107742221467678) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107357) (lf 1157540564095877158) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 7748515298953851863062) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 1351717) (lf 9371765739143089799212) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 1062924286097981448) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990851) (lf 9224254832549881741348) (lf 1990851) (lf 1990851)) (lf 3195211)) (node (node (lf 1433767) (lf 9372081009808703979598) (lf 1433767) (lf 1433767)) (node (lf 52232104534031) (lf 891795194289242124) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846315731) (lf 7305793456577180106802) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 113810124955787) (lf 7600770212876601507868) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651826838) (lf 909815645481811990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 9076536752677232869390) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658419804)) (node (node (lf 10330573028833030774792) (lf 7822239229252087496734) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 1107983375673507890) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 909817289648668698) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 12215238823) (lf 8043618184630142189620) (lf 12215238823) (lf 12215238823)) (node (lf 99135754527527676485877768) (lf 9224047651573859532808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032745) (lf 1062939679261524004) (lf 8121032745) (lf 8121032745)) (lf 3424597)) (node (node (lf 16174686383) (lf 141301337702433) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 882795691481792524) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 7748524331441874059332) (lf 139104933028021) (lf 139104933028021)) (lf 1144031966183538774))) (node (node (node (lf 44533509398537) (lf 6862999529118679597084) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622837) (lf 111061479538714) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 1098956382189453326) (lf 14564384969) (lf 14564384969)) (lf 14093889002893577273406)) (node (node (lf 33537051025421) (lf 9371783745845017919518) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 111061479784522) (lf 1056825) (lf 1056825)) (node (lf 17114587351) (lf 909834881834975258) (lf 17114587351) (lf 17114587351)) (lf 3522861)) (node (node (lf 828755251310133384) (lf 8043681238323460374586) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 181425459003467) (lf 7453232278088559411208) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507057627309) (lf 7453367402570055188518) (lf 132507057627309) (lf 132507057627309)) (lf 3309933)) (node (node (lf 1089971177462849682) (lf 1157554855733985288) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 1098969576328445964) (lf 1728595) (lf 1728595)) (node (lf 140204444672243) (lf 1062958370959196230) (lf 140204444672243) (lf 140204444672243)) (lf 7895918111459421437968))))) (node (node (node (node (node (lf 1597579) (lf 7527091316375616405520) (lf 1597579) (lf 1597579)) (node (lf 64325524299827) (lf 88520215609356) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505596499) (lf 909824986230177804) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421719) (lf 945866979402203210) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 936845490254913678) (lf 9371765730346996776988) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 33539064487963) (lf 129753177489434) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368537) (lf 909809593067192342) (lf 14564368537) (lf 14564368537)) (lf 17114783967)) (node (node (lf 120958896832669) (lf 8855364983772758523934) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564849) (lf 115459526295634) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 1107996566926999578) (lf 778333) (lf 778333)) (lf 3195187)) (node (node (lf 12550774923) (lf 8043735281518988918842) (lf 12550774923) (lf 12550774923)) (node (lf 981897982156300482) (lf 9076545756577952743432) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1135039063399366860) (lf 9076680881059448520742) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 7895909108658213191704) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857885867424759972) (lf 10805379084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804051) (lf 1062958370958917644) (lf 14832804051) (lf 14832804051)) (lf 1153058410315284696)) (node (node (lf 98966516727954) (lf 9371864809538799108124) (lf 98966516727954) (lf 98966516727954)) (node (lf 4094124077) (lf 1157559255659610148) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 7231871356900223533078) (lf 138003542139083) (lf 138003542139083)) (lf 3514795)) (node (node (lf 999903581619609742) (lf 8043618178033072422952) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 639585914816921608) (lf 1663171) (lf 1663171)) (node (lf 1810641) (lf 7231925407792333471780) (lf 1810641) (lf 1810641)) (lf 3506497)) (node (node (lf 130304007577765) (lf 9371900864724097204300) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 1107960283043528712) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161131920359472) (lf 8707809049979369701414) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3277179))) (node (node (node (lf 42334217707533) (lf 9298077831044803428376) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 141296774479886) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 1099008059235991564) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663513274)) (node (node (lf 118208171532435) (lf 6862972508620426952734) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 1157559255793827878) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 8707754997987748134934) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 125906229502117) (lf 9371864818334892130348) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 6124958618387998687240) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 9076689887159191650340) (lf 16443547845) (lf 16443547845)) (lf 3457357)) (node (node (lf 11745419407) (lf 9298239996915272777818) (lf 11745419407) (lf 11745419407)) (node (lf 114912858267791) (lf 91262015455244) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 7748524321546269409330) (lf 68727597867093) (lf 68727597867093)) (lf 918841536031588368))) (node (node (node (lf 927837190414786698) (lf 9150296715071022415900) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639449) (lf 1157559254720086038) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 7748380186566983991310) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105067245805)) (node (node (lf 12416393353) (lf 9297978755151535980574) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 1157554859760517188) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 801731996492808218) (lf 8523604059) (lf 8523604059)) (lf 3408159)) (node (node (lf 57727112224777) (lf 9371783759039157452854) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 6125057697579801018376) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 9224480012531250675748) (lf 68727060930637) (lf 68727060930637)) (lf 3359067)) (node (node (lf 16174686377) (lf 725162012505718792) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1062939679260966924) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 945863680867319876) (lf 139104664330421) (lf 139104664330421)) (lf 7895891089861657165840)))) (node (node (node (node (lf 303113) (lf 8043618164838932889616) (lf 303113) (lf 303113)) (node (lf 11363716799950966136868) (lf 17247191052) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8929188018558074372242) (lf 1107983372787269644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144050661371822294) (lf 1062964968028962898) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1466515) (lf 7822257242551085383708) (lf 1466515) (lf 1466515)) (node (lf 67624193450011) (lf 135250735710234) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 1098960780235325462) (lf 1794139) (lf 1794139)) (lf 1056895)) (node (node (lf 52228882915351) (lf 8855419026968287068190) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548465) (lf 1108000967859552338) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 137447141605402) (lf 761937) (lf 761937)) (lf 3326259)) (node (node (lf 12483657866) (lf 9298140900131284402234) (lf 12483657866) (lf 12483657866)) (node (lf 1679437) (lf 801715507442368520) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 891803992664358950) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342709))) (node (node (node (lf 110512261243017) (lf 7379409281792660979736) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239992635415) (lf 134151224066060) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368581) (lf 945866977925742604) (lf 14564368581) (lf 14564368581)) (lf 2056315)) (node (node (lf 116560313417880) (lf 8855419025868775440412) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074909) (lf 1157562554194542628) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 747680008495218710) (lf 138003407855819) (lf 138003407855819)) (lf 3293455)) (node (node (lf 270365) (lf 9298077839840896450600) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 747672307484426248) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105561) (lf 801730900605157412) (lf 2105561) (lf 2105561)) (lf 3227973)) (node (node (lf 1360121175547961358) (lf 9371927886321861476428) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 990906280989769924) (lf 882783596853706764) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577896691) (lf 1062940778773151782) (lf 16577896691) (lf 16577896691)) (lf 3391869))) (node (node (node (lf 25840603766799) (lf 6198817663272125448220) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322663) (lf 738678859641421846) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 747675606019424270) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 963857191877664914) (lf 9150368773764572102686) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341791) (lf 1157533967831318578) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 945838392099880982) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 125356406571173) (lf 8043618181331607306286) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661570228418) (lf 675614712641273864) (lf 117661570228418) (lf 117661570228418)) (node (lf 974953) (lf 9002920925262728740900) (lf 974953) (lf 974953)) (lf 3162451)) (node (node (lf 7583703085) (lf 9372081016405773746266) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 111055640674316) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675405039931916340) (lf 9076707909254282559538) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 878304192522305566))) (node (node (node (lf 9346855575561) (lf 8043537106642709839900) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 141298250317850) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 882783599270068238) (lf 5973401625) (lf 5973401625)) (lf 9445872513900345131196)) (node (node (lf 50029859676187) (lf 7600896314765679738910) (lf 50029859676187) (lf 50029859676187)) (node (lf 516157) (lf 1157540566243360838) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 945847186716147738) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 92919941079177) (lf 9371864823832450269238) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211819716) (lf 7453223270889304653832) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1639378441600868396) (lf 7748434242956652068902) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3440993)) (node (node (lf 168229171789875) (lf 1157532865501102088) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448465) (lf 801731996492808204) (lf 14027448465) (lf 14027448465)) (node (lf 9150688575524852891828) (lf 1098986069003403332) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043483056850111528976)))) (node (node (node (node (lf 565285) (lf 9371864802941729341456) (lf 565285) (lf 565285)) (node (lf 12148170917) (lf 141298384551948) (lf 12148170917) (lf 12148170917)) (node (lf 51132995625029) (lf 107759119400972) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050111280234678) (lf 9076861049233799479378) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14161436819) (lf 9150422815860589019164) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 1157516374705487908) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195803) (lf 7305649325995941199894) (lf 67626341195803) (lf 67626341195803)) (lf 2105599)) (node (node (lf 34636696838159) (lf 9150666011339979096094) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 135250735710312) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 7305658340891777351716) (lf 663585) (lf 663585)) (lf 3506487)) (node (node (lf 59927477723149) (lf 9298276008120105762874) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 9224254817156718952456) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114456239) (lf 9224263840848648126502) (lf 17114456239) (lf 17114456239)) (lf 3424633))) (node (node (node (lf 109962438312073) (lf 8855148807692109463576) (lf 109962438312073) (lf 109962438312073)) (node (lf 93696104730989123407757334) (lf 141304022384652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1107996566926999564) (lf 1761367) (lf 1761367)) (lf 69827243499579)) (node (node (lf 47832447000599) (lf 9372026939125384740892) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 1157533967026012198) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 9224119716864478986262) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3457297)) (node (node (lf 1319069) (lf 9372026945722454507560) (lf 1319069) (lf 1319069)) (node (lf 8412670172896167502018) (lf 909801896485683208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445732885817342951584) (lf 7748515306650433257508) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490121)) (node (node (lf 11879702695) (lf 9372062994310682837068) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472298815684) (lf 738672804676943884) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846348531) (lf 9003074048749571244070) (lf 16846348531) (lf 16846348531)) (lf 3506557))) (node (node (node (lf 1216014783430770703) (lf 6715326497336932417564) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9076653869361651925158) (lf 801729254424723478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 7748371179367729233934) (lf 122609976631447) (lf 122609976631447)) (lf 68727732019261)) (node (node (lf 1253401) (lf 6863008537417445982238) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 141299190399026) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 747687700647411738) (lf 14832804045) (lf 14832804045)) (lf 3293467)) (node (node (lf 100067236446375) (lf 9372026949020989390894) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729259986953) (lf 7748308125674411048968) (lf 57729259986953) (lf 57729259986953)) (node (lf 974887) (lf 8707809048879858073636) (lf 974887) (lf 974887)) (lf 3293523)) (node (node (lf 11879702701) (lf 10805583884) (lf 11879702701) (lf 11879702701)) (node (lf 13893165199) (lf 137447140966412) (lf 13893165199) (lf 13893165199)) (node (lf 134706483601589) (lf 1098976173398753330) (lf 134706483601589) (lf 134706483601589)) (lf 981891933633462330))) (node (node (node (lf 44531361898505) (lf 9297933718055750565916) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622839) (lf 141299189956634) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 891790798524825614) (lf 5973286937) (lf 5973286937)) (lf 2089087)) (node (node (lf 1270064576834273307) (lf 8855274911780210950174) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 499769) (lf 1107994370789785670) (lf 499769) (lf 499769)) (node (lf 17114587355) (lf 1107976775717404698) (lf 17114587355) (lf 17114587355)) (lf 3391789)) (node (node (lf 101716168319113) (lf 9372026953419035902006) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 6567788562548890320904) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 9076599816266155704358) (lf 132507057823917) (lf 132507057823917)) (lf 3539297)) (node (node (lf 102816619585683) (lf 1157540562082611208) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948553) (lf 945847186716147724) (lf 16174948553) (lf 16174948553)) (node (lf 8523817079) (lf 9224480030123436720196) (lf 8523817079) (lf 8523817079)) (lf 7379409277394614468624)))) (node (node (node (node (lf 4899151881) (lf 5829873772398985314328) (lf 4899151881) (lf 4899151881)) (node (lf 134702591025317) (lf 108862456250380) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230532) (lf 1126007667169984524) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 113643749955258445950812216)) (node (node (lf 12147990681) (lf 7600977378459460927516) (lf 12147990681) (lf 12147990681)) (node (lf 16845889723) (lf 945846092506480676) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 9002749780780306956310) (lf 67626072629275) (lf 67626072629275)) (lf 3318163)) (node (node (lf 86441664369572614550798350) (lf 9372080983420424912926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 1157559260491448428) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 8707610890496253411364) (lf 1827025) (lf 1827025)) (lf 3375425)) (node (node (lf 15906250925) (lf 9371909869724328706120) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947084) (lf 8707809033486695284744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654084542638) (lf 9002920926362240368678) (lf 139654084542638) (lf 139654084542638)) (lf 3539321))) (node (node (node (lf 1946296333) (lf 7527109335172172431384) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669479) (lf 1157516373229092878) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907479) (lf 129749620686860) (lf 65427317907479) (lf 65427317907479)) (lf 139105067229371)) (node (node (lf 1252047979033116695) (lf 6715389548831227346974) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091067) (lf 91270270484518) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 882787997316579350) (lf 6241869901) (lf 6241869901)) (lf 3227927)) (node (node (lf 3020234789) (lf 7527109346167288709164) (lf 3020234789) (lf 3020234789)) (node (lf 1026937276964839618) (lf 1098953083653816328) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16242213058) (lf 7453376408669798318116) (lf 16242213058) (lf 16242213058)) (lf 3244363)) (node (node (lf 1564847) (lf 9372026969911710318676) (lf 1564847) (lf 1564847)) (node (lf 100948774286038799349235726) (lf 909809593067159564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315699) (lf 7453367409167124955186) (lf 16846315699) (lf 16846315699)) (lf 3408255))) (node (node (node (lf 113811198697611) (lf 7822131141761518780444) (lf 113811198697611) (lf 113811198697611)) (node (lf 9076653868811560468630) (lf 141297311350806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 6567788565847425204238) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792889672658419772)) (node (node (lf 10268893321) (lf 7896026205547059920926) (lf 10268893321) (lf 10268893321)) (node (lf 12819325103) (lf 1157560356110778418) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 945846087204503578) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 747672307484540936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1098968476817358884) (lf 66528037642313) (lf 66528037642313)) (lf 3473749)) (node (node (lf 11879686313) (lf 17247830049) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 891802890870751244) (lf 7583965261) (lf 7583965261)) (node (lf 136905641205941) (lf 891820485338775620) (lf 136905641205941) (lf 136905641205941)) (lf 1144046259834699888))) (node (node (node (lf 82209907429036952849072140) (lf 8043591149838238384156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 115459526115354) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 1107963581578412046) (lf 16711885015) (lf 16711885015)) (lf 14093889002893308837950)) (node (node (lf 51129237069837) (lf 7896107270340352737310) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056817) (lf 141300801011786) (lf 1056817) (lf 1056817)) (node (lf 14967038111) (lf 107759119400986) (lf 14967038111) (lf 14967038111)) (lf 3359023)) (node (node (lf 828759099802173576) (lf 8043699252721969889338) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 181425459019851) (lf 7748380183268449107976) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104127590605) (lf 7748515307749944885286) (lf 139104127590605) (lf 139104127590605)) (lf 3285391)) (node (node (lf 1089973376486105234) (lf 1098966828892192776) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 50033618231379) (lf 1107976775717404684) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538359) (lf 1098987168515031110) (lf 136905775538359) (lf 136905775538359)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 1597587) (lf 7896026197850478526480) (lf 1597587) (lf 1597587)) (node (lf 64324987412517) (lf 88520752545804) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 97863514603532) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310421687) (lf 1098989367538286666) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7674638256168252850312) (lf 7379535384781250838556) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624059232283) (lf 141303082745882) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 945838390623027222) (lf 16711885001) (lf 16711885001)) (lf 17114783935)) (node (node (lf 1302559) (lf 9150512888952648220702) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 141301337882706) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 115455700910106) (lf 778329) (lf 778329)) (lf 3227955)) (node (node (lf 12550791307) (lf 8043744288718243676218) (lf 12550791307) (lf 12550791307)) (node (lf 927853687049044106) (lf 9224119709167897591816) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1135039063399366828) (lf 9224254833649393369126) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 8043483061248158040088) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 17247830028) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1098987168514752524) (lf 134704470319301) (lf 134704470319301)) (lf 9445854497302812229816)) (node (node (lf 116558702772370) (lf 8043708243428550230044) (lf 116558702772370) (lf 116558702772370)) (node (lf 4094124061) (lf 1107975679092113444) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 7305658333195195957270) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 9297996775047603634216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 675614712372756488) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 7305712384087305895972) (lf 2105565) (lf 2105565)) (lf 3522881)) (node (node (lf 130304812884133) (lf 8855419052257054507084) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1125974681821446152) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279994892218925104) (lf 9002956955159259398182) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309947))) (node (node (node (lf 5167620109) (lf 9371864807339775852568) (lf 5167620109) (lf 5167620109)) (node (lf 135801968418983) (lf 1098966829294845966) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1108015258624950284) (lf 135804250415315) (lf 135804250415315)) (lf 1144052860663316666)) (node (node (lf 118209782145171) (lf 7600842271570151194654) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 1157560355305472038) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 9076689879462610255894) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 98967590600869) (lf 9372026947921477763116) (lf 98967590600869) (lf 98967590600869)) (node (lf 963883583378350274) (lf 7231763262812585050120) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16443547813) (lf 9224263839749136498724) (lf 16443547813) (lf 16443547813)) (lf 3490125)) (node (node (lf 3288719377) (lf 9372026973210245202010) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 97859890528268) (lf 14027448463) (lf 14027448463)) (node (lf 68727597867061) (lf 891810589734125618) (lf 68727597867061) (lf 68727597867061)) (lf 878288799225069596))) (node (node (node (lf 927837191354318991) (lf 9297870667660967264284) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639541) (lf 1157560354231730198) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 747675610448707598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139105067245789)) (node (node (lf 14563877001) (lf 9371765731446508404766) (lf 14563877001) (lf 14563877001)) (node (lf 17114325175) (lf 1157559257807093828) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 882796790993436698) (lf 6376087583) (lf 6376087583)) (lf 3490079)) (node (node (lf 89464347826477860678565896) (lf 7896107283534492270646) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125705) (lf 6567779555349635563528) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 7231925408891845099558) (lf 68727060930605) (lf 68727060930605)) (lf 3318163)) (node (node (lf 16174686353) (lf 88519813054472) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 1098968476816801804) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513108) (lf 9076743947946906239044) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 5829873768000938803216)))) (node (node (node (node (lf 565257) (lf 7896125277042280857616) (lf 565257) (lf 565257)) (node (lf 12416622771) (lf 90170758299660) (lf 12416622771) (lf 12416622771)) (node (lf 8929206032956583854226) (lf 891820483057057804) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144050661371822262) (lf 1098993765584797778) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1728659) (lf 7896044218846057807900) (lf 1728659) (lf 1728659)) (node (lf 67623924949019) (lf 141303753916442) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398212635) (lf 6125057705276382412822) (lf 51133398212635) (lf 51133398212635)) (lf 1056893)) (node (node (lf 34636696870927) (lf 9150566932148176764958) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 141303082745960) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 1126035154961088538) (lf 729169) (lf 729169)) (lf 3391797)) (node (node (lf 12483674250) (lf 9371927876426256826426) (lf 12483674250) (lf 12483674250)) (node (lf 44535388921925) (lf 7453367386077380771848) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114734799) (lf 8707755006783841157158) (lf 17114734799) (lf 17114734799)) (lf 3252619))) (node (node (node (lf 92369178460297) (lf 7600770210677578252312) (lf 92369178460297) (lf 92369178460297)) (node (lf 65424633258023) (lf 141303619682316) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804037) (lf 111057654333452) (lf 14832804037) (lf 14832804037)) (lf 69827377979483)) (node (node (lf 1237015) (lf 9150566931048665137180) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 801732003941990438) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 8707610882799672016918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375377)) (node (node (lf 270361) (lf 9371864816135868874792) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 801715503818178568) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 9076599815166644076580) (lf 1777825) (lf 1777825)) (lf 3408201)) (node (node (lf 11142112670088899641358) (lf 9298239989218691383372) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062963875027697860) (lf 891790796242665484) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846332147) (lf 1098969576328986662) (lf 16846332147) (lf 16846332147)) (lf 3416479))) (node (node (node (lf 43432789811215) (lf 6346391615862070296604) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322647) (lf 1157515274254319638) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 6125057700878335901710) (lf 135804250415255) (lf 135804250415255)) (lf 68727732084845)) (node (node (lf 963870386017198226) (lf 9297942726354516951070) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341883) (lf 909824992068845618) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 1062931982680129558) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 6051207670890045292552) (lf 1646665) (lf 1646665)) (node (lf 860231) (lf 9076707901557701165092) (lf 860231) (lf 860231)) (lf 3195219)) (node (node (lf 3288670225) (lf 9372063014101892137072) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 6979534860) (lf 14966972619) (lf 14966972619)) (node (lf 1675407238955171892) (lf 945853785262669874) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 981891931754414110))) (node (node (node (lf 26939175854093) (lf 6862963500321660567580) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 91270269943834) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 9002893891570336563214) (lf 8120901717) (lf 8120901717)) (lf 9445872513900345000124)) (node (node (lf 50031738724379) (lf 7822257243650597011486) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 108862456528966) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 91266444738586) (lf 8523603999) (lf 8523603999)) (lf 3424553)) (node (node (lf 97318121824393) (lf 9371900852629469298742) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 738665112659066888) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639371844329504812) (lf 801732000116785190) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3473761)) (node (node (lf 168229171806259) (lf 1157533965012746248) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432137) (lf 882796790993436684) (lf 14027432137) (lf 14027432137)) (node (lf 9298262528114529304756) (lf 1107993268392362052) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6420178585559972954128)))) (node (node (node (node (lf 1122313) (lf 8043708236831480463376) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 97867339808780) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 1062957271447273484) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 1099008059235991656) (lf 2039929) (lf 2039929))) (node (node (lf 12147957907) (lf 9297996768450533867548) (lf 12147957907) (lf 12147957907)) (node (lf 16845873339) (lf 882795697723179044) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 7453223278585886048278) (lf 67626072694859) (lf 67626072694859)) (lf 2105597)) (node (node (lf 52228882882575) (lf 9298239963929923944478) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 141303753916520) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 7453232293481722200100) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359035)) (node (node (lf 11068532865974057410572) (lf 9372062984415078187066) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551710733) (lf 891787499989942280) (lf 59928551710733) (lf 59928551710733)) (node (lf 17047617742) (lf 7748542329347709157414) (lf 17047617742) (lf 17047617742)) (lf 3449251))) (node (node (node (lf 1171595) (lf 9297870665461944008728) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 1157507577135939598) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1126010965704917004) (lf 65426781003847) (lf 65426781003847)) (lf 1702428837122097210)) (node (node (lf 47832447049751) (lf 9372080982320913285148) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 1157536166049300518) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 801723204023762966) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3490065)) (node (node (lf 1319065) (lf 9372062974519473537064) (lf 1319065) (lf 1319065)) (node (lf 954875284611965122) (lf 945830694041518088) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1990885) (lf 882795693897973796) (lf 1990885) (lf 1990885)) (lf 3539273)) (node (node (lf 12819226791) (lf 9372081008709192351820) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 747680004065902604) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 9076861025044543668262) (lf 16577880275) (lf 16577880275)) (lf 3539325))) (node (node (node (lf 87420906365067) (lf 6862900449926877265948) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651925142) (lf 882794047717539862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 738668411193950222) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366109)) (node (node (lf 10330573028833030774806) (lf 7379517371482252951582) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 1157554858552557618) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 882795691481792538) (lf 16980353237) (lf 16980353237)) (lf 3326235)) (node (node (lf 11678318759) (lf 9372080992216517935150) (lf 11678318759) (lf 11678318759)) (node (lf 57729259970569) (lf 675614717875765256) (lf 57729259970569) (lf 57729259970569)) (node (lf 581671) (lf 9076743930354720194596) (lf 581671) (lf 581671)) (lf 3342675)) (node (node (lf 11879702697) (lf 88520216551438) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 747687700647411724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 1107983372787712050) (lf 139104933028069) (lf 139104933028069)) (lf 981896882039767116))) (node (node (node (lf 26939175837705) (lf 6862972507520915324956) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 107762944606234) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 909805197034340366) (lf 8120901657) (lf 8120901657)) (lf 14093889002893577470014)) (node (node (lf 1270064576834289691) (lf 9150422816960100646942) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 499761) (lf 1157560357452955718) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 1125991174495322138) (lf 14967070879) (lf 14967070879)) (lf 3457325)) (node (node (lf 828759099802173604) (lf 9372062982216054931510) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1486237360290627659) (lf 7231871349203642138632) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091597) (lf 9224173768856100552742) (lf 139104396091597) (lf 139104396091597)) (lf 3178861)) (node (node (lf 837769598330101906) (lf 88519813693448) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027399313) (lf 91266444738572) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 909835983359918150) (lf 69827109511255) (lf 69827109511255)) (lf 7526983229984559317008)))) (node (node (node (node (lf 22541666230281) (lf 6715317487938654404632) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685058213) (lf 111061479538700) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 909835981346619404) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955258445145505848)) (node (node (lf 14295474329) (lf 8043699236229295472668) (lf 14295474329) (lf 14295474329)) (node (lf 16845856947) (lf 90170758856740) (lf 16845856947) (lf 16845856947)) (node (lf 104576584825608357357895706) (lf 9076536757075279380502) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 9371720700947792756776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 1157560360003092588) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 9002758795676143108132) (lf 2105567) (lf 2105567)) (lf 3408193)) (node (node (lf 12684992677) (lf 9372026963314640552008) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114897932) (lf 9076743914961557405704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17047339182) (lf 9076707902657212792870) (lf 17047339182) (lf 17047339182)) (lf 3187075))) (node (node (node (lf 5167521805) (lf 8043618169236979400728) (lf 5167521805) (lf 5167521805)) (node (lf 135802102669463) (lf 801729253887852558) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 134148204068876) (lf 65426780905495) (lf 65426780905495)) (lf 140204578857147)) (node (node (lf 100615985504407) (lf 6862963501421172195358) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 141298385092646) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 9076680872263355498518) (lf 8389369947) (lf 8389369947)) (lf 3293463)) (node (node (lf 1315079681447624741) (lf 8043618180232095678508) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 1107960283042775048) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 7748524313849688014884) (lf 16443613413) (lf 16443613413)) (lf 3260747)) (node (node (lf 1433743) (lf 9372081013107238862932) (lf 1433743) (lf 1433743)) (node (lf 12322848423588720590862) (lf 82470351585292) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16309182643) (lf 7748515314347014651954) (lf 16309182643) (lf 16309182643)) (lf 3473791))) (node (node (node (lf 113811198828687) (lf 7895918118056491204636) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 1062938032812687382) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 7231871352502177021966) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658288700)) (node (node (lf 12416393367) (lf 8043600158137004769310) (lf 12416393367) (lf 12416393367)) (node (lf 12819325087) (lf 1157533969039278148) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 90166933094426) (lf 16980353181) (lf 16980353181)) (lf 3473693)) (node (node (lf 22542605918217) (lf 9372026952319524274228) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 882780298318921736) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 1107975676206317604) (lf 66528037642281) (lf 66528037642281)) (lf 3359063)) (node (node (lf 11879686289) (lf 137449759055994) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 909817289648668684) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 7748542345840383574084) (lf 136905641074869) (lf 136905641074869)) (lf 1144052856904466556))) (node (node (node (lf 82209907429036952849072136) (lf 6863008536317934354460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 141301337702426) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 738672804676976662) (lf 14564384921) (lf 14564384921)) (lf 17114816759)) (node (node (lf 10478164998020239958042) (lf 8043681222930297585694) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 1098989370558283850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 108858631045146) (lf 17114587343) (lf 17114587343)) (lf 3457327)) (node (node (lf 828759099802157192) (lf 9298077849736501100602) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 120410416455883) (lf 747672311913824264) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127590573) (lf 882796793409601574) (lf 139104127590573) (lf 139104127590573)) (lf 3408241)) (node (node (lf 1089973376620322962) (lf 1157559253780561928) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1522266157846528083) (lf 1125991174495322124) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672215) (lf 1107994367903989830) (lf 140204444672215) (lf 140204444672215)) (lf 8855148803294062952464))))) (node (node (node (node (node (lf 13020315786) (lf 9371765723749927010320) (lf 13020315786) (lf 13020315786)) (node (lf 64325524299813) (lf 141297310679052) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605092925651) (lf 1062947375842476044) (lf 133605092925651) (lf 133605092925651)) (node (lf 135805995245751) (lf 1107996566927245386) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 936845490254913672) (lf 7527109337371195686940) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 34638576115739) (lf 134151224066074) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564270233) (lf 82470351618070) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 17044242358287) (lf 8043735266125826129950) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105535) (lf 1157554860700041298) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 134148204068890) (lf 778321) (lf 778321)) (lf 3277107)) (node (node (lf 12483674284) (lf 8855419042361449857082) (lf 12483674284) (lf 12483674284)) (node (lf 981896882577490058) (lf 7231925392399170682888) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1080994217999302828) (lf 7453376409769309945894) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 6420178589958019465240) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772796951) (lf 129753177489420) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916741) (lf 1107994367903711244) (lf 14295916741) (lf 14295916741)) (lf 1153058410315055288)) (node (node (lf 116560313385106) (lf 8043735265026314502172) (lf 116560313385106) (lf 116560313385106)) (node (lf 8389107771) (lf 1157560355171254308) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 7453232285785140805654) (lf 138003676356819) (lf 138003676356819)) (lf 3383707)) (node (node (lf 1318945) (lf 9371783751342576058408) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 74768535617544) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 7453286336677250744356) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 1062952877965025444) (lf 9150566957436944203852) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629957) (lf 738668406630367244) (lf 130306960629957) (lf 130306960629957)) (node (lf 16174948529) (lf 9076743931454231822374) (lf 16174948529) (lf 16174948529)) (lf 3342715))) (node (node (node (lf 42334217805837) (lf 9372026936926361485336) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 1157559254183215118) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 1126029657402867724) (lf 119311441748119) (lf 119311441748119)) (lf 1135045111048782010)) (node (node (lf 118209782210711) (lf 8043564129339985739806) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 1157562554328760358) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 909809595080851478) (lf 6241755165) (lf 6241755165)) (lf 3473689)) (node (node (lf 125355869667493) (lf 9372080991117006307372) (lf 125355869667493) (lf 125355869667493)) (node (lf 113263121064130) (lf 639585920856735752) (lf 113263121064130) (lf 113263121064130)) (node (lf 15369543845) (lf 7748542328248197529636) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 7583703087) (lf 9298276025712291807322) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 107756703137804) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 9076689894855773044786) (lf 66528305913909) (lf 66528305913909)) (lf 878304192388087836))) (node (node (node (lf 927837191354310794) (lf 9371657643955939688476) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825541145) (lf 1125988427595989014) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 9076545759876487626766) (lf 5973401685) (lf 5973401685)) (lf 139105067245757)) (node (node (lf 7969822190145161576584) (lf 7379535385880762466334) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819226783) (lf 1157560357318737988) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 891803990382395418) (lf 8523604055) (lf 8523604055)) (lf 3178789)) (node (node (lf 97318121824421) (lf 9371846809433940754486) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 7231862342004387381256) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 7305712385186817523750) (lf 62129722466349) (lf 62129722466349)) (lf 3375457)) (node (node (lf 1466419) (lf 738678858701897736) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1107975676205760524) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513076) (lf 9224317900536851087428) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6862891436130552741904)))) (node (node (node (node (lf 303117) (lf 8043699229632225706000) (lf 303117) (lf 303117)) (node (lf 103915996995749) (lf 141298250317836) (lf 103915996995749) (lf 103915996995749)) (node (lf 8929206034056095482002) (lf 909834881834975244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117028513516011702) (lf 1108000964973756498) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12013723795) (lf 8043618171436002656284) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751533025091610) (lf 137449758998554) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626206978075) (lf 6567779563046216957974) (lf 67626206978075) (lf 67626206978075)) (lf 1056889)) (node (node (lf 52228882915343) (lf 9298140884738121613342) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 134151224066152) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 6567788577942053109796) (lf 1056857) (lf 1056857)) (lf 3424565)) (node (node (lf 1417261) (lf 9298239979323086733370) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 882780300735184904) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114734767) (lf 9002902911963730853926) (lf 17114734767) (lf 17114734767)) (lf 3375481))) (node (node (node (lf 109961364504713) (lf 7895918115857467949080) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424633258007) (lf 135250735710220) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416773) (lf 1062960569982205964) (lf 16443416773) (lf 16443416773)) (lf 69827377979451)) (node (node (lf 30238650343447) (lf 9298140883638609985564) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 882796797234806822) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 9002758787979561713686) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408145)) (node (node (lf 270353) (lf 9298140890235679752232) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 882780298318807048) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 7305793448880598712356) (lf 2105553) (lf 2105553)) (lf 3424585)) (node (node (lf 11879702695) (lf 9372026965513663807564) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472298815690) (lf 78072305008652) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16443662547) (lf 1107976775717945382) (lf 16443662547) (lf 16443662547)) (lf 3441021))) (node (node (node (lf 43433863553039) (lf 6420178592157042720796) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968320663) (lf 747686058896179222) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 7231862345302922264590) (lf 122609976631495) (lf 122609976631495)) (lf 68727732084829)) (node (node (lf 963870386419859607) (lf 6862999530218191224862) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309023) (lf 945853789087875122) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1098960780235964438) (lf 16980353243) (lf 16980353243)) (lf 3244315)) (node (node (lf 1324087980348211239) (lf 9371783754641110941742) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 6124994647185017716744) (lf 57729259987013) (lf 57729259987013)) (node (lf 860199) (lf 9224281854147646013476) (lf 860199) (lf 860199)) (lf 3227987)) (node (node (lf 7583703081) (lf 9372081028500401651824) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 129749620047884) (lf 13893197967) (lf 13893197967)) (node (lf 139104664576213) (lf 8707809056576439468082) (lf 139104664576213) (lf 139104664576213)) (lf 1080971123556745246))) (node (node (node (lf 44531361898509) (lf 7527046286976412385308) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 141298384551962) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 9076680867865308987406) (lf 5973385241) (lf 5973385241)) (lf 9445872513899808129212)) (node (node (lf 50031738740763) (lf 7896044219945569435678) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 141300532576326) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 1062940778772611098) (lf 14967070935) (lf 14967070935)) (lf 3457321)) (node (node (lf 101716168335497) (lf 9371909859828724056118) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211819656) (lf 9002749773083725561864) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1639378441399271468) (lf 8707664934791293583398) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490145)) (node (node (lf 102816619602099) (lf 909815644542287880) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948557) (lf 891803990382395404) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040562678857908) (lf 1126007667170279492) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6715326490739862650896)))) (node (node (node (node (lf 1677860873) (lf 9372026932528314974224) (lf 1677860873) (lf 1677860873)) (node (lf 16443154611) (lf 141299189956620) (lf 16443154611) (lf 16443154611)) (node (lf 12544200349672429731908) (lf 1098986069003108364) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 66528440393833) (lf 1108015258624950376) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295441555) (lf 9371783744745506291740) (lf 14295441555) (lf 14295441555)) (node (lf 12819325107) (lf 891802896977936420) (lf 12819325107) (lf 12819325107)) (node (lf 50033349713947) (lf 7748371183765775745046) (lf 50033349713947) (lf 50033349713947)) (lf 2105593)) (node (node (lf 52231030431767) (lf 9372026940224896368670) (lf 52231030431767) (lf 52231030431767)) (node (lf 1450145) (lf 137449758998632) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 7748380198661611896868) (lf 1827037) (lf 1827037)) (lf 3506491)) (node (node (lf 90673421238059478307602444) (lf 9372080998813587701818) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 909801898499457032) (lf 44535388872717) (lf 44535388872717)) (node (lf 17047617710) (lf 909818391173873702) (lf 17047617710) (lf 17047617710)) (lf 3473785))) (node (node (node (lf 13624270987) (lf 7379517368183718068248) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 88520215707662) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 115455700910092) (lf 47834326425623) (lf 47834326425623)) (lf 1702429936633724986)) (node (node (lf 1252030385236410391) (lf 6715371534432717832222) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107373) (lf 945847192018108454) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 7305793441184017317910) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522833)) (node (node (lf 1319057) (lf 9372080988917983051816) (lf 1319057) (lf 1319057)) (node (lf 1026932878649893058) (lf 74773770108936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 9076680879959936892964) (lf 1876163) (lf 1876163)) (lf 3162443)) (node (node (lf 11745419407) (lf 9372026966613175435342) (lf 11745419407) (lf 11745419407)) (node (lf 43435743043599) (lf 882787994900283404) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 9224471006431507546150) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 96216999387275) (lf 7526983236581629083676) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 891801246972297238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 9002749776382260445198) (lf 118211661586583) (lf 118211661586583)) (lf 68727329366077)) (node (node (lf 84628054252200188107210760) (lf 7527091324072197799966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 1157559256599134258) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 891802890870751258) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 12215189671) (lf 9371765743541136310324) (lf 12215189671) (lf 12215189671)) (node (lf 99135754527527676485877828) (lf 9002686722688942260232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121098345) (lf 9224317882944665042980) (lf 8121098345) (lf 8121098345)) (lf 3391829)) (node (node (lf 11879702673) (lf 10805583898) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 801730896981164044) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 9076897060438632464434) (lf 139104933028053) (lf 139104933028053)) (lf 1144026468625399884))) (node (node (node (lf 44531361882121) (lf 8043564128240474112028) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 108862456250394) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 945833994053369870) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634616894)) (node (node (lf 1286173) (lf 9297996769550045495326) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 1157540566511796298) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 97863514603546) (lf 14967038159) (lf 14967038159)) (lf 3506477)) (node (node (lf 792726454291169416) (lf 9372080996614564446262) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 181424653697099) (lf 7305658325498614562824) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104396091565) (lf 7305793449980110340134) (lf 139104396091565) (lf 139104396091565)) (lf 3260781)) (node (node (lf 1089973376620331187) (lf 141296371826696) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 1062940778772611084) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 945864780378947654) (lf 66528440148023) (lf 66528440148023)) (lf 7600770206279531741200)))) (node (node (node (node (lf 40133852274697) (lf 6862891440528599253016) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443220149) (lf 115459526115340) (lf 16443220149) (lf 16443220149)) (node (lf 14564368595) (lf 945864778902454284) (lf 14564368595) (lf 14564368595)) (lf 113643749955257345633878072)) (node (node (lf 14295670937) (lf 9150503880653881835548) (lf 14295670937) (lf 14295670937)) (node (lf 1126004373065261234) (lf 141298250874916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733439179) (lf 9224110709665224228886) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 999887088878010510) (lf 9371756729744811786280) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1614019) (lf 1126029660020228204) (lf 1614019) (lf 1614019)) (node (lf 1826977) (lf 9076545771971115532324) (lf 1826977) (lf 1826977)) (lf 3440961)) (node (node (lf 15906218149) (lf 9372062992111659581512) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 1062924286098735112) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695761) (lf 9224281855247157641254) (lf 62129722695761) (lf 62129722695761)) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 7896107267041817853976) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015642841255) (lf 1157532865903755278) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 135247849914380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 138005018534075)) (node (node (lf 118208171548823) (lf 7527046288075924013086) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 1157554857747251238) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 9224254824853300346902) (lf 6241869853) (lf 6241869853)) (lf 3326231)) (node (node (lf 99517413531813) (lf 8043699245025388494892) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839069255) (lf 1125974681820692488) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 891802893152731172) (lf 15906676933) (lf 15906676933)) (lf 3293515)) (node (node (lf 105015105872015) (lf 9372026971011221946454) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 1062931982679457804) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 882803390479368242) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 783713206245908618) (lf 8043492070646436053020) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655833) (lf 1157554856673509398) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 7305658328797149446158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672121417788)) (node (node (lf 14563877015) (lf 8855256897381701435422) (lf 14563877015) (lf 14563877015)) (node (lf 17114325179) (lf 107762944901188) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1107975676205760538) (lf 6376087639) (lf 6376087639)) (lf 3490077)) (node (node (lf 57727112241189) (lf 9372080995515052818484) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 909801896485797896) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 1125990074984235044) (lf 66527500509225) (lf 66527500509225)) (lf 3424599)) (node (node (lf 16174686381) (lf 88519812939784) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 945846087204503564) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 909834883848290372) (lf 139104664461525) (lf 139104664461525)) (lf 5829855753602429288464))) (node (node (node (lf 82209907429036952849055752) (lf 7896026204447548293148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 10805379098) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 747680004065935382) (lf 14564368585) (lf 14564368585)) (lf 17114816735)) (node (node (lf 85837127663781805736280076) (lf 8043699237328807100446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 1157559258209747018) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 1107994367903711258) (lf 14966972575) (lf 14966972575)) (lf 3506479)) (node (node (lf 12550791341) (lf 9371864826031473524794) (lf 12550791341) (lf 12550791341)) (node (lf 113813212455051) (lf 8707610875103090622472) (lf 113813212455051) (lf 113813212455051)) (node (lf 130307497500845) (lf 8707745999584586399782) (lf 130307497500845) (lf 130307497500845)) (lf 3441009)) (node (node (lf 1482805) (lf 1107974028146950152) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 882803388063301644) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 1126008766681907270) (lf 140204444672183) (lf 140204444672183)) (lf 9297870661063897497616))))))
set_option maxRecDepth 524288 in
private def p28081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1424286846908da11c423a896f12da259c41c832d0862170404e809f1106179c15985ab0cc2118c3d580db0d3a1bb43be880703a216921d1c4070d321a542c18eeb0ac21a4c34b897512ee1a2429585250a3a1e4c2e085c30b8a25b44ab8431013e028419383a3065a20e44418967025a1324159872d0d3a1b643d580fd0cbe12bc4b8849909362bda396c6930d3225cc1ef869712ea09ac09686890a561474361872d0f2203541ab861d015a10f42f8846312dd1e4e77585610d261a5c4ba869912e61a544bb86890a5e0c6c18c8793110613241598ea90cc20bdc134826b0f56248441c869d0efa16941ef83e312ce201c01580868f271a6477585610d261a5c4ba89730d123bcc30f87910f261e6434e869f0d461eac3bf86c91dee20e409680d9002a1bb44038ef983a20f8c2d24ef78d2a1a4c4bb8689013a026c4b6895709823bd615686609de709ac13288390136255a754c2b30992187c33089498f22144e3d687aa880f1a4c34b89751292248413483f90d2a3bac4bb86891d5225b47798ef5080e187c2e289570a2627dc3768807003a027c41c46ed8a5e0c6c18c80868a271a4c34c8973039e1a5c4ba82691dd61584344801502ca1bb4377869f0d421dfc36385a50a260f7c1f180d912ce201c0138838880f1a2434a869312ee1a5c4ba8eeb07f2252449082691d5225b43e8846912de101c29d4ef58d261a644b981cf0d2e25d41348eeb0ac21a24297831b06321e4c3cb869f0d421dfc37785a502ca0f8c00a8087100d3aa62e1846d0982187c20c8ea90f213bce775869312da109c778c01315c1252634c86950b0a1a4c34b897512ee1f4418a8ef10a7616f474189570b8a2522778c5af0a753bbe38787950f5d3bb634a869312ee1a5c4ba896d0b862522365c6a50d953bae349869712ea1a642ab89729dd300d400349638a4a0c6c187810292931a4c292831b061e25244b18ee58206220a4b1c6930a3a0c6c1838ee512c62a2407488e51dcf02240904ee58d26147418d83071512022c0448ee314c6048456188e5020e05640db8a46929328b434987d10a5e149418d8319061e2a240818883000e00d45238ed70106239440380e9007e012c4b1893902fe2522771c30f060e2b2c14f4e218a8a16c47104ee18d321a4c2ca4edf8a962c3276ec4570f393b6e34c86950b053b66268810290e70b7409142b185620a9c1518872856321b415888949d8b0fb47624eaf9d5e040276bc3070a3a048a76ac00103153b4e386820a9da307540a8817a9d9f04cc15c82d906393ae617081511d7238ba75fcebf095d3b362a381489d9716b429d4ec5865a0db275dc31f07ce13c47628ebb0a660df423f833a9d271a647494ec98b660952763c32d09a60eaa2d4c6990b513b1626584cd06753b0e34b84850c513b0638e82fc9d770f9c75d85329d7f102420585b909653af618f83389d473a8c17e411f8262047a75dc35f07a93ae612c8eb78b6e07ea75ac7b70dad3ace35287729c5f054412846b99c5e1ae2758c69f0f253abe28a86d90f5a1da2755c4b91d551bce3d686f29d57137c7554ead8266136c0814eab88ce0fec28a84170ed23aa63d687568edf1a8c3b785149d4f14641ea4ea583b63a223a2c7710e893a8e38d87b78f721eda6abc37d095d1e7e3cf86b89a9f355c24b8d4e9d431eb43864e9f890a189a74ec2d91d370b6c0ac4e9989323a5e200878d81ea1d3c367c78d0d9d3a560da818c9d270fcc2d44e91885e088a733ce670d713a3e14c823f0b7607f2746c5470295283e5078a0d06392aa65548aab06393a2e09a8e690a560c72744c13f02f93a1e080820b0db61e543874e858b6614ea741c13f1d030af41114e7f865a0dc273ec4d90ce139ee34085969cf30c840034e77843205a40a44e71814639c40544e4d863e393273ac4031c7b38f435c4e738a963532738c4831cd139be10980a29cdb14fc29d4e6b826a121c0734e69826a039a733c79f0e7139763268e5c9ccb0c7c0034e63880239861bc8e5f8e761d3a72ec0f50c6a1b4c3b287a487130c8c1c44e5b8b7614ea38ac7b90e29396634c83ef03be16a272bc67d0c250d1619083449cab19f42ca467b8d1619ea729c68d09920bf4080871d1ca31eb436c4e4f8d22168c17e87810f061c822b5c68d0d2215aa726c4270819392e3a787a18f1a1e82724c5450a75391e2db853a9c8b1ee43ae47478f721d1a3cec32106951e2620087530b9a1a6c3c447758f3a1dd2721c22102952b2e34a8693159638b62dd8aeb853a190a565c14d0d321a5c34a86930a4a147472185b30c82190c71685950c1618342458281095e10cc11283c9159638cc2aa8aea959715545654e438aa6390a366c10701ea014c36686a98f3e1aa2721c54f16293906297851d095602441ea845701a138fe1a6834f066e2b9a71ec79f0e991cee3c6873a9c6f1a6434a8e369c7707ac71884009c731d943a947518ef61d4271bc19f0b0938d604480069c67100c0f68e318ea61d943844e2f8f3e1c0a716c6970d260c54183860b0c1a11641284e2b800e060c0a54e2984562992712c08d1c491b9e3ce86e69c4f08140f54e25884e02a2711c6970d2a10a42f247078ef61c1a710c6970d2a08542f3473f8eca1cfa70fc39106f11ca63ce87289c3b1a5c34984550c151bae3cf86ea9c371a6434981b90b2d) (q (ReplayFast.packedGroup 6 0x156c4ab49998a5e14ac1b886970d262c3457189f906aa267c4bfc55d125125d634a86930d2e274434c89cf0a5e14ac1b889a10ab6007c4fb496f92de158c4e689738bee26fa4b7c6970d2a1a4c4e885f7138125b62b3894692d71a543498699139e14bc18d8319061e021c0d38819128e010c2b38a288ad31a64349856886a30d44577495b8d321a5c34989cd108e24cc4ce855f12af008c4fb494395b638a456245698ac615a44a2477d885e1df249cc24f0c2124b618a830f1d21228e115809c8d6f06dc0aa46a58d4a1ada3e8c15d15790e8e00e89f681430e8c3e8830f063202840d3481384d614321d1c0a10fa21a4c34b89b30d2a26d434c89af0a4a0c6c18c8315061e250c2b28b0d0ab615744cc892d02fa00a440983a30206228a422c093000d050e0958e86814304e434b869313661a644d781430ab615744cc892d100e204c050812f127204fc4ad86970d2626cc1328695136a0ab434c89af0aba24b42ad899904161c3434e86c312ae0054015884512cf11d406c495786320c5470d817a927302843498699135e1f4434a89b51286159458d89218a8a390a050c6930d2e26cc34c89af0286156c4cc855d125a201c40987d10d2a26d42e285c312b6268c09f89430746028445148078a5e0c6c18c8029010d1f5e55f8253045a02720a1c7d10d2e1a4c4d98695136a1a644d78b0d0aca250c3eb854502862c442e2895a8faf1f443498695136a2c343eb88071622193458c853b0b66220e58a85531c362af2403c695144a1a5c11081cb085e004457047d18d321a543d686950d321a4c34b89b3136a26bc297852b0a4a1f442e189a3100e3b6c29a853f086220e430b855b13320dac70e8ae700262a9a41cca25001e2a7a403c695100e1a642c481431db51f4640386950d3216243498697136626bc3e8813f125a157458848078d2a1a4c34b89b3136a256c3bf85c50fa2150476d47d1945a003c55147ad8a7a160a3bfc53d1db51cd636c87ad0d851bb635087808bdf25fc31889aa8bd314bc18d8319000e169409f8031006a020a2d2c319061e069a1d1c565007e28a21adc6970d261832197c9ed13d60d3c4fb41cb8bde14d42f441178b6e183204ec6930d3225cc197896707be1a5c4ba855b0d2a25dc1ad89390aca1a240e585a50f021a843b687210efe1a7c362896d013a2c6c2e2895712de20e4135812d0fa211c405080d5022e220a1adc6930d3225cc34b8975065e259c2ad809d0d2a25dc1d186ed0d261a5c4ba869512ee201c2e2895712de20e4135869912e60cbc4b3855b08e20f7c04e852f0a4a0c6418783b3034e0c9c09c813f06b6248439a81cf02ca1a9437848078d261a5c4ba896f107209ac4b6869912e60cbc4b3855b08e20f7c04e869512ee1a2429785251636187c2b1879712d61a8439886ed15ee0d6a376c69312de20e41978967002a007c376880692df1f44349869912e61a5c4ba832f12ce156c238809d0d2a25dc3448319061e3b944b7809f12ae0ab4132861f0f22069c34e81391da525be3e886930d2e25d434a89770b8a25ba772c6930d3225cc34b8975065e259c2ad809d0d2a3bac4bb496d8d261a644b9869712ea0cbc4b3855b013a1a544bb852f0a4a2c342b1896b12da0eca4b7c09f12ad25b621787d18d261a644b9869712ea0cbc4b3855b0d2a25dc3e8896d0b863b944b74eeb927215945864ee58672150c588496f8d2625b4292852f013a1a4c34a89770d3225cc197896712de0ecc4b54ea9812a001a4b7c56306522b8a3bec54306750cbe349896f12d60cbc00a852f06360c64043877d100d25be19780150a5e14ac73f86930d3225cc34b897512de24842ae8269013a1a544bb86890a5e14944b685c308da130430f87910d3a1d5c20d8af7864e0eca4b8c099000d25be197801506320c540bd840783720562197c09d0d261a5c4ba869912e61a544bb852f0a560c6418a84070aba248419789f906e205f42b285630a8e24e44b5813f065a255c2f785c513f90cbe349869912e61a5c4ba84070aba24840148807065e1df44b547938d461e142d0477d8d261a644b9869512ee158c04e852506360c3c51480411dc90cbe349869912e61a5c4ba84070aba24840148807013a14bc292831b061e0ecc196832f0efa1e4c49c803f1dc91e4e349869912e61a5c4ba855d1242027434a8319061e069c776813f0bdd1df634a869312ee1a5c4ba896d0b86027434c897306320c3c5148a2d0aca17bc3be89388e5b01fc286c6b10d3e1b1406c4117815a1a5434989770d12147418d830709920acc28a82fd022e04844724407813a1a4c34c89730d2a25dc29785250e5a158c4b587930a1a101c1d947938d261a644b9869512ee159449c809d0d2e25d418c830f04d2099449089570efb04fc0d3450d93ee1a4c34b897512da11b434a89770b861a2430f87970d421bbc34c89730e5a158c4b5856512720274297852506320c3c28683b3034e0cbc09c8b1102ca17bc09f89208e5b0274586450d839e07444908029100d101e04e86930d3225cc34a8977065a0e8e4b5856316190276349869712ea1a544bb87d10d3214bc2928315061e3bac04e85350a7e150429e8b110b8617144b689570132088c0fe8007030600e41d58588813b3bac2b086930d2e25d434c89730d2a25dc344852b0a4a14742c184070746) (ReplayFast.packedGroup 6 0x11a452f871d0d2a273c159812b0fb61a2417e8095123e186c2fb809d017a245c00382d30596254c0c2899094bf1a6434981cd039224cc4a280db0bd125fe349869900da257438e8695139e0acc0958697139a1a24297831b063202fc0608917013a098416782fd01b6021c40b81cd039224cc2f4894480db1c7437186c30d2a1a4c34c89cf056604ac34b89cd0d1214bc18d83190b8a099452f884712fe1414234846d08e226fc4dd899d012e2a9c05f80c1122e027416782fd023a0124041881700da2b0a553c6990d261f6c531815f085e2a9a036c6990d2614ac18a82ef039a01b4499811d0056245c05f8e6895871a4c34c8697139a25fc238899d08d226fc28286c314be211c132871d0dc61a544e782b302561a2450380bf0182245c04e82cf05fa04740e68071126600ac4f0455f804a009c2af497f8d261a5c34c89cd04ca1a544e785c50d121e4430f86c314be211c3b4897e95431a4c34c87db01420cdc0208027102d25fe55086950d261a644e78697139a17140ff87db12fe298c0e5815f085e025c553c37f000d25fe34986970d3227341328695139e17140ff82b3099204ac07b87db0d1214bc292851d06360c6418a80db0112021c40b804101422a8c4ce855f07c205f428a81390152001c105837f0e1e109c34f86db0f5e03f432e849312fd2a8e297852b06e20cb40544aa18d261a5c34c89cd04ca1a544e785c50566132418c8315140e050c06d813913c205f40b1893294bf0994095847501a9045e34b8693048a045a4fcc6c70ddf1e0c3774539825a14e24d7c01502f925ce34986970d322734295851d14ca118c4b949a38d2e1a5421285af0bc91c7e17e80d70e3e267e3ca86c493371c7c17e4999851a26424bfc62b096227124b7c315061e022c111496d8c6227124a1c6990d26165a396c12d0e5924d636287950d6124a6297852502be388c29e85430751247e34a86930d32273c34b89cd0b8617144dd809f12b92476258862b0cb90dfe34c86930a5e149418d8319061e0eac1c0803706fe271404181031dae26dc40b88b3122e01340758a38914715841d947d984d6186c06c87990faf1dc436447ad806e001a3bec0c11cd11d4e15981008dc3023420546b38b8a3bd2350cad715860c541838a6304a2228a34dc6990d2a14f42c2455f8d321a4c34d855b0abd1a6e34c869312fe26722f4c319062a3a221d1c55d0745174e1a787668b4b040c05245838a2a0db636287950ed50d6e35086b2869f1ee4370432f8a561474046808908c10aa618f853f0675057e154853d06da2c340af854d15e1057e1b682a90a7a14d40af835b0d2a1a5c0e58217069e02342058e1d08ae0cba1b6c2a90a7a057c34a869706d914e606c873502010d3e154853d0a6a057c34a86970396085c0ff8693160e2b54586834f0c161834219822503d21c2434d87530806122c32089af16410aa60af86950d2e1a642f285ab0b060aa434c869502be1a5c2c1836d839608841b680a086b71a5c34a85370a7217920afc0a10d321a54349852b0a3a1044214815f064214dc3ed87dd12d6160c2b18af1160e2b541ad845f163a10d43ec415f9c36057a1adc6970d2a1a4c2d5860b0c1a179c219822503fe0d561ff8e3103d10d3e2a58b1c865f297c56a8315060e095458e822f01390aa676f8b1c82bf170405086970d2a1a4c3448319062a0cbc0f38e21042e1dfc2d2856902ea2c3455f8aa102be24d449b891f123a131415482650cc23bbc104432f869e10a41a8832f01421a6434a852506360c3c2f4809d06b614d42d585d30b061f5c1aa80db13450d56295851d08c60d544a1435b869e17a43d6835b0ef91eb634b8695044215142f3477d81421a6434a87ad06da1f5a2f4c6970d260c54183825104a616ac22e860a869f0d44297852b06d60d3a1a9c0db011203321a7c42906a20cbc05086970d2a14ac28e8315060e1dfc1a9834f0a8a38844d985e702d616ac129845f13361f5c04e8355162a38fc57a43558d321a5c349896e869f02841a8832f0efe0d4c21486990d2e1a4c295851d06320c541aa85350ace15a45718af1161a0d3c4ce899f13361574305860d1252118412781748acf1dfc2d2435586a2028434b86950bce16ac4cd835506db16942b4435595c62bc41a78b0c86a7088404c85e90ad22b8c0098aa086a30c7c3be432f8142159c1a9832f0efe14ac297836d12da1a5c34a8319062a26640be82210a8a072c2f384290b56266a197c32f06aa0d424cdc51d0a56117c349896d133627b65788b07086a2c721a9c5670a5614bc1b680a113d62b74570835312da1dfc571496d8d321a5434989a10ac626722b4c6990d2a1a4c2b4896d139d26be24c8a8492d71a5c34a85b1042e179a3ebcad5163a0c5418387d692af021c40b4567814214bc29583710efe255c4d789990ace08844f6856312d5159e34a8693136627b42b185670b4a251a4f6c6990d2a1a4c4e785a50ad12666297852b06e21a6434b869313322c344e6899d0abf157c49949b38a8a05224d7c319060e0c3c18a8e8b01120c840be817b044215140a58007069203040c0815892af14bc295837106421a5c34a85250a3a0c6c18c8315061e255c0be82210a8a072c2f38349085216ac23189a38112040c05149578a5e14ac1b886970d2a1a4c4ad89990ac627444d08849126e))) (q (q (ReplayFast.packedGroup 6 0x273c15984c902561a24297831b063203f436c869d0d861da406c8515002a01dc4ab40738d261a64183851d008e02b418d8121122e13940758695139e0acc264812b0d1214bc292830f123e03f454486d70dbe057c35386a30ec61ecc24e86610c5618c42b0899107660a7c2a1896a80d31a543498699139e0acc264812b0d1214bc2928073012a211c48f80fd15121b7c0af86a30f66198403488a2812b01cc3498699060e147402380ad0636048448b8695139e1a5c4e6852b0a4a02c405789bf013a0ca404a89bb080a12c423186070c85025613584750566132409586970d2a1a2418a83070822170c54480fd0396085c36c809504a90ca602386930d320c1c28e80ad0636048448b80af01621a5c4e6847500e6122c34a89cf056613240958281013226ec2e18a8901fa072c10b86db14e61a7c71980ff8eb21062039c6930d321f6c039870c81331a4c34c83070a3a011c056831b0242245c34a89cf0fb61a5c4e686890a56149423a826b016202bc4df809d080a118c25885f10c0e18ac29d80990b821714218895d0a8e07bc49640998566132432e89490c3501ce3498699060e147402380ad0636048448b80e91322042c34a89cf0566132434b89cd0d1214ac187808b053e18ac25580731376026404b895d108e17141328475016219744df87ab08c6025634e85f10f22186a039c6950d261a644e782b3099204ac34b89cd0d1214bc18d83190b8611b432e87ab0f5e1ecc34e869f0d461b0c3b487590dbe145420d8753072e02841be89b707b20f5c40b899d010e201c01380151266211c13480d880db14f41d940698566132434485250a3a17042a189a31239011e34a86930d32273c15984c90fb61a5c4e6868900da1a743d58069008e158435986610cbe25742e0896f00e62514003862b0d2a1a4c34c89cf0a4a147401c8183065101ce34a86930d32273c264812b00da1a7436c80690d121a5c4e687ab008e1584359895d056619842e0875312de1f6c297831b063200fc07f404792b601cc3498699061e0c6403481a7128a14942978047075e1f6c18d803f0322205c52680830072001c0c4818b011e06dc7718a9280e71a4c34c80690a4a14bc02383af00da1a743d58695139e0acc26487db0d2e273434486b30cc225742e0803912de001a023c0690d321a4c18c830f014201cc0d389450ad2011c5144073814201a4036869d0f561b6434a86930d32273c264812b0fb61a5c4e686890a5e0c6c18c85610efe1acc4ae896f012a1d4a034c0730a8201a476d4329932212cc4b640698d321a4c34a89cf0d2e2734159806d0d3a1eac264868900e6158433085c313761acc4ae80690fb60cb41bf897080e701a4036869d0eae1a543498699139e132434b89cd0a5e149403983b3064e0cb44dd85c308da106a039c06d0d3a14ac29280a1065201cc4ad8559011a057c218495b80da1a7436c86950d261a644e789538566132438ec12b02011c3601c80068ab31a6434987db0a5e0c6c18c8095808203fa039c6930d321a544e78697139a01cc2e2895d00da1a7419480a10db2132409587db0a5e0c6c18c87530082025207fc8171dd2020a039c07300d201b434e832906621eac36c86950d261a644e782b309921a5c4e686890cba03fc550884708ea156207fc62b0d2a1a4c34c89cf05661324095830f060e03fc5168e21053e266450b45598d261a64050868900d20cc4039801502561a5c4e680411542205c423880704d6035c49986c90d461e642ac861e865302843d586950d261a644e782b309921a5c4e686891376170c23686610eae1b64264812b0ea60e6420d406980da1a743d587570d2a1a4c34c89cf056613243ed8697139a1a242978525133a11c403489bb0b8619842b086e307660284194841a8dc7151c19c457f875e15a4050455f853e062a034c073027201b434e870d0db21a543498699139e0acc264812b0fb61a5c4e6852f06360c643a9826112ba01a404ac8170106026477440698d321a4c034803f012a2512130c5c504ca082a04ac13f006101ce036869d0db21a543498699139e13240958697139a14bc18d8319010e205c03989bb012a17144ae8753007e251409f8261013e256a130c6930d3214bc18c831b010e205c34a89cf099204ac036869d0db21d4c02080a100e626ec2958e7e812b1a64349806d0d3a01cc4dd87ab0db21a544e782b309921a2432e86610ac218ac34986990a5e0c6418d8087102e1a544e782b3099204ac292851d0ea603f402080a1076610bc21384b1161212644e240738d261a6429783190636021c40b87ab0eae1b6434a89cf056613240958697139a1a2429285c308da19842b087530836010419383b3014101b6349869902561a5c4e686c300da211c23a826b01a901b6349869900da25743c887db0d2e273434a8315060e01cc04a891f013e298c4dd82170442057c236855f04c2027412a80070b560dfc2a185e48abf0c5448f8a6302be281c18c8307061e3a2c34986970d322734344861f0c36157c2f8881704aa00fc04e894512e6069c2d7857f1c4501ce34986990a5e0c6c18c8073102e036c04340738d261a5c34c89cd12fe26fc23487690dc61a544e784c902561a2438e82ed04c2027405e80db122e13a428a811d00e601bc4f0471d8f221a4c34c806d12ba1a5c4e6897f137e) (ReplayFast.packedGroup 6 0x157449b802b109209ac23a80d90e5a1b243b887850d3a168234fc5411c6d1a7634a86930a5e14942b08963076622d434dc041136917de3498695103204bc2f485e7039e005409c869713a2011c34485a30f021e1c3c187270d8e1bc40b2893700562124135896682cb09a40b245e9802a0dac19e86950d261a5c4e880470d1226841ef855b08e20d6439987710f0a17a440c81d10b4517a618d852f0632020a2d2c5b51c390dae297836b0a560dbc34986950a5e0c6418d836b010a206434b89d1008e26842ad8a4313ee15fe0358a2486d71a54349869713a2011c00a857f0ab615744d08937039e00ac0148849103209ac23a83e30e5a1a4c34a80470d2e27442bf855b1342157449b8029103200ac297852b06d6073c00a85a5093b011c1f186950d261a5c4e8884908ea09ac096868901b21b243b887850b42258c45a849d0082251c4da813f065a17da2d2c0470d261a5434b89d10afe156c4d0855d126e00a440c802b0a5e14ac1b5805d0636149418785e90bee25bc2d245f792c602aa2f4c6950d260c6c292830f065a26d402081031169179e34a8693008e0c6c29783190bcd15fe2f481cf008e1a543498689063614bc18c857f0b46179e1f18083103115fe00a86950d261e043c1857f1092036c2f3457f8d8e1e5c4ed8aef0d2a1a4c34b89d10d1214ac28e826b08ea187406b85f1087a02b42bf41cf808e1a5434981cf03a224dc01488188bd31a5434985e70bd2036c42445e981a60c6c2978319010600ba2f3c6950d261474183831b024a246c5218a5b0bcb041c540459b8d261a642cd45c38ee21ad22cfc1d107c601ea2bfc46513810e5e40c83a3126d057e16981ac813300ac424405d8d2a1a4c3ee815f072e017429a809888372c1452d84371381017634a8693072e106c490805d0d2e2744023852f0a560dac4d0855b1de22a7a20dc39700ba1a5434980470d2e1a2429585250a3a0c9c20d842f137a1a6c2f285ad0b5612c422f89cb13820fec4f689d9160a167c7554397872e25ac0af86950d261f7434b831b0a5e149428e83070b8610a421783ab007215fc2d585e70d2a1a4c3ee8e350139170e1cb86970d2a1a4c18d852f0a4a147418c830f060e17942d785c3007200d40c18181095e040c041812300ee255440c891b009628e22e1c05d0d2e0e5c34a85e5039625ac34987dd1d52212428e852b0b5e16ac22f86950d261f7418d830701a6170c2f3c91b1dce001a2e1c105013a0224065457f8bce25c42f245698ee21e142d1409d8d2a1a4c34b89d10a56147418a830708c609544e0809d0bee02d45324567836e019a20cc4c90ea61064330455988ae032a24ec0470d2a1a4c2b2803f116910ee1908361066d106e2a189a288331ecc202c7710dbd0f5e2d5853a86fb0d84019405d86420c3c183805d07ae0a7c2d8837c87af0c842d6837d86fa057a04cc52f0a4a02621bec52f0a4a0f5c04cc69b076601b62a1853a80bb1494187831b02060264349837d00da10142d5818d00ba106403bc0771162225c077886680bb0c8428e831b060e048476b805d0696030c0034419951a152c540407780ee23e4075898c880b0264190818b07af14ec1cbc319061e151429e81a686fb1a5434985ad0c8501b604c852f0a4a147425885af03160df41cb854300d90e5e292851d096216bc1bfc3210a750df61908e490acd098619683b281ff1a5434986448133026401c852f0a4a1a6c1d7815e813306044a14095808e1a5c34989950aba249a03bc0ed01d22442039c28d1c65011e34c86930a4a0c6c1878047020622ca034c361005d011e34a86930d32273c34b89cd0a5e0c6c18c8315061e0c1c02380ad012a021c7458817108e01a4050804113c20074499815f145a17144ae85e90b1215a451440698d261a5c34c89cd06320c1c1878315008e02b404a8e8b108e09ac23a852f0636021c40b80690d2a273c15984c900ee170c4dd80991d8e267400f807280ef01dc29780690d261a6418c8307061e0c5402380ad012a3a2c423831b010e205c07b89fd145a007c00e803f133a24cc4a28ec70bd202aa03bc52f00d214941d583af0a7e158434986970d32273418c8307061e0c5402380ad012a3a2c423826b08ea0c6c04388170d2a273c15984c902561a24295851d0b82268c33087ab0d3a1da43c8861b0be2118c4df8439087628844f980770a2902563498699002a03fc4dd8261108e1a544e784c90566026434b89cd08ea0252039c12b00e5098604c80690d2a1a4c34c89cf056613240958697139a1a24297852506320c3c48f809f12ba03f436d86df0d3e1a8c38787b304c2198409c8561034e15fa04cc069008e02b434c86930a5e149428e831b060e048448b80e901d626444e284b3095e18fc04c8847123e24a42138a2d15ca2bfc1d58393014103fe0348047015a1a543498699139e0acc2648697139a1a24292851d06360c1c2e1846d06fa048448b80eb138a12cc257862b07f219743d7869f01fd0df634986970d3227342368695139e170c03482b3099204ac344852f0a4a03f436d86df0d3e1a8c3ac87b30836198419383ab0142057c1cc8a2c812b04ac135807381b21cd407e406986e6011c05686990d26147418d83070242245c03489c501d613945058073012a211a194c1ef053d025634986970d32273413584750d2a)) (q (ReplayFast.packedGroup 6 0xc1c096826b08ea036436486c50ee21e543cc86b1000e0224046808b0242246c04e85f10c3a156c2ae89a1126e073c014881907c601f2011c021006a009c34a86930fba0c6c297852b0a3a0c5418380070116022404680e7024217dc424891b013a17c401183711341008e34a86930d2e274423a826b025a008402480470d120c54183855b0046187449b878f0f321ee43b886fb0d92035405789771c5e09444aa814d038e057a013c02100921a54349869713a2011c297852b004e01ac4de846d0132156c2ae89a1126e0dbc014802b002a073c40c8849025e0f8c409807c8133026401386950d261f745778113000d01ae01380c500d62bbc34a869302270224046832f08350316013802100921a54349869713a2011c297852b0ab615744d0893706de0cb40148015039e00ac4da881910920f6c05fc12f04d611d4286807c813f0cd419c853f075d009e19380210d2a1a4c34b89d10fba011c344831b0a4a1474187833d004e26841ef855b08e20d5c4ed872f0e621e543c1876b0eb6027c0038a25006e2a040818afb116a03ec28a8491139612bc1fc8427082e26f204fc08b008e1a54349869713a2009c4d0855b0fba027c04c8547000e011c34a86930d2e27444d0855b00421f7418a830f060e02fc771829f157a06dc1a4853b02b2031476440bf9502026456980210d2a1a4c4cb828d16322b2c55e809b836e0632013c0210d2a1a4c34b89d10fba011c1b080270aba24dc7748001062a0c640bd8021067a1a54349831b0a56147418380890242039c48d8849025211041a1856680d71a4c34a80210fba3ba2013c361004e1a54349831b0a5e149418c830f00d624dc04d808b0426021c5128819020622d4551869a81370c544ed86950d261f7418d852b0a3a0c1c04c80070112048452d809b01ce212204dc6950d26246c010833d062a0c1c057844112ee0d0c7178066813300d4010406b804e151c34a86930d2e2744023831b0a5e0c640ad814900d621241d18087103101ae01086950d261f7401a8ea8804f008434a86930d2e27443ee804706320c540be89370aba027c0458ee880431a54349869713a2011c18c831506d6009c010806b1486156c2ae89a1126e0d840be406b80420dac02e86950d261a5c4e8806b0b4a1a8a035c021147e017452386950d2614ac29285e91481008601086950d261a5c4e8804700d6157449b8047004e0c6418a817d06d60d843498695005220640e785e7002a1a5c4e8802b109211d4135872d0d3a1a2409780d90f261b22035c021004e1a54349831b0a560c6418a8a9f00d6212404d89f701ce05f404c87d1126d01ae34a86930d2e274423a806a8133009c04f805d16221a54349869713a20c6418a811704862c540ab861902fa01ac04c409f80ba2c4454f86950d260c54187822315a608144af409b8d2a1a4c18d851d060e036c0928a5b0bca246a035c09b002a179c035409b804e1a54349869713a2011c18d852f06320c54042817d072d01ae34a86930d2e274413589db008e1a244fb80d9039e15a4364402186d60cf434a86930d2e274402389a107be156c238802106b21cc43c186c713b601ac424826b01b101ae349869500d6257c023869713a226842ad802113b627dc1ef847106d60cf41ac872f0f2a1dac344831b0a3a0c1c06d809f0136049452d89bd116a246c08a84c30a2901ae01080470d2a1a4c34b89d11342156c4fb802713b601745888a9f07be11c41b5833d06b21cc43c186c70e661dc43918689063614bc28e8319060e099410380d91092036c0928a5b1236044c04182fd03a22062010c6950d262684013831b0a5e0c6418a8015010a2064010817d126d009e34a86930d2e2744023831b0a5e0c640138085103209a403589a10ab602fa035c06b0d2a1a4c134852f06320c6c013808510321a5c4e88047062a05ec49b855d017f15fc521406b86360dac28e8307017e0d0c09186950d26127404482690a5e0c6418d8027010a206402e869713a2011c48d80d1049e1a8c035804b12aa054449b855d144902fe1b5859b093a1a4c34a852f06320c6c01380851032017434b89d10fba26e41a580bf08ba246c02686a3948e290c30b8a488b371a54349849d011209a429783190636009c042881906d614741838849003e00744d089370d461a9c1a1859b02a2048c06446a781120c6c28e83070246032a351c6930d2a14bc18c831b004e021440c8269003a24dc18a817a893b09a434986950a5e0c6418d8027010a2064097836b067a1f74295851d062a0c1c07381251092246c00f801d134224dc22083431372166c0268a35015e25dc717808b0426001c0c28eb888831a54349869713a211d4135805d138202c42748a6301aa1b043dc875d0882185c52d4269804e0dac34a86930d2e274418d852b062a1274073884908ea09ac13445f793d601744fe86950d2614ac29289f30bd310c420a89bc893b01744fe86950d261a5c4e8804706320c544fb855d0c2e24dc500817b08ba24e2134c0470d261a5429783190636009c042881907c6074434b89d101a61cb4134855b0aba25d44d0849d126d09a64fb802782721a54349869713a2011c00a85e9039e17dc0148027126e21242ae826902ca04b423a89f901b117de2f4836b06c2179c0e780150d2a1a4c34b89d1008e1a2440c812f0bee) (ReplayFast.packedGroup 6 0xc5470d817483e7225c4c6836b01fe250c34c86970d2a1a4c187830702fe06142c285350c1a0a7c0f98e7907b50dae1ed85a50a4a147425740958a9e2ad2023c53d0a7500861b580950042011a1b5c6990d2e1a541b580210c5a263c4c9855d12490dae34a836b13221574497862f1245264634b8695138e18bc4c4498d8a96153c70d8ac48f7b1ef42d0497f820e014a44bcee107920f6a1acc3230a7503fe4a186990d2a1a4c32080ff0a6a0d621fec89707f925de049840e92eb150429d49738a2619c24b8c38b08221be21bac3b506e91ef637687bc92df05ac0aa496d84e6178a4b5c103057e029a4b3c4d70572040a4b1c4cb0965257e2dd808b042607ea4aec2e70245256e033806112af075c043495585c209524a4c5131d81251e10987da928b0fa42d4493982d208d40ab466d84fa19b249bc12100cd24ce15e81d3063920063248643099e2002498ca21143e0c72496ca7d14f60c72494c1c11cf50fbe1f785a8924f117c065472b872a0e445f64719872210541a6c34d0e561cec1bb83b50e321e723aec5bb041e1d72118c4390461247e1f48346923b3a8c33a49178e760de245ac27502f522ce10a81f89163151c74981e303be051a3d1c5530f45086e10d89b291470fc40e7434d86560d341a4871988661c6244bc34d08660d22439c09303f9219e0068b628d0309bc340825490931544423c54b1a7d205e2dc840d0816110c3d5481387821dca403c6490c820aec2f348018582179a3eec22f03d91f6e04981fa8fb3152c6a8478f868e1e3c1a4425b86c20d2212bc25b0602095a3e8c08d084610323dcc54b1a311eae25084a70a651e8e2a8854b1b151e5e2a987958a9635f23a5c5b9081d1c661ff874f0e961cec39483770e320caa3c9c37b0f23397c200478f87a2118a390c4970e411e0e11787648f0310442004231846202ea3bfc3611d791dee135850c8ee70d741a347718d920bf23b6c6c90e2d1dae3a886e08ed3036c01947678026002c5ba4765840a07a23b1c16b02891d7e30b85ca8ebb0a4c0fd475b84de09523acc5ad0c92191c340866706391d5e10e814a8ea718e429d474982d2095233fc67f0b291d0e0d9816702a91cd636281e88e672d340068c908e6310d421c8c928e5f0fa40f185a88e4f10cc392c3b50f391c8e24b834706920ed4219872186f6397c370471b87a60d1a38cc34d076a0d1a387c5bb011e090c0fe406d863e16b4036470b86421bd237ec0db01491bee3b787be8df3151c19d46f58b5a3922378c1ed0dcb1b143a046e1892e100a36fc5a10db31bb434443e1899a12c2095c12b1d5d081e1f08206813f0c7c04f4023825a008a20cc12b0831050e15581428dab1a3c3ec46d38256394a134c46f04d1039e34680e68d671a3c359467984de38ba30fc68f0c3d03f609580fc8cef1a2c33b46758d1619e232dc68b0ce9186e347861a825f1a3432d407f825e01fa03dc12f00f5036609680d881ab04b406a40d7825a035a32ec68d0cb9198634686608cb31a3432c465f8d1a197a2d0c6910b411b4639386f88d931dc437246c58e321c2a35fc7190da91af638c86be8d6b1d9436946b18eca1af2355c7830e911a9e3c187428d471e0c37e46a18f061bd234ec7950ebd1a6e3bd86d08a2b1dcc28a46898eda1452343c76b0a2919c63b485148cdf1d9c28a42fd8e460bf2094c72105f904660948118823704a408d407d825e01f208ec1290239045634a81148cdb1a5c74f41cf826e073a08bc137022d04061928100818b0c7c062459f825e167a035c4bf00d519ae3488ef88c530c94370462788fe3b12312c1331db1188e09888728c3b0fb476345f78d2a39f22f4c2751d05021e09b8086810304dc0404085826e021219bc31f066d020e09b8082820704cc081438586460e12090c13102410cd618f833486770c7c19d440b864a102a204c32508110cce18f833286930c841a4434786420d1a206c3250819103e192840e87070c8c1c1438786460e1a2f3c6950ce1179634b86288bc71a5c31345df8d2e18922e9c6970c45048e09881228b9f1a4c34345a38d2a19ba2cdc6950cd915fe34a866a8ad30b0c756456780720e22286c2fd0a2a3acc392449d8e360bf2238c2fd0e4e1c92236c3d30f3911063dc86fa813700d404d441b836e056220bc03500cd0f7e102813c87b7386c1ed8ab30a9a2af21edc5550a9e2bba1d1c7650d550e5e34a86931c590db63bd87a2808f1a5c349804713921574498436b8d321a5402389c30c5e261a1acc17f0b090d5e24d837a869718dc7258402804318cc318802086731a54050897d0c5a25ea028c32f0ff60144400432f809a013c463431b935226942b2893e84d304ac13380d8840f007c0e4803f0e5907762e785df0a75073e0ee808282bf0fb42668532824b1a442d1411787ea020a08ac5e309aa19b2089c69504f2176431241018b6e024c20740e78566197a062c53f066d027623c84f707ce14ca04cc5150ba60472035c12b054a03b407e405d825e01042638100804f04ac157803f020100962d78325011a10a4206402384d611d428a836d01a900863498695004e21240108023006a017434b89d10fba0c6c28e830701b63aa4003895f012e022c4de81210b8e1a840db8155004a017a013c0210046005401a80490d2a1a4c34b89d10fba011c344831b0a3a)))) (q (q (ReplayFast.packedGroup 6 0x2aa60dc8598954f10e47194aa38aaa2ada53bc1b90b5216622acc131026a02442ac434f94da155453b411981fa04641a786d69543267c4cd4a9f85661972549c553145d2a462dd82930c852a3613a826d02ad2a2624c8402839f00b401983f5039d1f8e3fc80af0fc511e6019802d08f20fd41ed4a8583a20f8c092493584d611d406b893500f92a061378ed094fb09ac30d4a7b89321002539c47f08ee0d22537c6130c1a11242f241a5834a068c18e41158582045204ec3210686027419b84d30dc5247e749891f0b5129ae1e7838494cb09240ac4a63886e0ffa042c3f5010920e641c8a5f84e2055a41cc02d022e20e252dc371069129460c5818d033a0664526c1b5063929261f48591031206640cf85a8948f15141eb4a4385d20b7c4ca4a41890a12043714a3f85c20b644ca4a3b8c8a19242d685e69473151c01c89f70296051c0c582b513f928d615d818a946713f4516c2e50b9d28a616f85ce944300e451083b08b2b1654512c59d03b307642d4409d813a13dc371847707b528862a386f9070e0cdc23f84f109960f9c1ed4a1f8762159c50bc3470f3a057e277815e942713ec4ae4793892a1e4a505c9730cb9281e14d8186940306a40c449f9831606240a3814b13ee0ad44fc49fd932e06244fcc2db03aa0c724fbc14b04ea051a4f9c173029127b623b846493c305ac4f049eb89a60f6a4f0c147057a05221d8c03907090eb61d885230759276e306861313b311ec2f249d184f603224e1c4951385273e27884f7081d273601a81b7137b26f404d42b7831a0adc0c449cb800200e42058963081d27260d781e302a927160dc818882bf11e40af49c386f6270672f840292db09cc4b685e50bf6011a4ddc155137606324dfc3a106be0f6a4dec1551377062416c89b784de26424d6c18d13220622280c1b90a02101c17181228a0313fc280859c9323076c15b831c931b0d0c1ea494f9496278c4a1c137026a250a4a6c131026a26da4a1c16b005924ce09b813100bd23060998135011639ba02fc1b700bd22f62aa8ac88b0f16f420545858b0a161c16084d90b35225e046853f084e0cec75e840b081a0da4277815e910713ec08f486f88ee13dc1ed484d8cfa182a397c5970b3a1cbc0aa482389560e1a40ec5bb03f5205e13985e48f57024422c85b508151bce13e85e48b8b1bcc0ca426584ca171430d475989f21c9a063c06509f6031c17181208e4f0b9430485ce8d3311e424380cc8d2f11743ce406f8d921dbc037811a891312242f245d18ba214ea34ac4cd09a61032349c6a90f3e014c39380ba8043008449945a580421d62299c021102d14be01087aa82bf00840af409d80420272292c0211d7514760108ece87b70084299431d80420c720cdc021031205540ac819b04de0c72010c89700410ce645f890e862b03ac44a40a1929a253c316894a812b1b140f54021814200841ed83210d2a1a4c292851d06720c540034021812a0f6c19080210a7616cc0448a651c36154c528439785ae19d204ac3db0642008404a80a181422c6405083968a5721740578822895b214c058881c8673008418dc5b90a750c1e3db8674812b14ec2dc85b31c360f6c056851d0a56118c3ce83b5012a2b2c5378ab9060e2b1218cc89d11fe03a44bd4315895e19140c28942861f213446080ed11790c1e21c872081ff16ec1bf40a187b602842d2898d07b602842d2888281431494315851d095a03fc050899101fe14bc29283af012a0c1c512839506360ce40bf8942860f03fc2978525075e025434c86970a9e26f41ca886e814303fc2978525075e025434c86970d2a0c6418a830f060e12545828b0712620e544d680a08d3f0dec1da869f0f3926e611581e8934f16cc1bf49a588ba094a45fc98b01d222ba010c8970042025670d809515f51b3622b840e872f386c4dd436b811a393219cc695014226a431783388043008429286930d2a14d432088970a3a12bc56586430502122c34c8597035216541da8315060e386c0de839706d629bc51d812304a61b347208a508043225c07f852f0a4a0ebc34c86970a3a12cc4df8021150a2c84586849b10df269c2ab89a4804326fc292851d112e12cc07f852f075e008445f831b10de15142a3889701fe14bc29283af137e028428e84b30d321a5c34a89b9135b18b44d685571361008643785450a8e149428e8897096603fc29783af0d321a4c2cb814102fe22fc01089b8917f386c4dd8b1890df26fc292851d112e12cc187810301fe14bc1d786990d26165c18c8315060e069c4e0831b13862aa45488a33032206f4437812301d622fa4e1c0ff061e0c640d380a10d2a126c3168a6b12820644505431b8d321a5418d49c181fe0c3c18c81a7137e149428e88970966040c29783af0d321a4c2cb8a29150a2c8424d893f113a00fc0de8083101d26fe07f89bf072a26464c88b0c937f26fc512499181fe386c4c849bf8a9e26f670d8a129377153c56349b981fe1a545868b1115c22a043268391093626a24dbc2430191268e24b8400934314dc71a4073893201ca4cec8ef11a602cc41449998c5a23e24cbc0390315265601c818c9323153c55f498f8be219da492c5b308c520e60b580328d3f10cc20141f382d6051a07fc0ff0d3e20e207fc1f3112e26341b580ff0d3e24940108aab001e28ca492c69f0632) (q (ReplayFast.packedGroup 6 0xb1c16688dd092601da0a8c13103ee03a409b87fb054a20c4093813302a222e400e81cd04ce1d8403b898512161a441f1865b058e2374249890d0aba1cb413381cd003a04c4099830d062e00fc18780d9034e1b1c09c86ef02c9196e133865a930b04dc09887fb024e16342c7890100ca231c1ec832f0592275457047619062099c09b813101d21fec15281270d160b3432d4151826207dc07481370ff620c403c812702660c34293876102a20bb412f826b04c6237448688d115c6242c1f1849300ee17fc2f886011212139c33b87bf0ede2b9c328c5d90bcd17fe29683130bc5124e29683130bfe178a0a8c1f701d204c43e680790266194416482c7059a231c46e807702a2163c4858493130a297628f8313060a173c12985bb0c8d2616098867d0bfe24342ab8b1689270544189830d0a4e0c5c2d184930bcd19460fb80e9026e04c43fd86510df7074437d48af8cba243a328c12703ee03a43b082a51336267c418865101b122b600b80d88f37007c06c476182621a4437dcae3121519460fb813101d220c409b80170ff507de099830d0a4e04d40fb88af0bce194434ec5d90bae02aa32dc01d039a2a8406c46518a4e0c3409981f7115e168c2f385ad0262217c16587c9106214c418b88ad0b5222ac32882a110f6194e2f0853a8ca304cc09b87eb03a211d4135868f0b82049c238879b0aae187a2edc01506dd124e37a8174887f17cc33b41f7826204cc42f82cb10620a9c0fb88ad04d604cc09b87eb024e14c418b85a9115607441f18e4f02660c5c29885a90aae22aa0fbc2a70d1a04c4099885f059604dc3f5883100f214b418981270a620c5c0fb80770b52178c2f288ab0be217040e8865b0f761f0428984710cba098c260887b05e3177445341f78c9614b428f8313060a07dc2e785df0b5a191a0fbc1310266217c4188079026a17fc2fe8881019e02bc33e8a6680f3147c0988133061a149c18281350c56168c37d85cf05e217e42ff85fd019e01e421f828d1062124c07488bf0f9222a444080b503ed124e0988135019e149c186862b0b461f3448788dd121202cc0fbca5d14a619340fb8a610bb614ea21fc131026a149c186862b0b4604dc09381330a620c5c478880b1316223c41e898512c21a3426482b308d613a412f82cf0b52261c0e883e30a1901e6315851f060a173c2f88527061a168c0988127026a123c24c84930c36207c18a868d00f203ac414899d11de11ac343869d087d01e63468131026a033c09b8127026621543f3887d111a02bc12f82cf08d610fc52e87611c8a194c365849d0cde01e406b461b826204cc30d42f18df6149c186862b0b4604c40998af105e2186e07780ed0c622192178c62b0a3e0c142e785f1026e04cc44982f10c3620a407587e707c60f64448858d1111186e40f847504d6149c186862b0b460c543468493091e04dc09381330a620c5c3b787990b52186c328850d15ea03ac3f381d111212bd609b81310fe2074447942f18a4e0c3431585a3062a207c28f83050b9e17c457a82f0912704c409988f501d6224a18ac13102660c5257ac137026620a407582d30fce21d41f1858f112120a609b81310fe20f8c1ec88f30b1a23aa40fc131026604d440f80eb10510bc617782ed05e2124c2478131024e04cc298831708ea1dbc3cc87850b52186c32685a111e603ac4484af18c56147c18286fb0b9e17c4293830d0b4604dc09881270a620c5c09a85a915ee2bd4478880b131620f44c489870d1a0acc135847503a20f8c57886cb08e2042406a4af5826e04c40938285051620c4074890d121e1fec57a890a95ef04dc0938133026a223c45788ad0fd62094455828505162bd6346826b08ea07441f1847115e31e6c3c3861b0c9a1682577c8ad01d22432573c0e90992243a418c131026604d441880e910491bee293830d0c56168c09b8131026614c418b807715ba2b6c405846703a22b92233c133111e149c186862b0b46262c26482b3026223c427682d70d16049c298831708ce11c43e0867b0be21bec572c5a9130d1bee0938135107a04dc405852d06260f8c28684750bc62622233c13111e213b416b8135107a04dc405868b0a5a0c4c093825f04d6098c4b0898912b22b8c4c383e30bc62b142f88601130619ec4c284670df52b8e29883170b512b8603e835b02511dc6057825f0ee2047256ec131026618cc317833895b704c4099862d062b0c5447b4ad3861a0c5c0d34a9194f228241ca8a8293b309142db89d914df022c0fc49d98b6e091433e8a910c1a395c13c8ad314de190414c84ef13b2176c29d8323064a12bc0ac852703660c72569c67d048a16dc30685d913b309142db867d0c1a276472b4a6f848a16dc306847b03ee21cc32186490e1e17645378ad295230a4c54882c103ed2b5e136825895ab0a4476a81fa94b72afc52d4ad389de1182565c00f00260e72563c4fb02412b1613c85dd0bc92b0e0de818c957f0d241f3879c816f041c05b4abd8b56011a55dc5b30c911e3654484990f19198e2d686630c8d2ae62a3842706752ad6382874f03d610040ff8411015126de16c814b136e26ca437c35f1d791d2e1f285b90d2a16e43a5886f08191b8e18f86e28edb1004725863482370b2c147876d023526961898131060a04d406489a501952ace576854f15612aae2a685551575) (ReplayFast.packedGroup 6 0x2a2c32385bb0b5a29c42ef806b146e01942c781c314da297411688de80d704c403c812513ae04dc0fb806b0fe223cc027858f118507de09b81310ff6242c2c7832e80d70acc2648131024e04d4270806b03ee0f64132858f104e09844654265856613240988127026a20cc489826188ea19c472880fc83ef04dc09887ed0b1e1ff2035c2b3059201ac36b8715051d04960998131024a2194293830d0bce04cc09887c5026a05460fb81dd01550496098813310be215403c852d0626192c3188a8f0c8a19f43238a8b0b5a177c54388630133185c53f40798a5a0c4c09b8131024e04cc1868527026a01e40a8809901de03b440d87e515c6218434883e3024a098403b86fb059a168c33a88650f761edc25e82a70a2619bc32e84750b8217944314261824a04cc0a8809901de04dc09880ed0fca2b8c43083e30d221f14093830d0a4e09841328a850f0a1dbc25e84b910ca194c42d426582a2026407780ed04c20494099813702621f94571886107c607443488135103601e42968313024e0c34293831705a217c433e85a3163e219425e82a70aca19c4343876f061e144c758865d0b821794431826b0aba099417e884b10a20b1c09f85e910a609140ba42d1826604c429683130bc6155c4314261826604c409a881b08d611d442e865b10c504960998151013203b407781310f8a0c342938125054e0a8443288510bce07de2f085d0824b02640a880ef01da04c409984e300ee138442c8593109e0b2409a881b09be217432d886304d604dc3f28ae310c20f8c0e881270aae393a04cc137026214c418b80990fe21bfc5718151103e07dc4498475024e04c4099809910aa12fc168812500ee138c3b78785026e1fc44798a85026202640a881f71126155c47941258a620c5c2d4813101320b440a8881f03ee224c23a813310aa12fc09382610ede1e144798af50aae0492328c6cb01b109860a881f7112604c404c87cb00f2137c24884e111de23ac2c688f30b2611cc13089951601098633e826088e704c41a183c911ce156c57c42618a5a147c186852708be11942dc80910c8e194c20641f785a204c404c815102661efc13081f709be138c477865b00ed0b4609880990a620c5c348865084c304c404c813310aa054440f852d062611bc235847311da23bc473865b00ee2b8c57a82610bc6179456286010bae233c4698315055a098c16886d284c304c409b87f10266215429885270082098447447bf826204dc3f88531062e1bfe1f1865083ef054409881330132215425f81270ede14543d986cb03ed19462d488f283ef054409881330132215425f881f00f214b418981f70b8217920fbc131026e1fc40998855061a149c54f88f70bce176446782631159026609b813302a203ac3f38ae311220f8c098809900ee1a2c0fb84e5103e01e42968313024e0c3429386750f7e1bec2d18315097a1dbc23a88930ca2179237dc30d0a4e28ea328c5c10f76144c3df8127026612f432e876f055a11bc43c85dd11150266099815101d614c418b80990b52224204cc1f702660544075881f00f214b41898131026a026432888930926196c43e80cf015e299c33e85e28ca304dc09980eb0fce21d402583e303a21a44272881f024e11d437d876f0dfe1e140d6854f024902660fb8151026e04cc07587e707c61a44272881f024e164c444804d0df6194444984930cb621f444680af08d60262328c4750ca11bee09987c7061a149c25e84b9112a222c329c1dd0bcd194609b81330fce0f8c0e886910a5a049c298876f0cde14543c287470d4a04941de807d0ab60cf400a836f110907de09b813302a203ac3f3881f02620bbc16b810d02120b4c167807710ea21f42c784931122224c1f18017126905460a88531062e07dc5724397930216444a5426989da0e5a0fbc13502a220f40fb898908ea09ac13487d30266223c09b880b026223c4093830d0a4e07441f18267117e168c2f385ad0ca20444155865312b1194609a883d026e202c09888f1021a042416982cf126a252c4b0859f802a00745408922822304441f181d10a1a0bf407d85c30fae167c08380d482230744088426783a211d413582b304ce0446088810b05fa1f5c06a4267856613241f181d108ea09ac2868109004507de1348151026a20f40998137101604c447880790a5a19440fb826704be098c491896112b22b8c249898700ee0f8c27686f3026a20f4099888f026223c409385c10bba17644c188bf098611bc505426982a214c418b869115c907de0a889850ca207dc09a883d0266223c09b880b026223c403c852d0626049c17e8ec10fae144c4578923003a09a44c186fb0bc922be0a889850ca207dc09b880b00f22b8c45783e3130d261609888f102660b5c167807709262582328c13302a2223c09888f1061a149c15582b312b2194445f48af826a20f4099888f026223c4296812705fa3b043eb85130de61bec4c184c308de143408580d48f831f5c239879a8df717042eb88bf099219720fbc13710160744571898682a301e409b8131024e04cc41881f701d20a943fd81510a0a143c284846f08d611d44838909121a059432d80770dde1d8437d84708ec314b4098826704c622e446885dd0de51bbe296831302621f043da86770be2177c2e085d7115d196e29683130bfa178a0b2c1310266))) (q (q (ReplayFast.packedGroup 6 0x172133c68d026e202c09a883d026223c4050852d0626049c13385e504c10ace07c8137101601942bb8581130e25ec02084c705661b7438e42b3826e202c1f181d100ca1584155c6ed0b4103e6050806505e60bd415780f905560acc49e8959131615dc4c38565026e202c1f18135107a14b4396846f08ea260c56282608acb24f44ac8137101604d441e8313062e005400e8e89124513a633083dd12e5119e09981370fd6223c050806503920744438857706710ebe28f830507ae173a1d4c57515b50dde1f186d90cd50d3e050834f00ca198c2e08561026204cc09a87c7051e01dc34e81310266215416b84e5062a2b6c25e83770cb10d3e03286630b8202842b08131026603b407787c5051e01dc31984e3059a0d3c43282a7025e0dde18387a8869f04d4099869c841304c409980a100ca198c3e4828f00ee217c16588310b82049c1428add051a176443d82631d823a841044339826204cc45580e912150b461eb85fe851f147c1828abd0b9d0986050826113110a26050813102660ce2132c19f030d0986098813315dd064e05081310266258446980eb10f906462bd8752823719f455d40a1823606e40504125826e04c448088150096254208dc0651412061c0cf800f14d103f61e78388814329b42a78a7e813307442d0407983a20f8c36f406f88ea1dea035c3250a7501960358099026601e40928a91061a149c504806f007e227444380650c5618c42d188a080cb019404c813300f20494548818f141201bc01f889d09ca221c5418193061a149c547811b147601340c38593113501be03c8099026e04945488809101e01bc09b830d0a4e18ac31885a3102101be03c81251522026409b87c3150628240c88a6900de0c3429380fc80d70264037813300f22a0c0928a791522019409b80a1151e191c325856f0ef21cfc1bc837704c21fa440484bf059601aa130c3b5026e04c40268a3703ef00d403040a180f202640928a9114f20c4c1868317060a028419287d5092a24b208cc261135218cc4da40a180f20494548806f013207dc53480a10a4e0c3431585a30232250449581410a7504660378079150619347248a8681fb2a3c32386f50bcd028603c8133024a04dc04c8a9100ca147c186852704ca02843f48809101e12fc15280fd0596139436b81190e2a02bc058828f1006203431586330c621c9c2d1881884cb02640998079024a2a4403281351076210441082cb097e0994035c2a500d509961868527026a18ac31885a3108502860ad8137026a007405041f7813201bc03c8a83024a2a441868527027207dc2f38a870c8e2a3c3268ad3128107de09c809900de01e40928a9103ee191c5478ad3127e2504318893a84c317bc316862f12f508b60dc815483ef01e418685270b4601b40098a74814300b44f240998a62149c09283ae80df01e40928a9114f22a0c189830d0a62149c18b830500de16cc2d585b50b462a3c543892d0c9a12540fb406f826601e40928a79152201942968313061a14c42938317060a2a2c050862b147616b42dc86390bbe24b41d7822d013201bc4d484bf114102665438a830caa0262116c4e509d205464e0837881332a0c543865702a202645044151826e04cc3f48809059601ae147806b0e2d026609980990076227a04cc099150d01be5438a9113ae04dc09381330a62149c50483af12fa22844d8881105960a9430c806f0e2e0a3a050c079151604945488a830a5a147c189830d0a62149c18285a3151e173c0508a870bbe19340a883af1369054603c8a830c9a054431985f31325054603c8a830c9a17cc4e340a18a3e0c142e78079151e149c18685a31516049453c8313062e16bc496849502a201e40928a910a62149c050862f03ef0ebc4d440a180f204dc405855308ce29b40e281b90141054603c8125152214c429383af135504964ca856700f20f240dc834e80cb049403280790cfa2a2c2a58a7e824b1bec0324101820218c43178910820326644784065826201e45478a830202193454380650ac6147c2988527060a04940fb88f10f9623a4461862d02a223e20fbc51f026214c429383050c6218bc3e688ff118e24440a8c5cf0b2616ac29d85430ace0ea2092c13100f22a3c54181010c9a2a1c03285630a3e14c4293830503520544318862f0f9a23fc092891082a306a40988079151e2a0c080864d150e01942b1851f0a62149c18288f10f9623a431688f9024b173c2d5853b0a8626541d44101826201e45478527061a168c032812513ae147c1898317060a243c47b84bf0c660a9448d85cf02a207dc16482c7051223344718a710b2618240808567125a125453c41f7826204dc3ff81d1024e07da0a8c135026220d412f826b11c6124c48c4065862e14c40988527061a01942d18079151e16a4479890b0c622452032c13100ca1bec0a8858f0b26240a0a8c6fb00ca04c40a888c50b1a23220a8c6fb00ca049403c813102660c342938135045a2b8c3e7891502a2179a116c67d0262275c2968313026e049c09a864b09920acc32385ad0bbe09842c688eb105a1fdc116890484c30acc26481370262049c09a883311e61ff4489822d8592071413581f785fa01ae20280fc80cb019429883170b52149c1868131122a179c3e7813502660542032c64b0c8a0ed43158079026214b418981370cfa) (ReplayFast.packedGroup 6 0x4d40998825026e005c3f5410180de03a40998027111e0a24153868d0262217c1658135104a01942b0852d0626049c35785c30a260bf4097826b0b82177c13040fb804e04cc098885f026e1fac02688a5009621dc05080f900ee01bc074807b111e01942b0859104d21ef419c40f9826604c4013885f026e1fac07c88a501f6012c2c9887681f7009c09980f9114a0a2403784c1114e04c405084c50632140c44782a70d1a01ec42f82cb026a209409b87eb024e1dc4440849304c209ac09482fd06b61b2403e811d002a007c058889911520d0c31340f98266009c144806f0982229c09880a1098a0c64281888f054e1a3403d885f059604d441281370fd6049c02687711102124c130826b02520d6c355807d002a007c44c861d0c4e0dcc19e83ba81d30a240988133004e217c09b87eb111e1f2405080650a3e0c14315862f0c9e017403b88a50b9e013455e81f7148901be0998027111e0a24153868d00f604c442f82cb026a209409b87eb0142049c074862f00ee0174452804d09d61dc403788810926098202ec62b0a3e0c14098813301420a24013888f0c5e01dc2e785f10f920194296831300ba2af42f28af681d304cc013888f054e1a3403d813110be0b2c09a8825014201942b0852d0626049c32f87a90f661ed43db847104be09ac131888104c221ec249807709da19dc3b785f108de0bc42ef407b8266009c447813110be0b2c09a8825026e1fac3e480a100ca158429681270a22142c1ee83e307b20c6419c88a50af215d414482b100ba197c3da847104be09ac440896d04c101760508131026618bc020c58d00ed009e05080650ac204c4013883101d203e407d805d05da0a2c0b2826108ea01041448ae701ce1ebc4cf80d90142009c0748131026e1fec41880f901f6017416488c7058e040446e40418142009c41880e901f203ec02e816504c211d40988133059a01dc16488c7058e237409b87fb054a01942b081270b1e0ce41f1810d061e160447f8041098e04443c285c30e8a1dbc03d839b0772164c4804111826e04c43fd83e3013104361f1803f032a1bdc2e1807f0203005400e8a81117103ee09b81310142009c07487fb00ca1a443468339121e15d447f804113a503e609b81310142009c07487fb038a074446383390b1e04dc09880a1004e03a43fd81d10672019409981c9061e15e447f80410aee0a2432281011461017609880a1004e03a41528831024e04cc186852700ba1414284846b08de11d4484890704c2196c3b0807708e21bbc3158add0bae166a02ec1310142009c074883100ca1584099805d04be09ac13188dd04c22344249807701aa0a245738add01ce1ea43db80f909ce242430085fe81f319dc2f885fe81ab14b418685270226176455d859a80bb04dc09880a1004e03a43fd82a5106214b409381330a6204a42388ec105fa1a8435386ed0f6a1f5c3e088fd00ba035407c850d098e130c18c80d904ce241a07cc0a1004e03a409881370ff60a9403285610a06168419c80f90512197c080858d0b1e0cbc48040f9826e04c4050802701d21fec15280650ac204cc2bb8575061e23fc01f8acb032d03560938027054a3b0402e81290dda0d6c09b8131014203a43fd80650ac204cc03d803f00820c3c18c857901320ce202ec1370262028401380e90ff60a94032856102660f741f18319067215e4187803f0b89009e0508065062604dc098812702660c1409a87d311e220f440580f901aa04ac130868f08ea017429e8663075e01dc16b84ed0222261c01389810b22252c55e853b038a012c2d881290ee21a8c0c981ad029a094a013c127014204c44788137101604d441e812b04c21a3c23a80d501f204cc032805d0a7a1f4c33183af00ee0b5c088898709da009c2b083d9009a03ec0e4893d0aee0a24264876f0f66198207dc1290a1a0d6c07d807a80bb04d441e812b04c211d434780d501f204dc405813111e20284093805d130e07441f18111021a042416982cf126a252c2cf819280bb009c09b880b040e017449e803f1455081e09a883d0256098423a868f004e03e409b880b026223c405080650ac2049c09981c9038a24f44a582b30af2163c144897b00ee132433083dd09da25ca095c52d06261794032853d0fa60b4206ac02701f204dc4058135107a04c447880a100ca1584093813305f2097c1358263032609844ac849300ee13b406a85d90bba0a244c184c908de198420c87b3007e01043b7893d06320f8c2bc898681ab04d441e826b04c2097c0c9852d102d009e09a883d0a5a1704013825f04d6064c40b8260804f04dc405812b127a072407c8135107a028409380d50a1e142423a802704c210144c282fc81ab04dc405812b127a00fc0e48135107a02842968131026614c4103897901aa142c26384c30e5a0c644c18267802a39fa06ac137101604d441e812b127a00fc0e485c101f204c447880a10a5a049c01385390db6101400e899f12460354379810904c21a3c17e412b8b8203e409b880b026a20f409888f101420194296831305660a2434684c900ba0bdc0e889870bca15e4130897b08ea0f74020871d02561b6c085899f01a901761598289026e202c09888f100ca099c4c3857912f60f74020805d06b601ec025804d072d017609b880b00ca0acc1448267130e15e44bd80f90dba)) (q (ReplayFast.packedGroup 6 0x221a011c1d107c601ba00fc1330142019400e8663004e12f425d848d091e0c544438b010b02265a00ec133004e028401180eb103e010425d84b91116007c03280a1004e008c0758133026e1f9c00e889107c60744025881f04d611d42b08071020e035c15586c6803f04cc00f888680e304dc09987e707c6074405f401f826e04cc3f3852d0a62005400f8e7f1109010609b8133004e028401180eb0fce007444884e50096207c23a868f00ca1584093855706ed007609b8133004e028401180eb0fce1394025881f04d611d434780650ac204c4093807b003a21a402085150d121dbc35286cb0d4e1ecc03e886d039201d4443857500e20c54158862d0a1a01dc169858f10e901f603d8133103e09ac23a856106260c5c2bb83150d6621e409f89af01b101d609b81330fce14b429881c9008601fc1ce8015003e0c9c1b8888480e301ec2b081330af215d4158865f0629010601380a1004603ac09981370fce012c40f826b0d1e019409883dd07b2221c444857910da16340e4807705ae01c4027401d80ca028401380eb00f604dc09987e709ca012c40f826b08ea1a3c098812700ea0f741ec8887111215d418a801d0c5a010200ec0eb026604dc3f38127103e139403d807507ba221c2ba83150af20ac400e81cd0ac2013c32f81090f5e267c06b407b826612f425d83150aea221a03ac01d039a01be03785150d4a01f2027c13702661f9c2b081270a160f7444385790aea0ac418a84710f6a197a011c131026e1fc405080650266013c57a81c9038a0c3c461857911d20f742c78022809f009c098813310aa12fc09b87f10096028440f826b0d1e01942b08127009e01dc038802307ba0f8c1ec88e911e623ac2bc85750b220c3c18a88c3055e197c16a8948804702840138131026601dc03884e310aa12fc025881f08ea1a3c03285610a5a147c1898127061a149c18281350ede1ecc07383150b362aec32485bb0b72008c056825508c62672038c30d0a4e18ac2cd8ada80bb194428a404f804e04c40998855097e012c050881f04d611d4347806500ba04c409b87f10a5a049c298807111e61634414858f11d619bc28a88c30e8e1b2c328804f077a1e6c00a833d06de239a038c561024e01e202ec1310142009c40f804b00ca1584283849109c2137c47588ef0b1a23cc09881370fe209ac23a852d0a6211cc04c87850f0e1f0432885db11cd012e01380a10a5a0c4c098804b01d603b447a85e50096028401380ed01d604c447a80650a7a04c43e582d08097009c050852d0626012c1a785e4809b11741a4404b826204cc44980ef10c5009e05080650a5a0c4c09b8133004e1f2444787eb009607240e88871067215cc02682610bca0f5c2f1404d80ca009c02580a10266223c09b87eb03a20ce40268467051207244388579113a13141ee8573039a21ac0e2887705ee0bec098885f026a20943e48561024e0c1423a805d01ae02b4057810b11021dbc33c87b30d6621ec0f8853a80bb009c0258467051204cc09b87eb039221c403280a1111e074419c8579113a13141ee82f505f604c442f8561024e1b0c4cf85130d0e197c275805d114901be083810f0b06035a026c133026e1fac0e6886b038a21dc1898317002a01d4038817b0386280a025c1310266009c42f8135104a04dc3f5888f01420c4c18b806f00f6041c025804d10ee22942c980e905e60a8c150887110f60354130847501f2035c00a801d1d1221aa07cc133004e01ec098885f026e1fac0258877009a22942c9888f014201dc07d810f05960c1c36040e9826204cc050802700de01ec42f81370fd6012c43b804d114a164c03b868b01f6043c083888f059604d4412852d0626049c07c810104c203a424e899b0f6e267c33b80d70be211bc2ef85d7114d040623a826b0e3d03e607d8133004e04c442f81370fd601ec050810f00de223c1658135104a1f240328313024e0c5c00a801d10d603e4130868f04d612744cd87b71d62040433a810d00ed03ee09980270262217c050806f111e0b2c09a88250f920194093830d0a4e03ea03dc06f0266009c44780a10262217c1658135104a1f240328127061a149c03d80fb8c560a142cd85c10a7a0ebc03b868b0412098423a826b13363ac407d407b8266009c09a8825026e1fac00b807a821b18e44ba817c820304d40998027104a21ac07c826104d611d418685270b36170407dca7d0a96187a07cc135026614b434e86f280f701bc03d8133004e223c098885f059604dc3f580650a5a0c4c093807d0b8603e407d82610bbe03a4089866310f6277415082fc81f704cc09b80270fd601ec03e85c300de223c098885f059604d441280650a5a147c1898127060a1a3c135893505fa02b405780b105460a8444088a910e221ec12a84630afa07c403540f9826604dc01387eb00f601f435687b70b86223c098885f059604d441280a10be203e41308935015e02c40858881115219dc304807681f301bc0998027111e04c442f82cb0f92019409380e901f20bf415182a110e221ec2be80d50bf214ea07cc133004e223c3e480a100ca04c4348868b13ba0ce403b86390ae214ea074c1350266009c412825f04c6220443d849301a901be03d8133004e223c050813110be0b2c09b87eb00de140c07480f900ee03ec086807d0d5a04043db898e821b) (ReplayFast.packedGroup 6 0x333a1f5c22507c7034c05c43dd847605621ecc0131a550eee0448c868773022464443af811232d21cec0d907390ea60448cac873b06dc4de841a873705540ac826f02f9058669581611a1d0e5e69a853f1ab10e1e11d899086ef02245ab43658112326a1adc67301410d3e0dc818c868b08942034339849e055a197c6c50f4d0bf600582fc863315345cc43158a9a32ea187c54d198d0c1e2a68b5485fb15345cb42fb8aaa153468c42f98a9a2db217bc53d05eb19f45128e5485cf06f40c4412185ce0482179c245080d0bc628b852108c10bbe278896285db036c1a98a1301910b4600082d1057a0ad40c541dd8aa60772175c45706910b5e1c4838509de0f8216ac223057e029213cc2790bc90b4e07b80f285a3022c5468222859b193431a427f8a6a09fa093c119024e317a165ce3107fd0b26392837a858f000414242b785b20c72159c1590eb60552157c535055d0ac61b28348855f110c539840a8557036c06e80c102ae05640ea817c854f08e44e88156854b07040ac82e50b390a8e33e8640854305bc0ab428f826a04cc051428b98aa152c62c428983720ada133c09304cd0a160dc810084ff19f4306426b892e0de2134c5350c1e183423e84f908c1099e12281f884c71934146876c84c314d4127867d01aa055c306844d0de5010e121804284bf0d8c1a34209812607e2103c64d051a18d20fbc49706f507c60f885530a9631920f8cc6703bb153c63d41d1888e102a0e6c537000d07260c78a00838b12ac411874b071106b626583da832f1c8c6254195989a153c62a4193840a26e20c8c0e3063905e609a8133015504662aa811882ef07b431b82250ce6184a0b2c4b1003904be14684991c7504b67348e6b08fa0d12095c3c9070a285c1c441298aaa049e2a78c72823b317c08cc54d18c9044e1408118822305ac41c410f8a8a26da04ec5470139043601c89fc82130d744df41019376056207dc01d0b4903e609686d481df150c2178ebc81db16f44bb40eb82f20c440bb40e981221b32073c9cd0835036601a893281af023c4a6405f806a017a06ac5b31cad02fe2d9884c814306e42ce40998b7a251a03fc035158501f624286f280f709fc2444079863e290203bc0930b0d01d62de887280e3151c19b406f8b7a1f6a032c15702b205a40b38a4c80bb0fac041404f80720e1a025c54d18a9010e04781f8808312dc28b84b4804f06cc0ac4023849e056200fc12d04c63b0200ec131026601942b080a1004e007407680ef004601dc025801f0a06141c270885900822194153865f0f621bb4099813702621f942c6809910c1010609881330142008c03b8027003a03bc07680650096007c24881370fca1f140208639032214ec42b857d061e010c4cb8a1c80830c342938040809704c409980ed01de1f1418685270c56186c020c28f0b35007e09881330142008c03b804b004e0074076813501de206c23a81370fca1a3c0328561024e010417582c9109e013c00f88650cbe1ecc3b783e30b1e218200fc06500961a3c0508027003a03b40778131026a04cc40d847500820bac0118077009e01bc36882ef026e1f942b08127003e1a24376807110ae01d402e830e80eb010c0ca4071803e1584098813300e1013e09881330f8a0c3429384bd097612e4432885710b606440ee859a808304c409980a10096009c00e80ed026a03bc40d8475026e1f9434780650ac201043c3804f061e0a8c0e4806f0a1612f425d886510ae01c62ba85a110c101be3da85610262049c09985150cbe007c432404f826604dc09887e5024e013c28a83dd07c6215c2bc8860809f04c4099806e8083012c0508027003a03b40988135026603bc40d826b026e1f943478065024e013c187804100df12f425d88650b02215a020c0a1026604c4013801d01de049c025868f01da04dc3f28135103609ac027830f08ea01942b0804110ca01762bb807910c1013e15181c908e1010602580a1004e00740768131026a04cc077881b04d611d409b87e50d1e01942b08127054e197c23887b303a207243b78861061e0f742bc88568047012c0508027003a03b40988135026603bc40d826b08ea04dc3f2868f00ca1584093863309c60b340118865097a0a9c32f87b30f6a1dbc23883dd07c6072442b88610af20c3a011c01d059a009c2718633009602840768131026a04cc077881b04d604dc3f2868f00ca049c01184bb10ae15d42c08861061e0744151891c804701940508027003a03b4077801f059a138c319804b026204d4099881b08ea1a3c093866f0f6e10fa00fc133026e04c43f283dd07c6215c2ba8860803b009c09881330142019400e853d0cc6007c07587cb075e01dc27181370fe212fc2e0804b103e11d4347812700820f743b787990045010601380a1003e03ac098813300ca007429e86630f960ebc03b84e3026e1fc425f804b103e09ac23a868f11d201040278579061e0abc01f8538809f04c409b87f1024e23cc1f1805c808304c409b80170fe1007e0508027103e04dc09987e7002e007a011c5f314f9007e09881330142019400e853d0cc61f1c1d78077004e215427281370fce1704025881f04d611d43478561024e007c011889100820bd40e4886d0af215dc44384e9062901060998127103e04dc3f3813110aa1394011889105ae01bc1ee804f0752))))) (q (q (q (ReplayFast.packedGroup 6 0x17a417b8391023217642a78545069a004420a84c917f117a617b8391023217642a785ef0aca17a22f7c54500a613246c745e980a6132467345d98a8a014c2ec8545069a004420a8c3c8bb337ec2b28cfc82330bdc1c881e70ac20c9c05685d90a9e15242f480130a1e334c24b826b0e7a152c34d875105ba347c37081950866041c08c80f5051a34822f4c5610bb2153c029801309d6344a2ecc2f707221584193850f0af6004c2ec826b0e7a1d44370843908661c1c0f38327015a15242f48d5d045607b414681191abd17a60098d188767153c67442f785ee0ecc00884c9185a177e2a78bf08bbb153c5f745db820e3a5a1d9c561064e0e141d980110b02153c0298bee8b03014c61043b389920bde2c082f70766151409c85db0992153c6cd43b38ac20c9c2ee838580020f2409583850a4e14c41d945dd8a8a014c6fd84c90a9e363a2eac5d51a7d13161468e5c85ef131417b80130a1e153c68a42f7898a004c2ee8561015a0fe4193854900020f24095879d0a62147c29682d705ee118a2eec0530a1e17562a78d128a1f158427544c5898a004c2ed42dd80020f4c03f846d037a019c16e8ac6898b004c0298d3f00022a74095444988920d22158c4490561014e04580530989130e27784ae80a7022c029449d892e387a029c4c30a8a150409c8053093a143c2ea854d1ba117562a685779ba637241c8856519ed131602984c48987022c261455783ca078c01844c38986014c2ba450b87221592262c54d011a3732260c00f0a15077e0ef8944888f0a6c0c643158a6a201a08cc53509d619f405f80d50baa1884321829b04a1014e0298447023215341cb41198232151c2b085550a9a014c2758d18823315542a68053088e15dc69a40538112014c08c83150a7e15346664315888e014c18a41198232014c2a6830e870f02240468ca8861f02342ab411981120e1c18784970a9a046402984c10aaa32aa260c053029a1314260873f076e0dea187c08900a6127418745c38a9a33b225ec54d19550d060448c7e85a31b841a0837a8233177c08c8543092504662ef84470911014e08c8053088e153416883a3811a378a168c53f0b85046616884bd086e17742aa854d19da0e8c3908755076e1b1408c42d1897a170409c84c505a238e45318411000205e40dc828909d606340ac82d9033512de1a280ba80a7153402943a3886e1b821cec08d19d5014e2aa85e900a602346d040538bd2161c25e85dd0ac204e41ce84c50746014c0468c7680a700041db810700a606a425b45e9897a177421b85e90dc21c843aa8e39076e1b1426281199c4e0a0403f81188bd3155467685df8ac204e427545dd8a9a1772262c20500021ba438484c51c4d177624e850d801e30b225ec54d088e02342888437093a17742aa850d1a0e12f41db87208bbb38142a18dde8b1f163c2a0853d1ab5097664c8545199d050e12e81428bb735242a28e048bb333742a28d068a2b023428a45d78112331a2e8c089190517160468089192d168e0468d50888f111c00880130a9a15045f044478022111c2d145c3811a382a2d2c08d1aa5168e2a68c3a8b1f35642a28e1489bf022464a44478a9a02341c3858f0722111c2a284df0b43004461b44df892e15941bc84190e7a10dc3b544478a9a004c2c78391070e16842238565011a137a2b2c4971cc2167a223c391088e02342b2849706f21cf41a0876a8b43158419383b70af6111a2cfc4151345111e04685650e4210dc22344df8aaa137a2c7c58f0aaa12742cdc54d1b2d163e264858e8b23004c0088bdc8b1f153424e85610aaa13ac6cb4587811a34122c1c54d185916062b083270af717042a445798af215042a38c148af32f6429f8be28aef13246be45758a9a34aa24ec08d0939124608384908ae330442a38bde893b153424e44df9a2e0e74629449d89be15c4264849c8ae3130c26f8d508acb38342a28d508aaf02246654539811635aa28bc5430a7a305228ac0891909144670685431bc5143e2a6850e8a17153460244df8116137c285450f9b7e151c695450b8aaa1534285450d8a7a150c2a284eb0911142e0008ad11ada13240dc828902b213ac51f819a8a13003459b45078a9a2f82282c1e100b9132600084c88a0700b408b803289d7000425c44e7974e0e745ea44e38a8a14f45f144e183be16a226fc4c30aaa153426f8011001215342708397073a1584271838709d610fc273843709db041c23744eb8a9a151c5c784e9837225ba273c54d0aa2357425f8d5e89cb19f43974397872e15042a38de889c731542a38c6a89c30bec2a3848888d711ac6ad44df80022f845fa84c9837206240a08154898f15145f044c38026003c09c84c2898b07a414082250316055c0c7815b07bd130e00085550a9a304c5fa853f09711306655839d189112fe33e81b90e5d12f658784bd1b590e1e2a685510aaa00046768a7f1a1206e40c4818d02b2055416c8386897b039c63c44bb8372008a25cc1b9096f0a240c4815503b6069a25ac08d011636f2255c0f50d6a1c2224ec5551b41124e2aa854d1b59124621e80ba891f119c3b1821d063912362a68d34873b00041ce44898aaa15346be44758116323a239c15904de0552238c1e1073511be146878c88d7151c6f5446782e608640a2444d8112323a223c54d087f022464c44198112) (q (ReplayFast.packedGroup 6 0x2d2a00fc101003e05e40a142878002022452c828482f30a1c16b832b000217a42088415073208840bc828487332a1c142432b8232071c1c88001092e142c24e800d0e6e1cf439487750ea20cac208872304c627ec14242d78722046400282d7069a14ec20a8cf10b5633b41bac54b19e50b5e08c83910a161274391834d0e6e10443ba826300222fe2165c43905961f72143c1d30232071c000800d13de0a120e9c01117e1007614f801c838f250c0e941438202046400281c70772137c2d083910a1612741a683650e7a104c34d87070022050c1468ecb0cbd050e24b814306e9071e00f85610002071c25c8cd2838f046408081c7003e0fe400280010a16127439e87510dc210e4313853b00820a0c142840705120c14552801d048a0a7a141cd1f0b5634720e3c01f00022a641428d14803f17bc00f41ab879204ac3ce853b05ae147c2968924803f007c0d5854f077506ae00f86530202105c1c8850b093a1c8c1a687370a9e1dd404484110232098c66741138b5617b200fc113003e022c0088bc48227194c08080ad003e06ac2a9822b038e079c1c8814d07f2158419380410226095c6868495075a25a2089c3f900820e442b08119000a0004193853b075a16ac141849506ea25a414086050316044c0ce857e850700445e941c782320014742801117a106ae2a78d00803f194c08081ab038e0e44285849d0e460d3439c87370e7a1e7c37587750e0e104c20880110232022c1318c09045607b4146801e84c708844908149031e15bc32585ed039616ac33641c7838e1054008808b180630d424c8262838f071c0088c30838f02b40a68119000a14ec2d885ab04ae198c2b08327075a0fe4020822b0aa638246198499073225a20d5c1010ca60464002808b0cc20e44285849d069a1ce439b873d0826154c3cf86eb0eea1c1c315801f0a763a142d68dd6803f08ac0f681e905060a1c0ff81490296056c0c7814f0ad615b42b781c70cba1ea42898441003e02dc0d546638aa6372a330c119000a3a142a980111865197e0448c9e8ca7040432983f90002197c1e482d70f39197e08c8653000a000429d85b30aa62a9409546538ca6153c21f46538ca606421bac1ed1c661c24219873f06ea1e72329c6530a9e195e0458d2a8ca7040408c800504561744285849d0e7a153c2a9870703da0a346af86279d0a14ec2d68d608ba3153c6a445a1811231f2080c08d0202168229cc49b06f107ce2a98e0e83a727844b7816b03e6055c0a481d305c22a3418e439d860a0c4c12a42dd951a0082080c54b011a0b742b081190002101c0dc810106fd0b7608c80050002153c2a5839d0a720e1c55b8da7015a04ac7428d951b520e4424d828d06f21cf434d80f5020e189a080c72f0202181458540c381860b7228ac54b1a0513262da853a88eb0464226c0051d0909766908e851a3d0466044805304ba04640088bb887fb117423643b988ea023c226425d80022684009811904ba31f42a083b90232097463e825d0232151464585610a2a0c9c1c287190ba10b1e29a845d0c1d0976009800102320ff412e8011058e142c4d08535000a13245df44eb8a9e0e1a264c97517650b1e08c85c5061e153c264838684bb004c08c8001001a268412e854f09d6253c163414381e6050c0f544eb991a151465743fd800226840098535000a0ff44ba84eb0232194a1fec3fd09d713ac08c8535000a195c4ba801309bd195e00089a119910a8611c82a089d717bc08c84eb0cae132432c465b850207b2275c1190ac2195c27586598112329a32bc119082f153c2eb40c387a606f423680c3082d194e00086528cab164c3ce4653949604aa08cc08d023118ce0088bde8233046431986518a9e1682327c08b1b85191e2a78d508c8b165417a84f908c518ce31981190c7300445f946338992004c08c800115360a12318c54f1c0518be2a78c768c5b153c6e6462785ba318a30dc54f1bed180600886008323153c66e41198022004c0c881190a8218065f0857b8a9e2f52273ccdd0a9e334a255c54f1a7d06460098119032200440a6854109cd064625584150c0200042bd8497020e064474b458f899e12ba2bdc011002604642a08bc08957046429e8541002600445f2434f895607b20c8c281069d046608c861b0022064405682dd1761064602481190c02189c2bd800d002200045e78497020e3a5c140818d0316289c59c81bb03a605040ce8191039d15ee193857b0b1d189e20a858f823200442c785451885163e08c80130b1e1886275854f1a35186e008861a8593125c3aa87410dc210cc164461f88b618761e8879c8c03046430085410c3a0044617461d8c3a15041fe461d8022150430dc11900a6308a300c6010b2200440098001141a04aa30cc4151d2d185e1158d8c8c13153c6fc460180a617fe00985f980222f6a2f9cd690a9e37222f0c54f1be917662f0864283870b1432141198386046404585450be615dc2ec85f90e32132417b45f98116070c2a28119002230221fec32707090cae1fe832a8be717642f7c3270ac20e122f4c39106991766045811900a6143e0088c0088e3152c6e341c38116004c0e181190a1e0f662a78d0e85ef153c6b441c38232022c1ec40c781163712014c46d07a6070c20d86b7005211c4063402988da0f4c0e1841b0d6e031c01483468233) (ReplayFast.packedGroup 6 0x1cba2f7cd9d0bd3153c70345db800614ea1eec39317dd06fe2a58d4281b306dc06c83dd037d17166c5854b1b2116962a78e188b43153c6fe456d807206f41e781890b3239641d8455f86463a12289c28d0ad5143e2a88d4c81cf0364073447581e61c32237ce690a42040a0dfc6b7036e06fc4d644178c961e22202c10704560d3a1d4c28d0932176a1cec1eb06570cbc31a42d786461eb2141c54d1a1108a62a8854d187d03ce1d4811905ae08a4009828301e60014000839d065606e4397818d0c7a14ea141c08905050cae0448ca485970224660422984521544195854d05963422114c32b05ae08a4165c2cb075315340088005023203cc7428551187d0b2e002811901e63a1416582d71cb6143a165c39d01e60b5c08c8005000200440098bef1d0a0ea416584151d963092165c22f08720b2c1ff82810e9a026c3cf80bb020e2eb21d4caf31a8639dc3a18a5105360e221cec01101e60b5c08c844d0697154c613432b88ea03ce16b80f300222f2404585550a262f0a156c55119610a0e6498a5709bd06fe12581bf02b108a667f82278a9633f2105c54d1b61042e2a78dfe81e7022c289810b01e600442aa8bfc821703cc16b8011185103ce08580f3073a022c008855517d5042e045851281e7022c289820b073a042c0798119000a15441eb832a841715541ce40f3851a126421b840300e61d3c3aa82270d9e1e84362801103d6004c2e084990c6a0ab41058711080a254c079410b851a0e7424c8013021608a420a8a7b0e9e1e840458119059a15541d48283077108a61ce810b0aaa105a085c499086e100c3a787a10d9e01cc114828d0ad60d2c31a801108de03cc08589531d6a19ea287cdc70a9637121cec08b05ae0e74289850f01120a3424c82d7023200142b6855f07ae0044613856b177115b6146849905ae105453d874f0eaa1e8436281ed059a185c661455f80223092289c0010abd0e7604582d7023200142b08283002634941468089192615b41ce8abd1a82105453d87550d8a07b4112822b080e144a2afc407051206e42af818c8adb1cc411780728ad708bc553455f85b20a7a141c00109be067c14145139b1a2ac426f8d1286b316dc1ac439d95e6380426f8d4285af0fe404580130022007416b8bd70232285426f42d78022007c60341ab8112294a080c54b1b4d03e63ec8d54803b004c00e8119003e03e408085530a25007600982d7015a040407c81e7003e04640028001073a06ac6d1801d1a2d144e6aa8b0b09be384a1c2c26f04a5040600981010aa6040407c838509d7153c6ae410182020e14258c013077b00445ea43ab8f72347a1c7ccdf0a9633721c2c38f03ce0464193838506b10e260bc8e7706390e16000812b07920e14182830d0712067c4cb863f053d007608c80050a760c9c00084df033e00721c7c3bd01f2079c08c8327000a00041d5854f0aa60e3a1dec10101f20ef4234cd9d08b7152c6cb43bd85ae040407c81e7003e0464193800500020ef422d83ab89be067c29d801d8a4e14c428f818b0756007431d858a88b736d421c86e10e9e1cec135841387262fda1dec11919de29b426f438f803e385a1c6c54f07190dd61ba8ced071b154c68443758a9e0dd216bc0f902020e341cc855305ad0e362a7854b06550a0e182830d0abd040607c8089082503e608080ad0232001400081ab01f1007626f801d0a4e12c207cc0f9023200440098283089a2f7c02081e700390dde3188d9486cb153c61b4341820e03d2141c00d002603e400f81190b4a2e6c0e38e0b0a9e368a12ec34503d9080e0cf814a8403125c3c8826a81f304040568119000a00040d5820106820464002853b0b6604040f380410406004c07c825d0b22007626f83050039097608c80050a7616cc2f884970b3e1d3c39d837b076a1e74303845b0c060464002853b015a079c06184070b3a047c0dd801d032a041c12e822b11b9007626f8179003903e60098119000a14ec2d583770026004400a8119092e001429d85ab015a17c4000861f0186047c1b2828304560e3408388dd0bf6181c486879d121211a41da80f906f6399c05b438d98ae291426f436594560a12141c2831582137a101c119000a14ec2d585b3067a0044009800d06ca2ccc101828d167d080e24b859f0e9e1cec1bd87550d8a1b3c2b2838d071e10540f58e9701e6080c083810b0e3a1b5c3a383bc86ef2bf426f8d4a86cb2dbc4fd84de869b153c616434180220464002853b0b5616cc080801f0186311c1468c43082a3a640838bb0859f07b4119c6c505910806006801300222c9c08c8bcd1782071c2a78bc2825f0e4c1a641018026003408085c5011204645a981c709d6332a080c0890022004c0068119000a14ec2d985ab020200442a78bbc820317c408c81010682105409780890a2504be1468499025e29ec74b82010e9e1d5436786c501e607b416782330e2610144a9876c8683105c1b281c706ed04062d08101038e0d02289c65f1966071c5ac44df8002067c4fc4165860a149c186829f02c912e624b8d9e875f022c1d7444187961e7220bc089195d0a1e14386588827079c1cec001050a0e74203401f8026007a1dcc08919190e660448cd086570224658425d8232001412e828309320a3430c401f8bde007a16bc089195505e60ce8756828702245aa41018112))) (q (q (ReplayFast.packedGroup 6 0x149c09b813513be0d5403480f6802f04c409a801b002e006441540f7860a0c4c18683171262091c028852d0a3e118450d84370cf500f60d5867f007a149c2a38139063e091c189830d062e0c142ac8355126210e4022c28f145d00f6293852d0a62002401e832d1182011407b836f06aa250c2938547063e2aac3d1828f15e503de46084330a4e091c2968313026e04cc09a806906aa02ac4f88221087205942f280f713fd01162938547063e0144189830504aa0d54147403d826e04c409980450fca00f442b4045826e04c4022803b0fe919fe0d5867f118219b4004852700a214b428f868706aa1182343c5270a8e0c7c09b813500d227d42a583550d030a3c4ff467f8a4e06ac2a38139063e288c33d854d0a96286c51784550ab20a3a33dc139048e0144189813702620c1409a87f9105e005c4ef8559128628541288a110456236a0d5c527026e04d433d800f0016288c0d589de8cf7149c1898137061a0c5c1828135141e2a7400489e7035701a42a681aa8cdb04dc09881330ff200ec42e45278cda149c006801113bd19b62938013002219b450645279432003c0048527152919b64a18a110a9e288a2acc8c11419149e4f489430d0d117e18f8e6c848f01445028051026e04d40088009001e091a1aac08d06a9091e1238a5488b3022c31342038a82080a191c03714d5091e4f1894f00d219fc52740f78b66183a00dc137026204d43f9801b0fbd035e0cf866c816716ec14e81fc80a3014404780d7048e1a0400480b301ee277c00789e68357286c0078a9681ef014406b867a81672304028c05100bf00e41918e3480a302cc05681ab00a2147c29384af026204d422c405181662b3409b8131026a29c422f8aad00be032c51e843301ee156456784970dc21d3c39d81b900a20ed40fb40f7826a04c4059845f155a032412780f688bf02cc0a6845e8d032a4c508445f934a22f21c0c381000d116606580b30ab2116407bc689159102ce22f80b30ab20244098813501ee0324127868081ef02cc04881e7062604c4182813501ee032a343caaf0a9e2b7a22fc0b3012204c409a80cb08b215342a88b1286ab04cc09a8427014903de064845904a502ce07b81e701660d54551845f02c903de1aa80b303ce03dc0028053051f3a140b240f7851e03da22fc131026a117c12780c900a63a121aac0b3067a0224296851f026204d449340b3816604cc09a8089014a0a3e147841103fe04c409a80c901960894219835481672ba4059868682cb147c0b24247826204d4123468b8b6625d2059c131026a022422e80ca815f04c409a80af106e20ac05a883e815f02bc4b280b111a902be05980af11f51a262a88ad88d0f2c2c2a58b028d032bcc2a58aec8cff155452b4247848e0322092c54f168d014609b813100a2049233dc313026e0c5c09a81750059117e296851f026204d41908005064a0324065824f08bd0a8e2d982a28cf338e439f869e8cef10ac21683da8ceb16dc0fc427d84fa19ce0ed817a84f301e403e82791d9919c62d888b289ab15fc2f384a109aa181a0a0c13f028217b2337c2e3019a047a149c293103919b62a081468cd70b6412c43f78a8e051a0f2c3f703c908560cc8171028d043e2d88215021d0e161718384837709c40dd42b784da0ada11bc237041a07e2331c1c114c9073e06d81ce8cc3028c05384d70205197e01a80c3000d19762d881fa837711f43be41b1837606c2329c653092e12646f046539bce126c6ee463f9392165a31ec63d19c2336c24a8cd88c7b353c24d84991a8d18ee01c82971d2918c629a81fa897312e46d48ceb0936365225cc4b90932125467444b9897233d2303c5bd01261032301c0390311180603a8ad700dd177e21c8e75017517760ce818a841316f410444dd89ba040a0f2c1e50105174e14b829d0b9d043e08781fa890b12142e944df87a219fa247c0bf102e03520afc15f1d7911de3708e5f04d5057e19d815f081911d675e833708ee27aa1d4c2211365044618881108637150426f4267864a0c6a07ec5b504cd03de09a8133014902de05b854d001a004407e80f701e60ea40038537038e2cda04dc035013503f605b854d002202dc2aa8bf481ef02dc2a6801100262f82078c03701f903662a58be6816f1774190800d002203cc0788007007200d406c80f716662c8c24b8107080e089405b834f082a0a3459d86f5167d03de4a180f687532cdc51180f792de06d40d78181091d03662ee832101e603c400380350072004c00880ad03ce2e9c2c88107092e101c11280b7069e10541468be517d2181c06c40f18c02177419080110c0603c42a780f717ee142c5fc854b148e2fea07bc0110c02177419080f31dd2180c2a78ba9033e25d44908bf9082a152c1d48bfb0b662ff2078c60308ea00442ef40b7820e10043a6874f0eaa1e7c36786c5016e03c40f480d301ee07fc05146038bba0c8430080f31dd211d40088bf5185a2ebc1158497020e0d3c140828d18821bd461e859f0a161d3461d869303520992300c0130c0117fe2a78b368bbb177400680110bfe13a459840d9897e180a04dc41b0d6e026c06c82d90eb5177600885dd1841189e191870c88eb0c8c23a46199492165a0d8c1b10639163e2c786428c2f078c48f46078b5a14f41bf46038372101c0aa86810e5d17ee0dc84070eb2) (ReplayFast.packedGroup 6 0x62a33ac49f01ed18fe22e869707b6036c27f84788a4b0ad40fe451f89ee2632280c1fb0b6219d2081c547020506360ce818c80cf019c74641d580060752120c42f048104de144813688ff09d47524425811614920e8c08d03a10fd60028424846f022c11b41af835e18fa1f6c08b0d41043e048810e866f11fc1f6430d81ce1402131c54504c50aa63a1830c822b0c1400340678a8e0aa408a858a8087147c29a804280c30004033806107ea0cdc4ab46c7845e360a361ccf7045633b21fac00107ea256a360c00105091ad60be80eb04de0562147c26f02e90206040802e81070fa42ce408181ee11f4041808103c20a3a21ec54f17f50fc66c8854d1b5d0cde1f88336886b10d421e8d91086e369a21ec439087a3622256c4ad1961188e2a58caa89eb13d431146b38a9e33ea347c4cd09e2355a277c4f109460efc07b448386d21b8c241802e81fb03f4122868e88cb13bc2328521096508ee125823b01611abe2a3831786c20c5a356c4bd194905c60b881448d5700445da429b853602c2353c22101510f3628d83cc8243036c017406380c2048403144c9864a13221aac0010a860d52130c2611d09033e09180ce8b2b05640ba43cd879a16520f1c1e302e91a9604885bd04861a3c0fc46a38a3614a4230439f873e03da347c2b500e917ae1df877284fb088449083a904fa17aa15ac2b51d3a009c34746a184220a4a206c40f081a1a7e227842101ed1a460458547042616c40fc468f951a02c21fac3e707ea0182298c0db0191147e73b80890486084c29844d787a2147a18bc25b062e0d1a218c4d7086114961098eb6856f1494350869102c200340088001166a1d0c3138b33164e142c59c81b9080e15040cf826502f20adc0a542dd8a6a055c0a4815505ba051a292c00d00221a4459b8001064e1a3c292869e8d1f0034008868e8d4300340088b3b0d2205841d4816712420004110854500060604715830d04ca070234fc54b1679147649c8213008607ec0fc8e710e8614720b0c01302c114962da84550692149452d42d1892e1cfc71c82d08087084c021469d8a9a2e2a0e0c1c10e5e0b940ac46938a9a2d1a347c68f16611a4600680110d222cc419080070116023400e8b2c8d230034008868f8a9a2cda346c5510a9a2e8a344c75d0e8602c2343c5291d4d1a0601d807a8bbf08bc2ef467f820a10cc068467b88aa17b620782e988161e7455f84f1099629cc07b418d833202c416f82e9031916c616c814b029209bc0d544dd8a8e071a20fc4370171105e5fa854b17f50f262a0814b0b1607fc20b402183f600840fe41d1883e0742120c5b10a8617b4045865d01520aec26e416587920592010c26d132a265c51f802083eb023c120829703e914ce0bc81490296076c05841d58a6e062c0c4814b13ee075429944d989b20a8a2d3c67d1caa16542d383ee8cef09ec0bd42bf93ee06c40c441038ad2136c0a582bf0205037e1a483db0196037c1b84671849e008c4ae80d085570aac05380a5151a19c20e2c0390389088e06d840d0816029c0528453057e13441118275051d0b5616a80a68ce30afc111466f88ba093c066807b0c1d17664b580a480a314d4028840e83df14d40f785d8810b075c0424329856a0b64194466d8cfa165a16dc29f05b60622162c57f058a28d22e4c421067614d43e844d385b202c200bc0170ce10fb626983ed01ed15662da8451081d14ce15a82db016114c60a5814903ea3a6c0d544018e0e1d441b681eb0802172431a41378372063420382d9026d14be0aa81571d9a0fdc16ec2e105b9058e20e80f682c300340088b2882bb05840ae81631ad914b627b84f90b3910d66528cb1086a32a2295c7951b05149e2a78dd48a4b11fc205451f878203da256c555198911e6337812288eb0234213815e88c7000406d80a305861982212c0530a750fce182862687b7022406d80ca876705b40b780b087132e845b6820517150dbe01a8b22862f13dc19b83e5062d0bbe20582ef081d0d562d7842502bd0cfe18482750cc10cb61d98d0082bf057c205431d87ce0fcc72a431b83fa07e474e82b50161043e29a80e908ae014200bc017021d057e00b815e85bb005c16e41b1802e06c218bc01708e90c4e00b8676856f005c15b430d802e0e22142c01705090c1600b831a838b005c0e2412b802e04aa032c01700c9069600b81a4851f005c23c409d802e0272123c017112d06b600b89ac821b005c08641ab802e26420d1c0171471066e00b8a208213005c0844165802e287a09bc0170335008600b8020826b005c2994133802e14ba098c0170a4903de00b83da8163005c18e40af882a398a028c0170f3a13c455f840b055e06b2022c49502a100f60d181e307ed00ee18f854307ad006e3c086f8803312541bc40178356005c00c8527048e0144296851f062604dc0988133060a04d41aa88c100760954231801a8077230429383550a8e0c7c147401b803600f405884ad00761f8201ec137026621fc01d88048037091c09b8131026604d405a852b00761f8a00cc1ab1446149c09c855906aa151c18f854b0089005e0d5803d002e149c2a3831f0032006c4fa83551182152c340401b8a4e0d5409a8527026e01a4028852d0a3e118433680510a3e04d4293813700d214b42308943048e0c4c18288c104a202bc19f8ab28033)) (q (ReplayFast.packedGroup 6 0x310c29f8c1680af00cc016805703ae045a149c09309aa0b041494241842e09021dcc75914661e721d1cbf50aa630fa0dec03f03790e761c38c3b0a7e004c609439780720a120dec45500a1062601a81bd031215cc2cc43878a6e14d461d897517c10c6e29281f885b70d1c351427584de09d410442c587660552139c03f0a6a09c413b81f884db27242d44237852e08dc05841d98a860bd4294848e832b09140aec027007e14d418d8a8d03f102d62a78c8c807f00fc05a83a30a8e10fc2a786c1077100fe1d18547007e02d432b808b0a9e1b04687412b86be110c1a440539a9207245b6403f816a0e8c2a38053007e04ac3608d12825702d4029803f0746151c255403f8186023401f4119851a193424d839c81d7357c2a58d62818f10cc12d8b62810b191c68b403f8d8200fc05a83a30a8e021405a83a30a8e139a042c107032900fe00083a3102614fc360803f03b213840c4403f82ba02b408f800102560e8c40980c7016a150c2a38119007e165c2cc84fd062609b433682c503ce02b412b80b50746151c4098313076a000409580c711b209cc04280eb06921e3c46a843308f623842ad85a31a921c8466e40eb816a0e8c2a1854706c212141a180eb11c2236c45b855d07f6168a139c68f095e133c46b856311c509b60f380ad008218f41c38085120e08ac34288dd04a209cc136826f121a234445c855d0b8e11aa01fc0ad03ce047c000812b0746031c05a85430a7e151c01f80410c7a0e1c11588dd05c20b6c12843878c7a347466984c51a4102160f380ad04ae0b1446e403f815a079c08f800102560e8c40980b50a8614fc2a381190a6a0e1c26f859306260e5c12b83d309161a3c25784cf09a20cd43218361010a0a041dd817f045e15ac42988bb0fde00fc2b843d383ce02b412b86410c920aec2fb8335090a0d0c1dd822f11b623942fa88e0877735742a78d1e872f0e8c409854306fa123c07b8343066a1a3c26c415d815a047c000812b0746204c05a85430a7e151c0ae838709be0c4c360839706fa123c2c78343052a0cd42fb868f05450e5e0f380ad04ae237c162c22b045e347a0aec0410c7a242a063c3a30a7e02d42a381190c420e5a05ac08b02ba014c05a80c70a9e1b046b3415d811a0e8c29f80010a860eec162808b02561b0405a85470be605742a78dcd19ee1c8c1b0800b171505760208d6b19c635d425c8d6f1ae21c8c326836101d62dcc0ae892e87770234044808b07460eec12d80b507a3002c0078b2c87770e8c409838707a20c4c000812b000a197c28f83350d1e0eec3c784d901ed0eee1d1838710260f4418980050cbe0004095851f0a42027a1c3c8130a7e1e741a3835f0c890df61af84488597153c6b5411f9106047c27f879c858f09ec52f40b58d8202d204bc15908e60e6c181825480d3025c034413b87a60bd2067c53508ba187c16383fd0c2601ec34280ce816b02d42a7813a83930d8439140b5816a014c0a7c00f17dd02d605a80d5801e2f0a05ac089074602d41c386a10cb21c8c0058361169d02d6000837d0256106405a87650e1204ec1d180d50392096c219854b029d035624b8678816b0e8c112822f06fa053c21980b504b61a840e484970592002c35f8b8301ea0354165437d811a0c3e0078bf2829f10641d1853f0d42003c0a781c90e420b24391800b076a1b141ae8b8305ea389c165c28d170907260058b78829f0e8c1b08347076a1c845f8413b827604f60078bf48277106409e81930e021b9c38186eb0f3e1b14115813b07460004165830f0016003c2c082c90b0e10cc05c80d3029e056c1be83ba829f053c0e483de8b0f0e8c164825b077702345cc430f8746014c0028df50cbe31d4083800b01762e5c219825a8597014c3508143801e308209ec13b07460c3c165813d0866002c0a18361068e0ed439085d70d420b2e02982ca827b0e8c12d800b028504ee1dd805319fa161c20c81930e061e7c11580ad0746150c29a813b01a601ec05c843308720d2412d8e6b04e2183c684413b8832064c38086e70e061bac11582050746002c09d813d02b60df45b0413b8002063c09d8a01029d10661d185430d9636b420c8d0687c7096c1be843307c5106602983a30a8637ec00084190256381220cc3a30a86106402983a30a8637ec2a386d3011a3832369c22b03ce0b2439186c506c207a400583888d970e8c2a180530a9e363c0468cf11b4a1b2c6cd872306c2002c5c046cb8746150c2a780530d42363a28ac5151a010256164828d01290e8e04683a30d96022c36946d5820e177a365c54f0d82046467281190d82014c6bb8001025635e436b86cb0daa125c164854b0d7e360c36e83410112328a36ec281051a163c6c246d78d82046436b46b98d721f7236dc54b19791b2e365811900a6030c0738d768db3002c5a846d78a9e35ea36ac3a302321b042a78c5c8da704641d186c10da3153c6b246cd853a163e29a858e8d97153c1d146c784561b1a306c60d0d93164c1a343a382320e8c0458dbe8747046467d8119011a378c00280531bb6197c63580010256377c1d182810a6a0a3424b8def134232ec08385df1bda163e30f867d0b1e046a1d1c1190746046467d811900a6376c000812b1bbe022465d849705921afc1a080c318d51a86000812a815715a405542db86220c240d3818b85b6) (ReplayFast.packedGroup 6 0x2ac37c412182421da40f0828e84a70d4c1ed82e304a60864231846680df084c03740558342061a016c3db01b638d41a982e3005a094c02a83110a05088e048842704450d2e19283551089082622a834a80df08242d8806e87cb16d433d405988ba1a5c31f805907b50f0610c89f283b314fc0ec407b80f615b21c0c54d19ad097e07b84d704bd021e18f84a909460e8419a808707010e861b483a0877f19f405f848106b90ad615a81f884a30b641378250819711e4065438389fa0f021afc0f3003e00746e74119840a0462033c19f00cd0d7630588170c2501c6458807081a311740684333851a07aa096c42706be0cd41b08333084e02342278457066a0cec1ae83430a6a103407b84d102590d7e213808d067614d420541ab866606aa1a5c5bd012617b2199c41d06be021c1578332835717ac0d5834b078e10f213ac275084e023426684f11d7d09d6213808d0811054e0dc8152821b04342278443073e0efc1a1869f066904363b9844f08860e7c08641ab8bd604361a58382804316f4010827505220a5c0d5810c813f109c1b083b10efe021c19a809f0a6a1a521d8c35d066a0f943b942d385a602a21d0c36701ed021e01f8ebc80c7018c0438957060624da1cfc3a1073d013e1d884ef009d10f62e480f6818b0e941b380c48863067c746440f8b7203dc0998453081d107e2da8474883302ac0a543ff8022003459243fd802600345a643eb8a9e34d21efcdf30aa636121e9cdf30a9637ba1e7cdef0a9e36121e0c60514590eee651854f19750e8e62e854f18d50e762a98c6e825b02a409680a4870f00440068b2283e7004c319410183e6153c08041f383e636821a5c4a50ce90cde2a58b7c8663152c6f143138626003c0048b6686272f640058b2e85b731bc2a98c5c85ab1b446df42c18a9e2e62155c54f1bd905a62a78de2825b09dc096416782ce05a40584217842e197214cc54b19f507be1908a4680eb16ec14c807500de0b940f7880084d3349c66c8d47016e32520fec6690cca15220e7c03f0a6a273a0b8c29102e1062601f8535145a174c0fe416382c60e8a0bfc5970b3205d627e85ce82e30af40c3416f82de15541a5416f97f615445f7415b833205c206cc54b1825034e01f853512de084c3b1817f03f500a606c838702b600a40698c0682b714dc29a897501b2056c5ea80d902de10c45f3416f81b200a40ca8bd682b705d406cc01301b214fc1ce815b005205bc0ca82c082df14fc0098bfe80af036c02b41638a9610f20adc39d01b2152c29f80131831048e2a58c32822f129424f816300ed03660148c07073a034e2a783bb17ed02e62a68c1280f70f3c0c44029824614fc1ce802900f6004c160407b8052048c1ce85370a6a25d42bd4057807e1062014c39d0a9a015c00985370a6a048c4ba839d17b6036402b80130a6e14d40918975007e001c5e080390b220e742038225005214f45f2800d029a167c05b8755039e1cd2014c5370a6a25d4009854d00522f6a02bc123073a15e408b80570e1201ea02bc0570d8a01ee1a2876480af1ac429b803f0a7e002c59782050a6a25d429e81e70f16015c03d80b9176e0aac208815b05b502e60eb843302de1ac401f81e70a6a056c16a80d3005602e4112815913b6164c2a683471819056e2198e3908220ffc608845504d101ee0b7815b0f161ac429b803f040a14d44ba853f0a7a079c1898bb70a96306403d84110b9a172c32586150c1e182c11287650e021b9c1ef818f04d21e741a484fd066e16342c4407b82de00fc29a840b05aa3044069807b0056183c1a48225083e3032189c0db06a60b54127841105b71d7c60c40578a6e00fc29f800b165e001c29a853d03ce05540ab8057044a0b8406982c700f6036c5db8255017210cc305865504d10b062a78bec84d3153460641d78a96306206ccbdf037a03620bac54f070d048e0918b3900161122091c123015a079c01f85371876153c5fb800702ea2f8c4b7816b087e055c16382e104aa11cc1e9857882eb00fc0918c3b0a9e2fdc29b80070582170429a8139040a15240ba8157044a07a4381879f07d610cc23d8c39084e102a0bac12318760b042e081390a92152c622854f17ee02b40f3853502de05d4384876503ae0b6c112860f04d2276a16dc03f0d02179421582d484d304e416085c109f209a4198842b062611841e082da84d317f40ac816f007e0b5401586c904d1075e0de81d682eb30ec0eb8e390d620b042e081390a92048c61d854f17ee06f412d8c39086611aa091c3fd058230ec5df85c1007e14d42a58c450cde075a019c0db024200cc0f0805502ea0c04091447b886610dc12d8c2288d705bc0b680ad007e17040f3853507fe104416a80d3005601ec05c82250b2a183413443eb82aa055c1f5805687fb0ff45fb42c1822e0b046214449870e15e42a78bf717c6079c01f8537056e11244b7816b000e055c02b82e1058e09542358473987206f4611854d070d11ae2bc8be3070e153c5fb844907a62efa0e6c03f0399112601f8537056e001c06d843f92de05ac02b44318a960e1a0e7c579064e138c01f85370a6a07fc0e7897517b62ca45d980db021e106605380a314e610c20e7c1ff17c62fdc5df8b3902d6073c3b143fd8a9e30ea1e9c0b7179d0eee0ca854b18890b0600984e283af153461141178a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x154c70b412d8aa613aa095c0b103660b12081c547013e04ac73b8427025a39a408180a485d7101c3a4822c82bf16d40af417789360d5c146873d0e0e0db40bb40cb88ae02441758a5b0a32121c065432d844e15040cf81b9065a101a19fc457012205d20c9c54704cd01460c98050864b0ed41ab40df957e037a070c51901c10c4e2d983be851f0c841474237852208da030c03f00c10b962db850085c3022c28e42af84f60cfa09ac08d026901660448058815702ac490427d81de09f213fc555070103be07783a88043024c010416182c20c4a123c0890a61085e1f3851e8413022c10b4033827200ca06fc08901bd025e13f809682eb18741a4822d02ea00ac06541d7880e0ee405041d1851a1bc41ab41c38642197a0c8c3c30ee501a601f80690efd030e2a58c26806715540c880330a9e154c061803f000a3a146fe41918066107401a8e648253075c1f141258a9e11aa02cc0591cf100ce1cf8033019d046e2d9867d0386046a019c033024a1554094800b002600cc01f854f18e6082463541298016004c1cf8033025200fc0c881d10a9e37dc6f18317173107462a784970016004c01f800503a2041c2ef8e85174637b418b8dfc83a300fc0028e8503a106460058013006600fc0c884b50c9e03fc18b8b888323153c0c84231807e11320c8c39f006604a41d78107032210e41188e3d0dc1082618b8b4683a3154c1cc4191806600fc0028e851bfa03fc6ea41298aaa004c005803f0bc2153c5cb83171bbd049601f826681d300fc20640b38aa62d22019c00b00660494019845103260144094403388aa155401940838cfa020c3364033873e11440598209001e004c0c985b9006603a4213836b0816122c25384330742027c19a838b1772041c11580bb122e1aea074c19300a20b8a019c1930b720c940a680e903a20644019836718190826228855503260e7c2f080519cf216e402840b38aaa02ca090c43307b502ce228839f0026003c09080b3013e2ffa059c5b9029a0a74059820908e6180417f830305c20b940c38643034e15f423a8553183104860a68c010b7230341a58427048e064c2ec812101b619f42044135884e04d2028c5db055e16e402885da88e7043c07f40e98b7203a2235c55319a103a6074845701b6119c253847888cf115c1ed405180a2113c12f41938b72064a228c45106cb003c1b2445d8aaa3762228c55508a1076618f8e850076123c34381d887d30fa41ea445188a20ec420e81c908ab002c00785fe888f06c422380b0823719f42d9811b0c86133c2f344538a9e154c6ea4451801e0e7c1a6444b8aae247a224c54f17450aae2a982aa887f154c2f44033806638d2210c5b308bd103e2a78dde87f7155430d42e79a6e00445f3404f85ce013a1fac00917cd0e7e2aa840f02ca12aa027c39f009d0b4e20883fb05a507162dc83f50389103e2aa840e883b153c1f140e188960384065440f82ca0ec21f1c013001e304a1d8c00f0a9e30821c0c5530b410b9e1e384a90acd0b8e2a78dda847b00d417341918122103a09ac3b10269033e067819107c615340078bc883230e04067c19105c608f40678195037208b4203824b04861ad420dc30b03b60a0e14f818684870c5c12d853f0bf506be36081b90b6a0c7c2fd872f000e1a0c4e541758372198c1cd89c9035e05d45544097812e089a0c8c2430506090c0c8438f939205fa121c0cf047a0b8c066c227019a101a11cc2c702f906de121840681371adc04d841b036e00d411c824903590b8e11e80cf05c60e3a04bc1b90a7e0c5c04b438f871e0f8c2a5800f17a10f8e0078bcc871f08f4067838f05c716cc22f84be811f023c1714261863e01b41304283850633fa174c5b905d108f61f1823d19a90f8e009801117810dd614a82c4856b0a74747881d037205540c38171076611fa02dc321049e016a13fc6c107c9094604785bb04860ad43874227845a101c0dc86170772165a0c9c4a10fa106462a8822681ab0ed455440cf819e0354669415f87ca00fc29d40cf86ea05640c8841d0a9e10fc66e80cf1a16064c0af8cdc8327096c1b08433068e0ed44e140cf87f20c7c0368e851a0e033c643842119ee1b0c0c9800b0e062d843cf82b107c6163c379825104fd108618f8e8507f21b3220ec19106ea153c21f8cdd1a0a115412d815f80162d82062c53f018a057c210841d01ee11442ac84f306b9007e00f83e4837b06f4264419183221aca11ec00f178d06460098190819f117402680cf017e08f4761443f8a9e155467e4293837a099a090c29315d500ce090803284eb04b418f845704ea3b72019c53106a613ec019443d812616f4096842706d61a5403b844f096510360028e5a8813099c14e80750c010e061c08cdc85d3115c074809105d10cb613283290295033629f80cc851f057472d40cd83720c5c1dc80a782aa06bc35a40a381b6118c05180a712ce061a064c0c9142603320acc32d0812103428a828f049605640b3843d033a3a3221ec4090a2a0cb4147824b02b208740b34159865a1024297840c80b70564044869708ba0344003805b09fe19c2206ccf9065a102400684e916bd102666c800f1795065618f81951c8d0b8e2db824506350a3e203832c81df088449080ef005602aa13ec5470b5610bc13e41f58b6e1a4421241e1842607d429940ab885e) (ReplayFast.packedGroup 6 0x14600f80470ca603ec04b8051001e2ffa028c05118e20306203828d044a0b3a028c05b05921b14060805104b9030635f8341001e0a3460d4097808e03ec1ed801f0ca604d4253809718de144c638402f818200ba09ac72301ff075c360821702e9025e08385df012e37ca07dc01f1bce31a46de80ff00b632e404bc3450701011e0238097026a03ec0af818907b234aa0c4c0b700b202d605a8c9882bf03ec09a83eb1a2104d600980fb0066025c0238d650066317424b82b1003e0c84742861f04be00fc2c781fd05020a8c26884f5026a328c34b80d1076a089437881f6826b0d043678ab481f7011c00f832101f5025e023801f0642025c6a8854f1a2e03ee74280d50b1d025e023801f06423a142c780d50026025a06ace9d03720dd204cc407045a2aa40608505042e00ba023c09901aa04d402380e1825a0eaa023c3af01e6038415085e3008e03ec2858d5b0a963582023c2a10cc604ac07980e1008d03ee02a801117c5011e18583210b5a011c333891f09be03ec12f413580260eba07dc1b9052a061c07d82bd0996072a086c2af0a0501560dc866300aa0b1206ac01f01f2004c07f4055852a015204cc09901aa04341e14117802600445eb410d816e004c084c01117650356084809981aa007c04c849705921b1409a84a707b6045c0864135877234da08bc0330f061d941a28d82821b31b436a8df081ab16b406a83c3021202dc086854b00263272086c0131931042600f81090a96004c6aa4109803e004c6a840d58642011c07f872306c6129c1df8797087209b406a872081ff007c04cc3311bc9025e6bd80331a6501d6006847880df1cac209401f8386007a028ccbf051a3202016c02d0a4e35ca016c553090d007e0b2806f005a007c0de8051065a17ba028c01f037a01bc016832d0131007e0378193005a007c190815f087d007e037802d0642014403a8d791b3a16d44ba801e80eb01d403781bd065901d6028806f005a0c842dc829304ce25d41748d9d007e070404b82ea803f007c6cc4051805a014403a845b064201bc2de89750be2089a03ac02d064201bc02885bd12ea024c07f807508b6025e49c868880a300b4028845b0be20cb40374051826a00b403782e90be2114415b805080df059403781bd005a10fa037c06f012e04242f5810d022e03b209ac02d08b5042604b806f026a10f4037409780de04240d5802d031206f46ce806f04ea025a0d5c06f03c6042608681ab06921e741e3810883c701bc016818904ea025c22d4189826a01ba054c0391cf1029669c801117d102662a585531b2d01be0b2802d006101462a58dde80631644607800f1a6100b6028802d00620dcc21e4051826a00c6016803101260f942de806f0132034c1704031805a024c2de816107ca01442f68443089e097c3e8842309a2029405480e304220dfc0d881890b2e16740f283430062155c0588595047e078a06cc49f071900b60168293005a04d406c80510059036612980d90839094e129800d0533154c2244253856e00340eec3371705036606c80090819043e36c8732805b06f401640cb8a9e027e6098009171d00b604f802d06e609d4065810f038e0c84048800708ae094a065c0cb013d049623c8009178d040e2058b7500122fb2016c09f0206049422b83210059049619f809e805b119c1a983850059040e04f837304ea0582059c7670811027e04f80b30a8e0c5c09281dd0166027c092837302060a2e5a18009175102ce04f8125016611440f840b3824a0a64145839d001a02ca1b3c387175600245a24299856e0d9a145cb43001a317204fc29905160dcc04f44a98e7e14e2145c12509520a2a255c54b18a912a6092801306cf31bc2a58c6a8533049414c800b001e2c8a14ccb4100122e9a092c36709520a641b98451024a027c25244a98532049414c836706e612a42558103196112ae1b981030c4512a625282b7094f1b6c65d44a58d56328a251c3ff176e00245a844a1969e00245da44878a9635b214cc48705320d9c1b984510942027c2a98dc10022302a250cbeb0022027c6b244878532114c243449f801a0044596448785320d9c1b9840b071a040c240448597160024602448196e600245f5438d970e00245ff4299853212041158381071912062a985a488ff11fc5c98011167d11fe004800d183511e65ae8011164d107620e8b9100222cf214cc3670532151c18b847888f72e140048bfc88f30d9c14c837307a6040e046810287a70f4c235cb8300122fea20bcb5b00122f0a1e9c41700120cda14cc367053211ac1e9801108a22ff2235c3d3001a0adc5c2440b801a102a14cc367053211ac22884739b0600445fd446b88a211343cb445182d604444b7895502ad1136008816285330a6420e8b91056e2e0a20ec009001a306214cc22f07020a645ae82b716b510362a58b8e8817004415b8b2a8533003414c440990ce34421b3c367081204b41b9809f08a910261b380970756003c20b4381820e0a341c043db9b82152c6df43c3802634b42a58d2a86cf0d9c1d7c3af077f0b9c0078c18875f0ebc1dcc54b1a690ebe2a583e2874334440078bec8733152c5f0438189360d3a1b3c01100262f842a582e686970524339814a80a3099c01f80508133024c2de806f0426026408781f905b20964184827384e6084c33041b38a9e)) (q (ReplayFast.packedGroup 6 0x34940138d4519ae0a3420380fb044a34ec0f681d109361c141da87a106b618da051c0f50146003c60040a381ea028c0078bac81b71a6c38380da8147048408b802701ea03ec0678189023e003c0518091080e2ee41128380826f033c146825c824303d4090800f183d048609b80f501f6045c0c4800f019e0c342038225070201cc0908bb8826f009c07a811f801e30a208bc0f5027d04061958e2681f700e44e28289026e069c0ed822c81b71d4414684991512036c0f640f582ca009c00381b9045a0e6c181841a81b703ec07a40c380da19f418f826103b23a1417884c30629028e009800f1819027669a801117c1009e013809d1a4a028c0098db8814f068411d40a3804e02746e281b9026a11c204ec027013a2f5c0b2800700122d9204ec165000e0f42013c6c1013a009c05185f91a5d028e01380a31a7a16e469f845f097e06fa051c027022e34ec62880a719ae06e40518497026a324c36a8d42814f2da40048bda804f009c0b2800702c1009e0b28007014e007c0b2811f000e036c0678027044a030c11981e9020200241cc410180da152c1c440c382022daa04ec0c30152189c04e81588187003c0ba8c21037204d4061402782ae009c157817c82eb003c0ba80a902c105560b28006815302a400340238046093c17640a78cfa06e405340a38372055418682a70cc606b406a82c50146061c10f8e808313003c60e4185803e0acc49482a5039e0fa20bac013181905a62a68c4082bf15442a68d5c82b3003c0058b32827f003c0058b30826b16cc22f84e4823f047c6944123908e350a031c3cb006e018c03dc07b062d047e0408d46822f00e47324105845e1242080c00917b9032612780230672009c11c80c881ff181c4f680ec81b70fd45b84091812239941aa842701b6088c37e85d90a6a136c19d40fb844a19fa068c5430b5e11d205ac5511ac5014606880b500160dcc0f38051089103462a980b580160dcc0f3805103ba0276040837303ce01440dc822d080e033c35a82250592076c362865b030d020600f80590c8e01641b981e700a2027400f80811a2d027600f80f900b30164005801f06e6079c02882c080b30dcc0f38051003e01640058b7a80b301641b981e700a202060dc822d080e0e6c125830b1392076c336828280b3002c1b981e700a2007c5cc854b1739001e003815900a301443578007019d014602c800700a200445e640518a9e014202cc051000e1aca028c05900a2001c02ec01117850166028800719c901460288007038e033a028c051000e01640678ce50a8a1504678871919dd016600384e9019d014600380cf003e13a4675402d88fa14840404007805a001c6e482f700b200b400384dd1a4e003c601400780b20c5c2a38007005a1744007834c800f016419080071dd200fc18b400780b20d840168051013a0c5c026825b0a8614fc219800700ba367c63084ed194d027602c802d00ba11a202cc02d00b236ec0088c0280b704fc0c34007864200fc0038535003e0ac42c7867d030a16741ae85970686112a02cc05b00a200b420780b700222eec02c81231859016e028802d013a02d4016801f045a05ac6988d4904d2016c73940b59af202dc6538d970a9601646ce409d805a04e4018405180a20c5c016801f00a2151c6a3800f1855014600f802d06ee00b400f8ddd002613a46a340478cc602c2016c047039200b2023c02d003e011c6e6805d0595011e016831706c20d1c4098349013a1c6c193801f00ba026402881010a9e31dc02380b481330c3c68b405d862e14fc1b0881306921c6c1218407045a070413684bf04de026412a40518a9e00cc6a840479aa20814288402f85963732016c1c3005e01740168541038e011c02880c18a9e0044602405180222faa016c05100ba00bc023802d09d207bc060854f1ba2142c6e940c19ade142c6b8402d89d200b2023c05d1b7e011c368405d805e014402e820303fe150416486c503d60a0406b826502e605e40d8405d80a2011c017805d01fe030405b854f0e4603442858391093a080439b84110eea098c02c8cce81a3016466640c180a200bc023805d01fe02dc00f801d0562125c39182c906c61afc36280c101f60a3407a81ed020a089406886aa81ff0e8c15880ff0c3e097c29187230182153c6f7809700b232ea07fc2b1092e1c8c16483630d7e03046c2828d0682016465140c18b661c2c33e82f5042e0d7202ec047089a0aac295405180a2011c02e40b5803e384404b833319961c2434b873f0649017602e801f0ca1017600f863880a3011c00f8d7b003e05a2023c4e9005f00bc08b8050805f0144023801f003a00bc02e8497016e030407f828d05921afc36280f503da041411280d1002602d207fc0b70026016464f40fb80b232ca060c051005e004c070402f80a2017405b8013005e016c084402f808e014402e8013016e007c00e80c1005e327a02ec01f03e500be150866302560c2c0eb840701fe05d402e802e80a3007c02380410ca6014416a80fb023e0e8c16486bf079e0a341a080590775047e16d80fb05921afc362811f07be0a3407a81ed020a0894123411f823e095c25386c7020e237207dc01f1bce31a46de8d7b0aa6379404b80591971025e115838080a3007c023865300a234e46998d23189e0a3439182c90d7e0d04648805b01fd) (ReplayFast.packedGroup 6 0x153c053850d00f5029e2aa80a706ca01ea053c0a700f6033c0e483b081670df430f881301ed029e22a807a80ff07e433581fa8093155430440378426022c053402d829a012403d808f00fe02cc01b856104fe03c4191802d07c102ce0a6808f00fe02ae0b28126814f1a440fd408f81de023a03fc07f014e153c2aa81c31bed029e317807f8a8e05e405380b3006a02ac2a78555038637146fd8df500fe0afc326849518420a040c78395016b10043bb856e8157070c05540b38a8e05342a78127062e2d1c0048bae814f05340fa80b304fd01ee03080638a9e155469f40618386008a01bc3cb05ae01ec01b806109f6110201bc31f006e38d40314049814e09fc05380490046151c0a6831706fe023c2df80b38a8e022c1098ecd055e0c5c1a5408f92420ea404781db0ced029e0248023014e02ca03cc0790bc902ce2a3856102f2153c2aa8c2100122e541e080718a8e085405881b10d0a165c1f780708157155408540a78092008c2a38317014e153c0b28b97001230b2053c0490046053413e85470ac205e42bf80a70156151c18b854f186e00245cc40ab829a151c18b827d0156153c5d08009187902ae055854f0c9a12542a3831701660e5400483790e7a10041468b608167053413e804901662ef404b8bcc816712542a38697009a0ed40988279179a1e4c4e385c7012902ae2a3831703ea153c24240a78a8e0c5c2a78ba500123102031c5eb00c501be193806e814b007c3c740a380ea049204ec3fd021d01d61938074812712c41d040918b6e08da028c13900a1016609c8058811f08840554085803e0d7a010c111004101de0298d1680af0dcc003401d803e0072029c0e70041009e00f80568047009c01180210109008e011802100a6344c04780530042024404980770046344c1b98007016602440368093804600840298d13011e014c010809d06e6014c01080910046344c04985bb01160fb414e881d041a06c40c3845f02360382048c02100a6008c689808f00a60084048809d877a3442048c02100a6008c6898d2106e60244049c00716c600245ea40919a260c840708e470a7e2f5468d83950012031c022408f82ca3452043c53f010d01de14e820880a7008c2a78d3f00a6153c04e405380ee153c5f08373019e00240294087874e10b419d40778a9e35240b2854f004634fa025c28d080100b634183cc804f007c01085d500470bec010c02300420bcc016402180ee0084025802701f101de03b804b0042007c09140778042012c0af4031992e007c649402780460bcc010802718b20084255402780420b9c2a883f90042008c01381b702123242013c0210062033c013863d0872041c201874d0f3e12da013c02301d200c401680210122094439980cf0872041c03b828f044a0adc05d80271a6101de15b8d2e806300840b28848805b00b4010803102be350a016c03100422122013c6bd05910086011802701fa008c013802d00421a942de8093003e06e40478465010e01da047c01f01da14b407f408785de021a010c02d004600840134087899612cc27980a0804300840438152804f004c0134087837200e4144863b046a0e3c058404b85e6008a013c087004e002c18c800b0d26002c01180a3011e276402582fd076e0c1c21b89c30a9a2e92051c00b0d19009e0118407045a0bcc36081b9004e08fc1d9829102e2061c0fd81a10e5e28b41c1851b04da2aa2043c08700460bcc0078c270a96050a048c5bb1d1e0fb418d82350255021e0188023001e0bcc094404b848a05741ac403180460654066802d8046009e07482b48047009c05385750046029c02580268047008c0168027014e0e5c2038225019e00c405283b703a101560dc8186804700b40118027014e099c0438091056e004402a85490a9a131a048c027014e1232043c027038a008e0438397005a009c05380cf091a02446a880f3016e154464c80231ab902462a68026810f00b401380a70a9a057c69a8d5119ba03cc05b80c9193100b601380a7016a0e5c01680c5019e021c29f84c901d604dc14687090e7e028c04880f4816b029c01680c5072e009c203822d019e08940b680b90976143c1db81d1016902e631e80b90a7e101c11281b902be08ec0d0818705020aec1a781ed0b16041c384838b192a12a464f40b9880e06e42fd81c10e5e02e42e7851b09fa29da05cc6050a9a35246af83b702ed00b60168027014e02e2016c027014e00b4043c08702bd00b60538027067a030c0628027014e0cf40af806d005a157a07acd4d192a1ae408240c38186057a062c027014e03140048506818b009c05382f881730c7c29f8e8502bd029e053800f004e15345d740a7804e130401380b901ea029c0078027011a034411485b5018a021a053c0a7072e009c07d83b7001e101c067822503a205a207dc397001e160c01340d5886e2a22053c0270172009c00780a70a7e0c7c7428228814f0e5c013833d0186029a05cc00f002602e2053c00f04510156133822d0372101c02a80d502da06140538186810f12fc0d7402d8cfa03ec1e685210a520da401683150626021a07dc261091e1a8c23084f70c8903d607a800b0d3a009a07ac00f001603ec07a816081f70dbc14240f5804e0e5c067800b001e2ccc1db8407037215441128b3d03a204d459f40a3876e0d5a013c0a301ea))) (q (q (ReplayFast.packedGroup 6 0xab2051c0a3014f009c36080a681df00fc20c833a8177000407380a10147014c01680a68143014c2aa84bc810f1b0404380a10aa6029a050c6c10aa2021e0b284ad010e00fc0028e850142028a043c165010d02ae05580b582ca036a055c0570205005e0558017012502ae0558d7b008a024c10980e919ca361424c864d016a0a443188178816b03a42b0857f08b2036c02083ad0e5626a2055c01f018900e66738d930072063c22c8d670c4e0a341f98d8d011a02246c48ca5093203cc2b58d771b22066c13e838b008a193405a40398c56339c05d8d8d0156361c01c860301de0afc0c581b1007e09ca077c179007e189a05dcce707e603bc05d80da81df15040cf83f30296036c0ff821300f502ee0558d8d0c560e2c03383dd1aed02ae0778d8f004a0a0414680aa804b03bc6c780251b1202ec3d2892104420ea424d86350c962fbc1ca85390402054439e84110d36050416985ab011210d205dc73f1c72127405d8d7681df126c07782cd0f4a1cfc71c837907160e446bb8ab901763622077c0ef051a359c07085c481df126c2a385451aee01141c8864d0a721e8c39e8d9106da18d4140828d084a359a072c921029601140ff82cd065e0cca055c2091acd02962a580a480c7034405583b706e616e400f842706d6064c24580cf0aa20dec39c854d0d5236bc03187ab035225fc655407b9ace01ec67340e3803e082c6c940df8a9a15446d74081827235ac0b28080818b12246bb40a59d0a3642024c0c51cd1011602280e301b601245c0805701bd01260048bf8808b2fe4022800f1a39011607180db042603a40458db717f203940528547009207d46d980f501e200ac0f08da5072a10d402240e597f200446c040e382ca037e2498d8e81b7365c06d854d01c9036e06d81d31af1034e07180d31b0e037c00340d381a6166c072cd87000e038e5bc800917e1037e2db846881b711a40fa8d15001e2fc2069c5b70aa23672063c0d3018d01d603a8abc8153150473b81a50152051a064cba90156004462e40ab824e02ac06d80c918c6318406f8361032d036e62d80ab01b6318206fcb4303e2002c0fa802281b7079c02b828a81b307340e340cb82f20aa412480648193007c08e40c782d60522054c5410151031613b827b0291028602980390372271414480a1132a290c0c68939053d028602981b90c320282061c2950535030618880e3021902de2a68d668153059c0d28756814f32945da84a5014e003c2a38c8c814f029c0088ca2814f0c5c25040a5842610c2051c1650d59027e6c480978a9a368204acb79012a2e12040c01f01023652048c28d09320402043c54f0aaa3302042c30100e101d600180e680bf05cc10d404f882a04ba026c20f033a2b5201ec541033e00d621883f70b0a00f445a4027818a009a012c921004a030c1618624804f00b40a680350426022c00b8083017a00ac0ad80ef004e14d40fd809103f100d601a803f010602a42a7802d0192027a01ac04d0386021c026803501ce0294063404d8a9e00b40268de300be013c05483050109017e026854f005a378c02680ca809f0fec026c04d02aa013404380f30152031a026c54f005a013402f8dbf005a021c0b280db0946013c01680a306ce025c23f405f8182013403a80b707fd01362a9804f005a0224026808700be036423f80a3083a029c34b873d076a07dc06dcb8d0012303a026c08902f2154c027802d018e03c4076804d0839024614b809104b1029e06d8124810b021405440a5810a029a015c21301de0b940bc814903c21984072802b014902f610980f50a6a07ec0fc82910cc209c40dd80eb017a037a07ac21302f203c40f080ea809b1a5c026824d07ce1a641b840eb81d61982078c219055e0522063c555018d03be18480e30cc103b60d8829f016206640c3407183621a1403881df0b2d03ae2378e70809f013c062c555005a007c2a780c51bb5030e04684290d4d013e074804f018618b2027c04f01d30a744af404f8186153c2aa804f02ca3712027c54f018600b402785410a8a36fc2bb8dd0809f15542a780c3009e3712073c19f01ae075408a404f8642013a070c08b04260b92066c1651bb9032e008800d1669030e04180c30196079c02b80c98a9e0322014c391072600a2065c02d03ce015c06540c980221422061c083019205942a780c2819300b420781650107155404180c78a9e03160088c208187004461640b982f208541e080b0810f1554041c02d05c5018e33e85b30106167434383d509ee0d7201bc44502660f1418e85a7066900b60168033006e008c031812d0322108409d404f9d0a114a01bc14d005a00dc2a380870172030c0278007053200240b140c3885621ba05dc26b12e2268a05cc27f010f0c7c01685471d0900de2dd803680e306c42ce40499572151c0a585691c4900b601680490a8e107c038407b8a721b941994071803e09fa024c02d011a0c7c774802d004615542a7801f028500b60a6807b011e01ec09c802d063e01c401a811503860122038c07b029a01c42a38179063e035c0438431060a067c03383a5055e084c2c2803d03ca06c4058817b04ca120c19482df0bca03dc05c85bf12e902e6296861080e301ec0388139005a153c61d8009173d01c603d854702f204e401683c100e206ca03dc39f00f5029e01a8e7880f7) (ReplayFast.packedGroup 6 0x14d4004807702f2071c03f4003800200143a18219043a02c40da8a65000e000c4ba800a8007000c142400d800a00043a1802102d625bc0da8181016208740a2400b83820002004c005000214d40654007800a000429a82dd00ee05e415481c700ca01fc0da82d900b500160298001800a002c2a28001004a01b437a81030006085402f80c30bba111a000c009000a002c2a2801f004e18ac02080db000e1254000855108e601d42d5853b075a01a43ea400b800a000419e80390125002600080050a860c7c19e803a800f000400f8096800b007c002809700010016002800705f60002003c005008a001c004805d19c9002601380db092e005c20a856500220e2c03183c900dd001e0228007002a003400480150a8e000401380db17862fdc005807317d50036000819f0062008a005c497063e0cf40b782d11d0a1e941038024800f001c000831f0a8e0cf401380db033e10c406b823d03fe03241db854d19da1c840fb84330e7a1c1c3a889a308221b8c03e8033017e391c01283331ad9001e18f804f0a8e0c7c0228001067a009c06d80070a9a00cc6d58ced01c23a1405c8179092e35b4012808500b1001e000802701b615441db8547063e007c20b8b8316fe00bc0fb80731d0a1cf45b9802506da081a002c00f000215345fa4001804e00d4000800500260032000c035001a009c00080cf000e036c39183610016003c595400d8002018401a40078002007c04c4001806a006400f8027000a04e400e8001001a2dea000c1c3000e00ac10980010a6a29bc0ad8049009a134a00cc035004e151c00c802b000d006600f80290a8e00640128035134e0f4a00cc0190c56023c01e8b7f00122fda00cc02701b6125401b873f1c7200641c5801a806f151c039802701b61e940478045092a0b34240828d082d00d601f801f1b1200d41208d6706a20e2c01380db19ce01b4100847704d6009439e807b051a1a6c0ff8070806b009c06d8bef002200d401b83951b1a14fc1c58009001e2ddc68983c10172019c0cf81790362281a01bc02701b6007c6c4804517de004401a831f0012003c5bb8d130a8e0f0403c853b19ce125c23b826b08661cf401980bf0b6e00940258d66803f007c01b8bef00d600dc00f800f1a26151c20f8032809f013c064406b803e00dc01fc03f1aed018e01380db17aa067c0374037806e1534244801117e900de2a680370b7a01ac2a3813d05f500de00f803301a201142a6802701b616d422f8d6d00d636ac1b584270c5200dc2a3802501020bea01bc03700c5020608c8cec80030004060407f800203aa03bc00101e100ae000802a80e7000407a407180020b4a02bc0010cc101460008e70809f00047744049800207ea00bc017018900fe0088bee80770f5c0194039807600ca01ac0171aed00ce3d183f080630c7c2a8868b08d500be20b849700532dec0048bf2804b038c01780251a42151c014847a805f36146d480251a42082c6c9832702720072014c20b062e364a012c00f17f9008e2a38034803b005c0e180010046007401280bd042639e401580c108c6060c29a842500fd009e0008626804b0594003840a803b008c00680b5003a00041b9801f017a03a4490802b0972011401480ae803b0dcc0038b2b009e2484022401782ca00160028001002e024c6bf82130405001600381028003022c01380050d8202ac002802f016600c4056837d007e0c5c00e80490002039c118808b02f210b40c580ef043201c4076401d800a00bc118803f062e1b040138033008a015c00e80250386008c102800b012a2d6a017c02f0d82009c002808b02aa11aa019c6c1011e00bc3608005004e015c04380331a3d00be2a586c1004e00fc002801d01e635f418b802e8067014405a402f96fa00245fa402582ca001603b8005004e1b046c540058d8200bc039802700ee00fc0028025014a364a012c03f000a14ec019862b004e01dc02b8ce70072034c1468024805f00cc01380770272014c0408d93011a01143d1802e811b007409c8053004e01dc02b864d0122339a040c13900a6009c03b803f000a0292019c02700ee00cc09c8053029d01ce013807700a6344a019c02700ee00041428d1301ce3632013c02d00ae00c41158077003a03cc01380330a9e37bc6ed8cfb09320a340398405086611b46354027804e007407983ea80ef1b042aa801d01e6122400e80310b86015c01f80050a9a037c7428db101aa0a3424c874f0eaa1e84362863503d6192c0ff8077008a19347138dab060a0bea03bc42f0225015e3608057003a03cc0458d6d005a36fa02bc001050a015c2a7808b016d015e2a786c102ca036c2a7808b00ae120200ec08d003901a6037872b1afd00be01f800507ae364200ec02f005a007422e8013005e009c3234059851a0392017c01d0d82027a00ec02f0d82022c01f801d00b2020403b8d7b03862fcc0048b7b0876001c03488a303450206013802d1a650166017801d0d82022c0408059005a0332017c08b0d8200ba044c02700c1021e01f800507ad00c604480870062009c36084bc810f029c018c0a10146021c0458031196e001c04e4031814203cc00980308147021c01682870d8203dc045802d18fe125c65080bb195a028c01f80050aa20b4465887a51d0a00ec6598207008903de051803f000200b41428ca90992)) (q (ReplayFast.packedGroup 2 0x31c03f800705220122004c001000a000c004800b001a0bfc0ce80a909760004002874303721cbc0c380c3145205fc28d85a8801b00140018009001600043a1804680170c2406e805680130004001800906120b1c02b4009800a0004004800d01b1002600080050006014403f82b9033a0152003c0050002) (ReplayFast.packedGroup 1 0xa0004003854f00060f8a003c089000100160418000800700b4000c0010006001404d8008800b001400089390086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28081 : (runProg 6 (evenMask 217) (s28081,get4 s28081 0) p28081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h50 h51 h57 h67 h70 h74 h77 h85 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s28081 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1311,Z6024,Z1311,Z1311⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6983 u70 70),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7789,Z3035,Z3035⟩⟩,⟨⟨(R Z401 u70 70),Z5133,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1466,(R (R Z6328 u77 77) u116 116),Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z7297 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z697 u10 10),Z5287,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1644 96),Z6626,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R (R Z7462 u77 77) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3553⟩,⟨⟨(R u85 Z1071 85),Z5727,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1906,Z6815,Z1906,Z1906⟩,⟨Z2780,Z7594,Z2780,Z2780⟩,Z3829⟩⟩,⟨⟨⟨Z160,Z4912,Z160,Z160⟩,⟨(R u74 Z1353 74),(R Z6076 u70 70),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2167,(R (R Z7003 u70 70) u116 116),Z2167,Z2167⟩,Z3082⟩,⟨⟨(R u74 Z504 74),Z5163,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z6384,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,Z7321,Z2327,Z2327⟩,Z3335⟩,⟨⟨(R Z773 u77 77),Z5362,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6688,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2477 112),Z7500,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩,⟨⟨(R u85 Z1130 85),Z5788,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1955,(R Z6871 u116 116),Z1955,Z1955⟩,⟨(R Z2864 u55 55),(R Z7612 u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3869⟩⟩,⟨⟨⟨Z262,Z5024,Z262,Z262⟩,⟨Z1398,Z6144,Z1398,Z1398⟩,⟨Z2214,(R (R Z7026 u70 70) u116 116),Z2214,Z2214⟩,(R Z3152 u117 117)⟩,⟨⟨Z548,Z5217,Z548,Z548⟩,⟨(R u96 Z1558 96),Z6438,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z7364 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3432⟩,⟨⟨Z922,Z5479,Z922,Z922⟩,⟨(R u51 Z1782 51),Z6734,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2555 113),Z7536,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3670⟩,⟨⟨(R u119 Z1192 119),Z5862,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2009 119),(R (R Z6932 u70 70) u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2946,Z7695,Z2946,Z2946⟩,Z3886⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5069,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),Z6282,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,Z7099,Z2237,Z2237⟩,Z3184⟩,⟨⟨Z600,Z5255,Z600,Z600⟩,⟨(R u96 Z1603 96),(R Z6548 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R Z7410 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3460⟩,⟨⟨Z999,Z5658,Z999,Z999⟩,⟨Z1848,(R (R Z6787 u77 77) u116 116),Z1848,Z1848⟩,⟨Z2734,Z7564,Z2734,Z2734⟩,Z3724⟩,⟨⟨(R u96 Z1244 96),(R Z5956 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R (R Z6953 u70 70) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2990,Z7747,Z2990,Z2990⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4850,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1330 u10 10),(R (R Z6042 u70 70) u77 77),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2131,(R Z6989 u70 70),Z2131,Z2131⟩,⟨Z3044,Z7817,Z3044,Z3044⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5140,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1479,(R Z6340 u77 77),Z1479,Z1479⟩,⟨(R u112 Z2287 112),(R Z7302 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3264⟩,⟨⟨Z736,Z5298,Z736,Z736⟩,⟨(R u96 Z1648 96),Z6644,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R (R Z7477 u77 77) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3560⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5744,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R Z1923 u117 117),Z6832,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2784 u117 117),Z7598,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3848⟩⟩,⟨⟨⟨Z186,Z4926,Z186,Z186⟩,⟨Z1372,(R Z6084 u70 70),Z1372,Z1372⟩,⟨(R u74 Z2172 74),(R Z7008 u70 70),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3104 u116 116)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5178,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1530 32),Z6398,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,Z7325,Z2335,Z2335⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5381,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,(R Z6717 u70 70),Z1723,Z1723⟩,⟨(R u112 Z2481 112),Z7515,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩,⟨⟨Z1148,Z5809,Z1148,Z1148⟩,⟨Z1971,(R Z6888 u70 70),Z1971,Z1971⟩,⟨(R Z2892 u116 116),Z7617,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3873⟩⟩,⟨⟨⟨Z300,Z5056,Z300,Z300⟩,⟨Z1403,Z6164,Z1403,Z1403⟩,⟨Z2223,(R Z7062 u116 116),Z2223,Z2223⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z559 u67 67),Z5231,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1574 32),Z6498,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z7372,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5531,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6746,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2574 u116 116),(R Z7540 u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3684⟩,⟨⟨(R u32 Z1215 32),Z5867,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2015 119),(R (R Z6937 u70 70) u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2965,(R Z7706 u116 116),Z2965,Z2965⟩,Z4172⟩⟩,⟨⟨⟨Z353,Z5077,Z353,Z353⟩,⟨(R u32 Z1431 32),(R Z6294 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z7130,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3192⟩,⟨⟨Z621,Z5259,Z621,Z621⟩,⟨(R u96 Z1607 96),Z6574,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R Z7415 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3495⟩,⟨⟨Z1017,Z5675,Z1017,Z1017⟩,⟨Z1859,Z6797,Z1859,Z1859⟩,⟨Z2754,Z7580,Z2754,Z2754⟩,Z3759⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5990,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R Z6958 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2995,(R Z7754 u116 116),Z2995,Z2995⟩,Z4759⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4874,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u74 Z1339 74),(R Z6050 u70 70),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2136,(R Z6994 u70 70),Z2136,Z2136⟩,⟨(R Z3050 u115 115),(R Z7822 u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u65 Z447 65),Z5144,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1497 85),(R Z6348 u77 77),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2310,Z7310,Z2310,Z2310⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z740,Z5306,Z740,Z740⟩,⟨(R u96 Z1652 96),(R Z6664 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2468 48),Z7491,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3569⟩,⟨⟨Z1114,Z5749,Z1114,Z1114⟩,⟨Z1930,Z6846,Z1930,Z1930⟩,⟨(R u119 Z2823 119),Z7603,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4932,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1380,(R Z6098 u70 70),Z1380,Z1380⟩,⟨Z2183,(R Z7013 u70 70),Z2183,Z2183⟩,Z3115⟩,⟨⟨Z519,Z5186,Z519,Z519⟩,⟨(R u32 Z1534 32),Z6414,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),Z7330,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5411,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1752,(R Z6722 u70 70),Z1752,Z1752⟩,⟨(R u112 Z2485 112),Z7523,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3656⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5814,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z1975 u70 70),(R Z6896 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2928 113),(R Z7622 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3877⟩⟩,⟨⟨⟨Z320,Z5060,Z320,Z320⟩,⟨Z1407,Z6244,Z1407,Z1407⟩,⟨Z2227,Z7086,Z2227,Z2227⟩,Z3165⟩,⟨⟨(R Z564 u67 67),Z5242,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1579 32),(R Z6510 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z7386 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3446⟩,⟨⟨Z967,Z5561,Z967,Z967⟩,⟨Z1822,Z6769,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7546 u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3703⟩,⟨⟨(R u32 Z1221 32),Z5872,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2020 119),(R (R Z6944 u70 70) u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2979,(R Z7718 u116 116),Z2979,Z2979⟩,Z4512⟩⟩,⟨⟨⟨Z359,Z5097,Z359,Z359⟩,⟨(R u96 Z1445 96),(R Z6306 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z7136,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3210⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5263,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1631 32),Z6584,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2429 112),(R Z7420 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3515⟩,⟨⟨Z1027,Z5701,Z1027,Z1027⟩,⟨(R Z1870 u116 116),Z6804,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2771,Z7585,Z2771,Z2771⟩,Z3763⟩,⟨⟨Z1284,Z6002,Z1284,Z1284⟩,⟨(R u112 Z2071 112),(R Z6963 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,Z7766,Z2999,Z2999⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4903,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u74 Z1347 74),(R Z6062 u70 70),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),(R Z6999 u70 70),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3055,(R Z7842 u116 116),Z3055,Z3055⟩⟩,⟨⟨(R u74 Z495 74),Z5152,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1505,Z6370,Z1505,Z1505⟩,⟨Z2314,(R Z7314 u116 116),Z2314,Z2314⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z747,Z5310,Z747,Z747⟩,⟨(R u96 Z1656 96),(R Z6672 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R Z7495 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3613⟩,⟨⟨(R u85 Z1122 85),Z5760,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1943,(R Z6863 u116 116),Z1943,Z1943⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7607,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3863⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5001,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1394,(R Z6112 u77 77),Z1394,Z1394⟩,⟨Z2205,(R Z7017 u70 70),Z2205,Z2205⟩,Z3132⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5203,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z6424,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z7355,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨Z883,Z5453,Z883,Z883⟩,⟨(R Z1762 u66 66),(R Z6726 u70 70),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2518 113),Z7530,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3663⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5837,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1992,(R Z6923 u70 70),Z1992,Z1992⟩,⟨(R u113 Z2936 113),Z7688,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3881⟩⟩,⟨⟨⟨Z341,Z5065,Z341,Z341⟩,⟨Z1411,Z6262,Z1411,Z1411⟩,⟨Z2231,Z7093,Z2231,Z2231⟩,Z3179⟩,⟨⟨(R Z591 u10 10),Z5251,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1599 96),Z6526,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z7403 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5603,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1843,Z6778,Z1843,Z1843⟩,⟨(R u51 Z2637 51),(R Z7552 u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3710⟩,⟨⟨(R u96 Z1236 96),Z5926,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),(R Z6949 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,Z7734,Z2985,Z2985⟩,Z4692⟩⟩,⟨⟨⟨Z372,Z5116,Z372,Z372⟩,⟨(R u96 Z1452 96),(R Z6318 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z7160 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3235 u55 55)⟩,⟨⟨Z679,Z5267,Z679,Z679⟩,⟨(R u32 Z1638 32),(R Z6606 u116 116),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2433 112),(R Z7445 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3534⟩,⟨⟨(R Z1039 u116 116),Z5712,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6810,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2776,Z7589,Z2776,Z2776⟩,Z3816⟩,⟨⟨(R Z1304 u81 81),Z6012,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,(R Z6968 u70 70),Z2083,Z2083⟩,⟨Z3026,(R Z7782 u116 116),Z3026,Z3026⟩,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4840,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1314,(R Z6030 u70 70),Z1314,Z1314⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6984 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3037,(R Z7797 u116 116),Z3037,Z3037⟩⟩,⟨⟨(R Z403 u70 70),Z5137,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1472,(R Z6330 u77 77),Z1472,Z1472⟩,⟨(R u112 Z2281 112),(R Z7299 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5288,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1645 96),(R Z6630 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R Z7466 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3555⟩,⟨⟨(R u85 Z1076 85),Z5733,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R Z1918 u117 117),Z6816,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2781 u117 117),Z7595,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3830⟩⟩,⟨⟨⟨Z161,Z4915,Z161,Z161⟩,⟨Z1355,(R (R Z6078 u70 70) u116 116),Z1355,Z1355⟩,⟨(R u74 Z2169 74),(R Z7004 u70 70),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3099 u116 116)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5164,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1521 32),Z6392,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z7322,Z2329,Z2329⟩,Z3337⟩,⟨⟨(R Z774 u77 77),Z5368,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6713 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2478 112),Z7512,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩,⟨⟨Z1134,Z5801,Z1134,Z1134⟩,⟨Z1956,(R Z6872 u116 116),Z1956,Z1956⟩,⟨(R Z2865 u55 55),Z7613,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3870⟩⟩,⟨⟨⟨Z263,Z5027,Z263,Z263⟩,⟨Z1400,(R Z6148 u116 116),Z1400,Z1400⟩,⟨Z2217,(R Z7028 u70 70),Z2217,Z2217⟩,(R Z3153 u117 117)⟩,⟨⟨Z551,Z5224,Z551,Z551⟩,⟨(R u96 Z1559 96),Z6440,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z7365,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨Z927,Z5480,Z927,Z927⟩,⟨Z1796,Z6735,Z1796,Z1796⟩,⟨(R u113 Z2556 113),Z7537,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩,⟨⟨(R u119 Z1193 119),Z5864,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2010,(R (R Z6933 u70 70) u77 77),Z2010,Z2010⟩,⟨Z2958,Z7698,Z2958,Z2958⟩,Z4016⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5070,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),Z6284,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,Z7100,Z2238,Z2238⟩,Z3189⟩,⟨⟨(R u74 Z605 74),Z5256,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1604 96),Z6552,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R Z7412 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3462⟩,⟨⟨Z1005,Z5662,Z1005,Z1005⟩,⟨Z1851,Z6793,Z1851,Z1851⟩,⟨Z2748,Z7566,Z2748,Z2748⟩,Z3733⟩,⟨⟨(R u96 Z1245 96),Z5966,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6954 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R Z7748 u116 116),Z2991,Z2991⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4854,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1333 u10 10),(R (R Z6044 u70 70) u77 77),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2133,(R Z6990 u70 70),Z2133,Z2133⟩,⟨(R Z3046 u115 115),(R Z7818 u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5141,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1482,(R Z6342 u77 77),Z1482,Z1482⟩,⟨Z2295,(R Z7304 u77 77),Z2295,Z2295⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z737,Z5303,Z737,Z737⟩,⟨(R u96 Z1649 96),Z6646,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R (R Z7478 u77 77) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3561⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5745,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1924,(R Z6833 u116 116),Z1924,Z1924⟩,⟨(R Z2785 u117 117),(R Z7599 u116 116),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3849⟩⟩,⟨⟨⟨Z187,Z4927,Z187,Z187⟩,⟨Z1374,(R Z6090 u70 70),Z1374,Z1374⟩,⟨(R u74 Z2177 74),(R Z7009 u70 70),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3105⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5183,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z6400,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R Z7326 u116 116),Z2338,Z2338⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5388,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6718 u70 70),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z7516 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5810,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1972 u70 70),(R Z6891 u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u113 Z2921 113),(R Z7618 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3874⟩⟩,⟨⟨⟨Z308,Z5057,Z308,Z308⟩,⟨Z1404,Z6238,Z1404,Z1404⟩,⟨Z2224,(R Z7069 u77 77),Z2224,Z2224⟩,Z3158⟩,⟨⟨(R Z560 u67 67),Z5232,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1575 32),Z6500,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z7377 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5537,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6764 u77 77),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7543,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3697⟩,⟨⟨(R u32 Z1216 32),Z5868,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,(R (R Z6938 u70 70) u77 77),Z2016,Z2016⟩,⟨(R (R Z2970 u50 50) u57 57),Z7710,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4212⟩⟩,⟨⟨⟨Z354,Z5083,Z354,Z354⟩,⟨(R u32 Z1432 32),(R Z6296 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R Z7131 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3206⟩,⟨⟨Z622,Z5260,Z622,Z622⟩,⟨(R u32 Z1627 32),Z6576,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),(R Z7416 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨Z1018,Z5679,Z1018,Z1018⟩,⟨(R Z1865 u116 116),Z6798,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7581,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3760⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5992,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6960 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2996,(R Z7756 u116 116),Z2996,Z2996⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4875,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u74 Z1341 74),(R Z6052 u70 70),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2141,(R (R Z6995 u70 70) u116 116),Z2141,Z2141⟩,⟨(R Z3051 u115 115),Z7825,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u65 Z452 65),Z5145,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,Z6352,Z1499,Z1499⟩,⟨Z2311,Z7311,Z2311,Z2311⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z741,Z5307,Z741,Z741⟩,⟨(R u96 Z1653 96),(R Z6666 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),Z7492,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3578⟩,⟨⟨Z1115,Z5750,Z1115,Z1115⟩,⟨Z1931,Z6847,Z1931,Z1931⟩,⟨(R u119 Z2833 119),Z7604,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4933,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1385,(R Z6100 u70 70),Z1385,Z1385⟩,⟨Z2189,(R Z7014 u70 70),Z2189,Z2189⟩,Z3121⟩,⟨⟨Z522,Z5189,Z522,Z522⟩,⟨(R u32 Z1535 32),Z6416,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),Z7331,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1759,(R Z6723 u70 70),Z1759,Z1759⟩,⟨(R u112 Z2487 112),Z7524,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3658⟩,⟨⟨(R u119 Z1181 119),Z5815,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1976 u70 70),(R Z6918 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u113 Z2930 113),Z7624,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5061,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1408,Z6250,Z1408,Z1408⟩,⟨Z2228,Z7088,Z2228,Z2228⟩,Z3167⟩,⟨⟨Z565,Z5247,Z565,Z565⟩,⟨(R u32 Z1580 32),(R Z6512 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z7398 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3447⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5583,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1828,Z6772,Z1828,Z1828⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7547,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3704⟩,⟨⟨(R u96 Z1229 96),(R Z5879 u70 70),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2022 119),(R (R Z6945 u70 70) u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2982,(R Z7720 u116 116),Z2982,Z2982⟩,Z4536⟩⟩,⟨⟨⟨Z360,Z5100,Z360,Z360⟩,⟨(R u96 Z1446 96),(R Z6308 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z7139 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3211⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5264,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),Z6594,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2430 112),(R Z7421 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩,⟨⟨Z1029,Z5704,Z1029,Z1029⟩,⟨Z1871,Z6807,Z1871,Z1871⟩,⟨Z2773,Z7586,Z2773,Z2773⟩,Z3764⟩,⟨⟨Z1292,Z6004,Z1292,Z1292⟩,⟨(R u112 Z2073 112),(R Z6964 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z3004 51),Z7768,(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z4904,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨Z1348,(R Z6066 u70 70),Z1348,Z1348⟩,⟨(R Z2162 u10 10),(R Z7000 u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3075⟩,⟨⟨(R u74 Z497 74),Z5157,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1507 85),Z6374,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2315,Z7317,Z2315,Z2315⟩,Z3326⟩,⟨⟨Z748,Z5312,Z748,Z748⟩,⟨(R u96 Z1657 96),Z6680,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z7496,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩,⟨⟨(R u85 Z1125 85),Z5778,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1948,Z6864,Z1948,Z1948⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7609,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3864⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5003,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1395,Z6120,Z1395,Z1395⟩,⟨Z2208,(R (R Z7022 u70 70) u116 116),Z2208,Z2208⟩,Z3138⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5210,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R Z6426 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z7356 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3425⟩,⟨⟨(R u2 Z895 2),Z5455,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R Z1763 u66 66),(R Z6728 u70 70),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7531,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3665⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5849,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1999,(R Z6924 u70 70),Z1999,Z1999⟩,⟨(R u113 Z2937 113),Z7689,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3882⟩⟩,⟨⟨⟨Z342,Z5066,Z342,Z342⟩,⟨Z1412,(R Z6272 u116 116),Z1412,Z1412⟩,⟨Z2232,Z7096,Z2232,Z2232⟩,Z3180⟩,⟨⟨(R u74 Z593 74),Z5252,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1600 96),Z6528,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z7404 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨Z989,Z5624,Z989,Z989⟩,⟨Z1844,(R Z6780 u77 77),Z1844,Z1844⟩,⟨Z2645,(R Z7554 u116 116),Z2645,Z2645⟩,Z3712⟩,⟨⟨(R u96 Z1238 96),(R Z5930 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R Z6950 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2987,(R Z7735 u116 116),Z2987,Z2987⟩,Z4720⟩⟩,⟨⟨⟨Z377,Z5122,Z377,Z377⟩,⟨(R u96 Z1456 96),(R Z6322 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z7161 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3236 u55 55)⟩,⟨⟨Z680,Z5271,Z680,Z680⟩,⟨(R u32 Z1640 32),(R Z6608 u116 116),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2434 112),(R (R Z7447 u77 77) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3536⟩,⟨⟨(R Z1040 u116 116),Z5720,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6811,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2777,Z7590,Z2777,Z2777⟩,Z3823⟩,⟨⟨(R Z1305 u81 81),Z6018,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2084,(R Z6969 u70 70),Z2084,Z2084⟩,⟨Z3029,(R Z7784 u116 116),Z3029,Z3029⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1316,(R Z6038 u70 70),Z1316,Z1316⟩,⟨Z2110,(R (R Z6986 u70 70) u116 116),Z2110,Z2110⟩,⟨Z3038,(R Z7805 u116 116),Z3038,Z3038⟩⟩,⟨⟨Z404,Z5138,Z404,Z404⟩,⟨Z1476,(R Z6332 u77 77),Z1476,Z1476⟩,⟨(R u112 Z2285 112),(R Z7300 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u119 Z3255 119)⟩,⟨⟨Z724,Z5289,Z724,Z724⟩,⟨(R u96 Z1646 96),(R Z6632 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R (R Z7468 u77 77) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3557⟩,⟨⟨(R u85 Z1082 85),Z5738,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R Z1920 u117 117),Z6817,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2782 u117 117),Z7596,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3831⟩⟩,⟨⟨⟨Z184,Z4916,Z184,Z184⟩,⟨Z1360,(R (R Z6080 u70 70) u116 116),Z1360,Z1360⟩,⟨Z2170,(R Z7006 u70 70),Z2170,Z2170⟩,Z3101⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5167,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1522 32),Z6394,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,Z7323,Z2332,Z2332⟩,Z3339⟩,⟨⟨Z775,Z5371,Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6715 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2479 112),Z7513,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩,⟨⟨Z1139,Z5807,Z1139,Z1139⟩,⟨Z1962,(R Z6873 u116 116),Z1962,Z1962⟩,⟨Z2866,Z7615,Z2866,Z2866⟩,Z3871⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5028,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1401,Z6158,Z1401,Z1401⟩,⟨Z2218,(R Z7029 u70 70),Z2218,Z2218⟩,(R Z3155 u117 117)⟩,⟨⟨Z554,Z5227,Z554,Z554⟩,⟨(R u96 Z1560 96),Z6444,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z7368,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5505,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1812 u115 115),Z6738,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2557 113),Z7538,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩,⟨⟨(R u32 Z1209 32),Z5865,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2013 119),(R (R Z6935 u70 70) u77 77),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2959,(R Z7699 u116 116),Z2959,Z2959⟩,Z4124⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5071,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),Z6288,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2240,(R Z7101 u116 116),Z2240,Z2240⟩,Z3190⟩,⟨⟨(R u74 Z606 74),Z5257,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1605 96),Z6560,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R Z7413 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465⟩,⟨⟨Z1015,Z5666,Z1015,Z1015⟩,⟨Z1853,Z6795,Z1853,Z1853⟩,⟨Z2749,Z7578,Z2749,Z2749⟩,Z3756⟩,⟨⟨(R u96 Z1247 96),(R Z5970 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6956 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2993,Z7752,Z2993,Z2993⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4870,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u74 Z1336 74),(R Z6046 u70 70),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2134,(R Z6992 u70 70),Z2134,Z2134⟩,⟨(R Z3047 u115 115),(R Z7820 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5142,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1485,(R Z6344 u77 77),Z1485,Z1485⟩,⟨Z2304,Z7307,Z2304,Z2304⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z738,Z5304,Z738,Z738⟩,⟨(R u96 Z1650 96),(R Z6656 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),(R Z7488 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3564⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5746,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1925,Z6840,Z1925,Z1925⟩,⟨(R u119 Z2821 119),Z7600,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4929,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1375,(R Z6092 u70 70),Z1375,Z1375⟩,⟨(R u74 Z2180 74),(R (R Z7010 u70 70) u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3108⟩,⟨⟨Z512,Z5184,Z512,Z512⟩,⟨(R u32 Z1532 32),Z6406,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,Z7327,Z2342,Z2342⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5389,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,(R Z6720 u70 70),Z1749,Z1749⟩,⟨(R u112 Z2483 112),Z7520,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3653⟩,⟨⟨(R Z1173 u55 55),Z5812,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1973 u70 70),(R Z6892 u70 70),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u113 Z2924 113),(R Z7620 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3875⟩⟩,⟨⟨⟨Z309,Z5058,Z309,Z309⟩,⟨Z1405,Z6240,Z1405,Z1405⟩,⟨Z2225,Z7082,Z2225,Z2225⟩,Z3163⟩,⟨⟨(R Z562 u67 67),Z5233,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1576 32),Z6502,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R Z7383 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3443⟩,⟨⟨Z936,Z5540,Z936,Z936⟩,⟨Z1818,Z6765,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7544,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3699⟩,⟨⟨(R u32 Z1218 32),Z5870,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2017 119),(R (R (R Z6940 u70 70) u77 77) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7712 u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4236⟩⟩,⟨⟨⟨Z356,Z5091,Z356,Z356⟩,⟨(R u96 Z1440 96),(R Z6298 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z7134,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3207⟩,⟨⟨Z628,Z5261,Z628,Z628⟩,⟨(R u32 Z1628 32),(R Z6578 u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),(R (R Z7417 u77 77) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩,⟨⟨Z1021,Z5692,Z1021,Z1021⟩,⟨Z1866,(R Z6800 u116 116),Z1866,Z1866⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7582 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3761⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5996,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6961 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2997,(R Z7757 u116 116),Z2997,Z2997⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨Z141,Z4878,Z141,Z141⟩,⟨Z1342,(R Z6058 u70 70),Z1342,Z1342⟩,⟨Z2144,(R Z6996 u70 70),Z2144,Z2144⟩,⟨Z3052,(R Z7834 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z488 74),Z5146,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1501 85),Z6362,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2312,Z7312,Z2312,Z2312⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z742,Z5308,Z742,Z742⟩,⟨(R u96 Z1654 96),(R Z6668 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z7493,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3589⟩,⟨⟨(R Z1119 u21 21),Z5751,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1934,(R Z6850 u116 116),Z1934,Z1934⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7605,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3861⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4935,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1388,Z6108,Z1388,Z1388⟩,⟨Z2203,(R Z7015 u70 70),Z2203,Z2203⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z531,Z5192,Z531,Z531⟩,⟨(R u96 Z1546 96),Z6420,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),(R Z7347 u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5416,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1760 u66 66),(R Z6724 u70 70),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2508 113),(R Z7525 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3660⟩,⟨⟨(R u85 Z1185 85),Z5816,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1977,(R Z6919 u70 70),Z1977,Z1977⟩,⟨(R u113 Z2933 113),Z7625,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3879⟩⟩,⟨⟨⟨Z328,Z5062,Z328,Z328⟩,⟨Z1409,Z6254,Z1409,Z1409⟩,⟨Z2229,(R Z7089 u116 116),Z2229,Z2229⟩,Z3175⟩,⟨⟨(R Z588 u10 10),Z5248,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1581 32),Z6516,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z7401 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3449⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5586,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1834,(R Z6773 u116 116),Z1834,Z1834⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7550,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3706⟩,⟨⟨(R u96 Z1232 96),Z5883,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,(R Z6946 u70 70),Z2025,Z2025⟩,⟨Z2983,(R Z7721 u116 116),Z2983,Z2983⟩,Z4604⟩⟩,⟨⟨⟨Z365,Z5104,Z365,Z365⟩,⟨(R u96 Z1450 96),(R Z6310 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z7146 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3233 u55 55)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5265,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),Z6596,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),(R Z7422 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩,⟨⟨(R Z1037 u116 116),Z5706,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6808,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2774,Z7587,Z2774,Z2774⟩,Z3810⟩,⟨⟨(R Z1301 u81 81),(R Z6006 u116 116),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2074 112),(R (R Z6965 u70 70) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R Z7770 u116 116),Z3005,Z3005⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨Z158,Z4909,Z158,Z158⟩,⟨(R u74 Z1350 74),(R Z6070 u70 70),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2164,(R Z7001 u70 70),Z2164,Z2164⟩,Z3077⟩,⟨⟨(R u74 Z498 74),Z5160,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1510 85),(R Z6378 u116 116),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2319,Z7318,Z2319,Z2319⟩,Z3331⟩,⟨⟨Z749,Z5326,Z749,Z749⟩,⟨(R u96 Z1658 96),Z6684,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z7498,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩,⟨⟨(R u85 Z1126 85),Z5785,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1950,Z6867,Z1950,Z1950⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7610,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3866⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5007,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1396,Z6126,Z1396,Z1396⟩,⟨Z2209,(R (R Z7024 u70 70) u116 116),Z2209,Z2209⟩,Z3144⟩,⟨⟨Z544,Z5211,Z544,Z544⟩,⟨(R u96 Z1556 96),(R Z6428 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z7360,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3428⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5459,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,(R Z6729 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z7532,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3666⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z5852,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R Z2002 u55 55),(R (R Z6926 u70 70) u116 116),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2939 113),Z7690,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3884⟩⟩,⟨⟨⟨Z346,Z5067,Z346,Z346⟩,⟨(R u32 Z1414 32),Z6274,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2235,Z7097,Z2235,Z2235⟩,Z3181⟩,⟨⟨(R u74 Z594 74),Z5253,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1601 96),Z6536,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z7405 u77 77) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3455⟩,⟨⟨Z992,Z5649,Z992,Z992⟩,⟨Z1845,(R Z6783 u77 77),Z1845,Z1845⟩,⟨Z2646,(R Z7555 u116 116),Z2646,Z2646⟩,Z3716⟩,⟨⟨(R u96 Z1241 96),Z5951,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R Z6951 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,Z7741,Z2988,Z2988⟩,Z4732⟩⟩,⟨⟨⟨Z378,Z5127,Z378,Z378⟩,⟨(R u96 Z1457 96),(R Z6324 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z7293 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z694 u10 10),Z5272,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z6618,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R (R Z7455 u77 77) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3540⟩,⟨⟨(R Z1041 u116 116),Z5723,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1899,(R Z6812 u116 116),Z1899,Z1899⟩,⟨Z2778,(R Z7591 u116 116),Z2778,Z2778⟩,Z3827⟩,⟨⟨(R Z1306 u81 81),Z6020,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6970 u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3031,(R Z7785 u116 116),Z3031,Z3031⟩,Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4848,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1325,(R Z6040 u70 70),Z1325,Z1325⟩,⟨Z2112,(R Z6987 u70 70),Z2112,Z2112⟩,⟨Z3041,(R Z7806 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R Z405 u70 70),Z5139,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1478,(R Z6338 u77 77),Z1478,Z1478⟩,⟨(R u112 Z2286 112),(R (R Z7301 u77 77) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3260⟩,⟨⟨Z735,Z5293,Z735,Z735⟩,⟨(R u96 Z1647 96),Z6636,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R (R Z7476 u77 77) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3559⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5743,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1922 u117 117),Z6829,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2783 u117 117),Z7597,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3832⟩⟩,⟨⟨⟨Z185,Z4923,Z185,Z185⟩,⟨Z1363,(R Z6082 u70 70),Z1363,Z1363⟩,⟨(R u74 Z2171 74),(R Z7007 u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z3103 u116 116)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5173,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1523 32),Z6396,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z7324,Z2333,Z2333⟩,Z3341⟩,⟨⟨Z777,Z5372,Z777,Z777⟩,⟨Z1712,(R (R Z6716 u70 70) u77 77),Z1712,Z1712⟩,⟨(R u112 Z2480 112),Z7514,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩,⟨⟨(R Z1147 u70 70),Z5808,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1967,(R Z6887 u70 70),Z1967,Z1967⟩,⟨(R u119 Z2876 119),Z7616,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3872⟩⟩,⟨⟨⟨Z267,Z5053,Z267,Z267⟩,⟨Z1402,Z6160,Z1402,Z1402⟩,⟨Z2219,(R Z7030 u70 70),Z2219,Z2219⟩,(R Z3156 u117 117)⟩,⟨⟨Z557,Z5230,Z557,Z557⟩,⟨(R u32 Z1573 32),Z6448,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R Z7371 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3436⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5508,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6742 u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2558 113),Z7539,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨(R u32 Z1210 32),Z5866,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,(R (R Z6936 u70 70) u77 77),Z2014,Z2014⟩,⟨Z2962,Z7703,Z2962,Z2962⟩,Z4148⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5072,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),Z6290,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z7105,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3191⟩,⟨⟨Z616,Z5258,Z616,Z616⟩,⟨(R u96 Z1606 96),Z6564,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R Z7414 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3488⟩,⟨⟨Z1016,Z5671,Z1016,Z1016⟩,⟨Z1857,Z6796,Z1857,Z1857⟩,⟨Z2750,Z7579,Z2750,Z2750⟩,Z3758⟩,⟨⟨Z1254,Z5974,Z1254,Z1254⟩,⟨(R u112 Z2061 112),(R Z6957 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2994,Z7753,Z2994,Z2994⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4871,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1338,(R Z6048 u70 70),Z1338,Z1338⟩,⟨Z2135,(R Z6993 u70 70),Z2135,Z2135⟩,⟨(R Z3049 u115 115),(R Z7821 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u65 Z446 65),Z5143,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1490 u21 21),(R Z6346 u77 77),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2305,Z7309,Z2305,Z2305⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z739,Z5305,Z739,Z739⟩,⟨(R u96 Z1651 96),(R Z6662 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),Z7490,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3566⟩,⟨⟨Z1095,Z5748,Z1095,Z1095⟩,⟨Z1929,(R Z6842 u116 116),Z1929,Z1929⟩,⟨(R u119 Z2822 119),Z7602,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4931,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1376,(R Z6094 u70 70),Z1376,Z1376⟩,⟨(R u74 Z2182 74),(R Z7011 u70 70),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3109⟩,⟨⟨Z518,Z5185,Z518,Z518⟩,⟨(R u32 Z1533 32),Z6410,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),Z7329,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5410,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1750,(R Z6721 u70 70),Z1750,Z1750⟩,⟨(R u112 Z2484 112),Z7522,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3654⟩,⟨⟨(R u85 Z1175 85),Z5813,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1974 u70 70),(R (R Z6895 u70 70) u116 116),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2927 113),(R Z7621 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3876⟩⟩,⟨⟨⟨Z310,Z5059,Z310,Z310⟩,⟨Z1406,Z6242,Z1406,Z1406⟩,⟨Z2226,Z7085,Z2226,Z2226⟩,Z3164⟩,⟨⟨(R Z563 u67 67),Z5236,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),Z6506,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z7385 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3445⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5541,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1821,Z6766,Z1821,Z1821⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7545,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3701⟩,⟨⟨(R u32 Z1219 32),Z5871,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2019 119),(R (R Z6941 u70 70) u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2978,Z7713,Z2978,Z2978⟩,Z4240⟩⟩,⟨⟨⟨Z357,Z5093,Z357,Z357⟩,⟨(R u96 Z1444 96),(R Z6300 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7135,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3208⟩,⟨⟨Z634,Z5262,Z634,Z634⟩,⟨(R u32 Z1629 32),(R Z6580 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R Z7418 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩,⟨⟨Z1023,Z5697,Z1023,Z1023⟩,⟨(R Z1869 u116 116),Z6803,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7583,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3762⟩,⟨⟨Z1281,Z5998,Z1281,Z1281⟩,⟨(R u112 Z2070 112),(R Z6962 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2998,(R Z7758 u116 116),Z2998,Z2998⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4900,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u74 Z1343 74),(R Z6060 u70 70),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2158 u10 10),(R Z6998 u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3054,(R Z7835 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z489 74),Z5147,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1503 85),Z6366,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2313,Z7313,Z2313,Z2313⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z743,Z5309,Z743,Z743⟩,⟨(R u96 Z1655 96),(R Z6670 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z7494,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3595⟩,⟨⟨Z1121,Z5752,Z1121,Z1121⟩,⟨Z1937,(R Z6857 u116 116),Z1937,Z1937⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7606 u116 116),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,(R Z6110 u77 77),Z1390,Z1390⟩,⟨Z2204,(R (R Z7016 u70 70) u116 116),Z2204,Z2204⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5196,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z6422,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),Z7353,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5417,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u66 66),(R (R Z6725 u70 70) u116 116),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2509 113),Z7529,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3661⟩,⟨⟨(R u85 Z1186 85),Z5834,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1990,(R Z6922 u70 70),Z1990,Z1990⟩,⟨(R u113 Z2934 113),Z7631,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3880⟩⟩,⟨⟨⟨Z329,Z5064,Z329,Z329⟩,⟨Z1410,Z6258,Z1410,Z1410⟩,⟨Z2230,Z7092,Z2230,Z2230⟩,Z3176⟩,⟨⟨Z590,Z5249,Z590,Z590⟩,⟨(R u32 Z1582 32),Z6524,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R Z7402 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5597,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1839,Z6776,Z1839,Z1839⟩,⟨(R u51 Z2633 51),Z7551,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3708⟩,⟨⟨(R u96 Z1235 96),(R Z5895 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6948 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,Z7730,Z2984,Z2984⟩,Z4620⟩⟩,⟨⟨⟨Z366,Z5110,Z366,Z366⟩,⟨(R u96 Z1451 96),(R Z6314 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z7152 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3234⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨(R u32 Z1636 32),Z6604,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),(R (R Z7438 u77 77) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3533⟩,⟨⟨(R Z1038 u116 116),Z5707,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6809,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2775,Z7588,Z2775,Z2775⟩,Z3814⟩,⟨⟨(R Z1302 u81 81),(R Z6008 u116 116),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),(R Z6966 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R Z7776 u116 116),Z3009,Z3009⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨Z159,Z4910,Z159,Z159⟩,⟨(R u74 Z1352 74),(R Z6074 u70 70),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2166 74),(R Z7002 u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3078⟩,⟨⟨(R u74 Z501 74),Z5162,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1515 u77 77),(R Z6380 u116 116),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2326,Z7319,Z2326,Z2326⟩,Z3333⟩,⟨⟨(R Z772 u77 77),Z5351,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6686,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2476 112),Z7499,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩,⟨⟨(R u85 Z1128 85),Z5787,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1951,(R Z6869 u116 116),Z1951,Z1951⟩,⟨Z2852,Z7611,Z2852,Z2852⟩,Z3868⟩⟩,⟨⟨⟨Z261,Z5015,Z261,Z261⟩,⟨Z1397,Z6132,Z1397,Z1397⟩,⟨Z2212,(R (R Z7025 u70 70) u116 116),Z2212,Z2212⟩,Z3150⟩,⟨⟨Z545,Z5213,Z545,Z545⟩,⟨(R u96 Z1557 96),Z6432,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z7361,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3430⟩,⟨⟨Z920,Z5476,Z920,Z920⟩,⟨(R u51 Z1773 51),(R Z6730 u70 70),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2554 113),(R Z7533 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3668⟩,⟨⟨Z1191,Z5859,Z1191,Z1191⟩,⟨Z2004,(R Z6927 u70 70),Z2004,Z2004⟩,⟨Z2942,(R Z7691 u116 116),Z2942,Z2942⟩,Z3885⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5068,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z6276,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z7098,Z2236,Z2236⟩,Z3182⟩,⟨⟨(R u74 Z595 74),Z5254,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1602 96),(R Z6546 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),(R Z7409 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3456⟩,⟨⟨Z993,Z5652,Z993,Z993⟩,⟨Z1846,(R Z6785 u77 77),Z1846,Z1846⟩,⟨Z2648,(R Z7556 u116 116),Z2648,Z2648⟩,Z3719⟩,⟨⟨(R u96 Z1242 96),(R Z5954 u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z6952 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2989,(R Z7742 u116 116),Z2989,Z2989⟩,Z4734⟩⟩,⟨⟨⟨Z379,Z5132,Z379,Z379⟩,⟨(R u96 Z1458 96),(R (R Z6326 u77 77) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z7294 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u119 Z3251 119)⟩,⟨⟨Z695,Z5280,Z695,Z695⟩,⟨(R u96 Z1643 96),Z6620,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R Z7459 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3542⟩,⟨⟨(R u85 Z1070 85),Z5724,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1901,Z6813,Z1901,Z1901⟩,⟨Z2779,Z7592,Z2779,Z2779⟩,Z3828⟩,⟨⟨Z1307,Z6022,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6982 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R Z7786 u116 116),Z3032,Z3032⟩,Z4782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28081 ok28081)
