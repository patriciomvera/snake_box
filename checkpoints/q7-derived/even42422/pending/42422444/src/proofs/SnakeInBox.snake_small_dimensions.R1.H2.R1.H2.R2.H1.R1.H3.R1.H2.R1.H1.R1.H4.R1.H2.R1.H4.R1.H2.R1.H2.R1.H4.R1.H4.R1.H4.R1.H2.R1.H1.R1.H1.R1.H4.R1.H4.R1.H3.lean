import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s38957 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3391869) (lf 1098993765584617510) (lf 1138821)) (node (lf 98967590576260) (lf 9371846809433940754486) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105533) (lf 1157536166854606898) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 9224317869750525509644) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552835723) (lf 7526974227183351070744) (lf 909824988243640370) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 9298276025712291807322) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 5682227753418909384712) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 9224173760060007530518) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147957893) (lf 8855274910680699322396) (lf 12147957893) (lf 12147957893)) (node (lf 12685058213) (lf 141297310810134) (lf 12685058213) (lf 12685058213)) (node (lf 120410953375891) (lf 6567806576947399835656) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067032763) (lf 9224137733462011756570) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073885339) (lf 9298140890235679752232) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260109979) (lf 945846090358997028) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 7453178237092054122508) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 7453367401470543560740) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319511) (lf 6641512492847125954576) (lf 1126034055449444390) (lf 319511)) (node (lf 97318121808009) (lf 9372062982216054931510) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747289221) (lf 141300398358596) (lf 117111747289221) (lf 117111747289221)) (node (lf 761889) (lf 7748326147769501958166) (lf 761889) (lf 761889))) (node (node (lf 11745239179) (lf 8043492068447412797464) (lf 1098976173533069362) (lf 11745239179)) (node (lf 7583703087) (lf 1157507576733286408) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 675614713446580232) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663295664) (lf 8707809041183276679190) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 47830836387863) (lf 7379454321087469649950) (lf 47830836387863) (lf 47830836387863)) (node (lf 104465954169010) (lf 1098966829831716886) (lf 104465954169010) (lf 104465954169010)) (node (lf 121510330785989) (lf 9002812823478508863496) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445872513900345000124) (lf 882790197279359002) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237069837) (lf 9371783753541599313964) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 141299189956646) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 9002749775282748817420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473723) (lf 8707809048879858073636) (lf 3473723) (lf 3473723)))) (node (node (node (lf 92919001391241) (lf 6862900443329807499280) (lf 7748542331546732412970) (lf 92919001391241)) (node (lf 837765199746654346) (lf 9372080998813587701818) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12101532535098593321028) (lf 1157562556744679498) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105553) (lf 9002749780780306956310) (lf 2105553) (lf 2105553))) (node (node (lf 44533509398537) (lf 9372080980121890029592) (lf 1062957271581818948) (lf 44533509398537)) (node (lf 1466419) (lf 1157509776025010188) (lf 1466419) (lf 1466419)) (node (lf 1695947) (lf 7231817306008113594376) (lf 1695947) (lf 1695947)) (node (lf 136355885252788) (lf 738675003834531866) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 963857191877664914) (lf 7822257243650597011486) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622745) (lf 801725404724740122) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 9224281838754483224584) (lf 65427317907539) (lf 65427317907539)) (node (lf 1056889) (lf 84670315036698) (lf 1056889) (lf 1056889))) (node (node (lf 10551960966121102983190) (lf 8043618181331607306286) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 4228309039) (lf 17247879206) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 7748398199865981878284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457359) (lf 1062942977795899430) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476885643) (lf 9371783738148436525072) (lf 93466408058922) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 9372062994310682837068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120410282221707) (lf 1126029657402867745) (lf 120410282221707) (lf 120410282221707)) (node (lf 68177238007884) (lf 7453250300183650320406) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 1728659) (lf 8043537106642709839900) (lf 9224471026222716846154) (lf 1728659)) (node (lf 64324987412517) (lf 1157536164304470028) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 8707601867903835865096) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 945840589646381082) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859676187) (lf 6715398561528040243240) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924883483) (lf 88521021767706) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 675616912469835788) (lf 8120901719) (lf 8120901719)) (node (lf 3490065) (lf 90167335764004) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 9372080992216517935150) (lf 1319071) (lf 1319071)) (node (lf 516129) (lf 1157540564364312618) (lf 516129) (lf 516129)) (node (lf 14832853197) (lf 7748515293456293724172) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 107759119400998) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9463472261) (lf 3506557) (lf 7382827046) (lf 9463472261)) (node (lf 29689901285415) (lf 8043708257722201391158) (lf 29689901285415) (lf 29689901285415)) (node (lf 1450145) (lf 141299190399026) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 1062926485256241164) (lf 17114587355) (lf 17114587355))) (node (node (lf 95118293082253) (lf 9150287705672744402968) (lf 909824989183164466) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 9372063014101892137072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 6567671468958578475016) (lf 130306155323595) (lf 130306155323595)) (node (lf 69276682272814) (lf 8707745990788493377558) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14295474309) (lf 8043699236229295472668) (lf 14295474309) (lf 14295474309)) (node (lf 65424767508531) (lf 801729254424723478) (lf 65424767508531) (lf 65424767508531)) (node (lf 119860996235410) (lf 765686710423339016) (lf 119860996235410) (lf 119860996235410)) (node (lf 138555311210682) (lf 801725403047018522) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 120407194820747) (lf 9372062974519473537064) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029082) (lf 1157554857613033508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626206978123) (lf 693631315811188748) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457325) (lf 882795694300626980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2751602697) (lf 8043465042451602014224) (lf 7748434245155675324458) (lf 2751602697)) (node (lf 96768365985928) (lf 9298077849736501100602) (lf 96768365985928) (lf 96768365985928)) (node (lf 116561655931012) (lf 1157559257807093828) (lf 116561655931012) (lf 116561655931012)) (node (lf 1827037) (lf 9002704744784033169430) (lf 1827037) (lf 1827037))) (node (node (lf 13892968593) (lf 9371657641756916432920) (lf 909834884250943556) (lf 13892968593)) (node (lf 7583703081) (lf 765686706262515720) (lf 7583703081) (lf 7583703081)) (node (lf 8707800064226900869260) (lf 7453160220494521352200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727597867061) (lf 9224317875248083648534) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 7527046288075924013086) (lf 5838921751) (lf 5838921751)) (node (lf 104465887019158) (lf 1157562553255018518) (lf 104465887019158) (lf 104465887019158)) (node (lf 14295916741) (lf 882780300735184904) (lf 14295916741) (lf 14295916741)) (node (lf 69827243729007) (lf 8707773014585280905242) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10478164998020239958028) (lf 9371864818334892130348) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 141300398063654) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 882782497342275596) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440961) (lf 9224317882944665042980) (lf 3440961) (lf 3440961)))) (node (node (node (lf 756688309946753156) (lf 8043492064049366286352) (lf 9002920928561263624234) (lf 756688309946753156)) (node (lf 102266259726474) (lf 9372026963314640552008) (lf 102266259726474) (lf 102266259726474)) (node (lf 14027399365) (lf 115457378926674) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 801723200399786006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849055752) (lf 6641539521041959993372) (lf 945866979402203210) (lf 82209907429036952849055752)) (node (lf 3892740147) (lf 76968364351500) (lf 3892740147) (lf 3892740147)) (node (lf 5436465225) (lf 8707556831907562078216) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 7453223280784909303834) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774806) (lf 9297996769550045495326) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622809) (lf 1157536165243994138) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822102) (lf 9002956938666584981512) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2105593) (lf 1098962979259269146) (lf 2105593) (lf 2105593))) (node (node (lf 10671579287) (lf 8855355985369596788782) (lf 10671579287) (lf 10671579287)) (node (lf 8523341855) (lf 137447611514918) (lf 8523341855) (lf 8523341855)) (node (lf 9224362949183415074970) (lf 9002776796880513089548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424597) (lf 1125993373518610470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 24740957921293) (lf 9298140877041540218896) (lf 1125993373519167530) (lf 24740957921293)) (node (lf 130304007577771) (lf 9372026966613175435342) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860459298954) (lf 134149076582510) (lf 119860459298954) (lf 119860459298954)) (node (lf 139104396091597) (lf 765694407407386646) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013756563) (lf 8043555121041219354652) (lf 115456640614482) (lf 12013756563)) (node (lf 11363716799950966136868) (lf 1157554856002420748) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 9224110701968642834440) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410180837560) (lf 1098962979258679322) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 49480036745243) (lf 7600878305864728363048) (lf 49480036745243) (lf 49480036745243)) (node (lf 103916399648923) (lf 90162503909409) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 7453160222693544607756) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 7231889378995314442276) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 9150566944242804670516) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 141298653577258) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 9002893890470824935436) (lf 16980353237) (lf 16980353237)) (node (lf 3441009) (lf 107760058925094) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1155205) (lf 3408255) (lf 129749754937382) (lf 1155205)) (node (lf 57727112241161) (lf 8855401025763917086774) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 97865192816690) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1098955282812141580) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 6346391613663047041048) (lf 945853785665323058) (lf 112711552966797)) (node (lf 34637770743847) (lf 88521021857818) (lf 34637770743847) (lf 34637770743847)) (node (lf 112713566560397) (lf 630578721601978376) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 7748542320551616135190) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954848893111255172) (lf 8855364982673246896156) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 65424633258023) (lf 909809593067249686) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 765686711362863112) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366109) (lf 801725403986542618) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6862900449933387776138) (lf 9297942734051098345516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124085) (lf 141298250989604) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 738667307253137420) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506479) (lf 7748542328248197529636) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40134926016521) (lf 5829873768000938803216) (lf 7453367404769078444074) (lf 40134926016521)) (node (lf 1400875) (lf 8043735281518988918842) (lf 1400875) (lf 1400875)) (node (lf 1761481) (lf 141300801011786) (lf 1761481) (lf 1761481)) (node (lf 1826977) (lf 6272631657866327261206) (lf 1826977) (lf 1826977))) (node (node (lf 13892968607) (lf 9371729699350954491928) (lf 945863680867319876) (lf 13892968607)) (node (lf 11879702673) (lf 1157554855733985288) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 675614718278418440) (lf 1695823) (lf 1695823)) (node (lf 68177774944308) (lf 82471291781142) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 118207768879251) (lf 7527055295275178770462) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639541) (lf 88521021112346) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 882780301674709000) (lf 16443449557) (lf 16443449557)) (node (lf 115457138711704186097745982) (lf 9224281848650087874586) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12684861581) (lf 9372026947921477763116) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 115459526115366) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 1062926485121449996) (lf 138003676356819) (lf 138003676356819)) (node (lf 3547567) (lf 1125990074984284196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 9371729694952907980816) (lf 8707809052178392956970) (lf 900812294652559497)) (node (lf 59926672416811) (lf 8855365009061525962828) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564270217) (lf 17247879272) (lf 14564270217) (lf 14564270217)) (node (lf 65978214719528) (lf 82470351716374) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 11879456905) (lf 7526983236581629083676) (lf 9224317903835385970762) (lf 11879456905)) (node (lf 837769598330101906) (lf 765688905285771276) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965261) (lf 9224065665972369047560) (lf 7583965261) (lf 7583965261)) (node (lf 69277286588470) (lf 738675008666370074) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 14563877015) (lf 9371864810638310735902) (lf 14563877015) (lf 14563877015)) (node (lf 33539064422427) (lf 88521021653018) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967038163) (lf 74774173515784) (lf 14967038163) (lf 14967038163)) (node (lf 3482023) (lf 1125984577426210842) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 9371909855430677545006) (lf 12819095703) (lf 12819095703)) (node (lf 17114325179) (lf 1157522972178006058) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 7453286323483111211020) (lf 8389369947) (lf 8389369947)) (node (lf 3391835) (lf 97863514603558) (lf 3391835) (lf 3391835)))) (node (node (node (lf 24191134990349) (lf 9372080975723843518480) (lf 7748515314347014651954) (lf 24191134990349)) (node (lf 130304812884139) (lf 9372026969911710318676) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162635) (lf 137449758998638) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554573168844) (lf 7231925400095752077334) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 12147957907) (lf 9371729701549977747484) (lf 9224435001823744327762) (lf 12147957907)) (node (lf 103915996995749) (lf 1157562552583929868) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 909801896485896200) (lf 1728595) (lf 1728595)) (node (lf 69827377979451) (lf 7231889373497756303386) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421711769747) (lf 9371765736944066543656) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001394393243) (lf 765702099425329185) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 675616917301673996) (lf 16711885015) (lf 16711885015)) (node (lf 3440925) (lf 8707628904894762926116) (lf 3440925) (lf 3440925))) (node (node (lf 3489988645) (lf 8043618185729653817398) (lf 3489988645) (lf 3489988645)) (node (lf 1564861) (lf 141298653642794) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 909804097925365772) (lf 16980353181) (lf 16980353181)) (node (lf 3539313) (lf 1062960569982205990) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1613957) (lf 5829855753602429288464) (lf 134148204118054) (lf 1613957)) (node (lf 57727649128457) (lf 9298140897932261146678) (lf 57727649128457) (lf 57727649128457)) (node (lf 5637767237) (lf 1157562555134066738) (lf 5637767237) (lf 5637767237)) (node (lf 778333) (lf 6272586621870053474326) (lf 778333) (lf 778333))) (node (node (lf 7527046286980976582794) (lf 7379409281792660979736) (lf 1062947375977168946) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 630578716837249032) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 630578722541502472) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279995991730552880) (lf 9002920917566147346454) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087519273092) (lf 9371927859933582409756) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 93696104730989123407757334) (lf 1062938032812687382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711230532) (lf 7748434226463977652232) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 114852675792886373586534460) (lf 882790196339834906) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 9371765739143089799212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094074925) (lf 93469293232166) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 7453223273088327909388) (lf 67626072694859) (lf 67626072694859)) (node (lf 3506485) (lf 9002920925262728740900) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92918464454789) (lf 6198817656675055681552) (lf 882798992835510314) (lf 92918464454789)) (node (lf 3892690987) (lf 9371927876426256826426) (lf 3892690987) (lf 3892690987)) (node (lf 57729796874309) (lf 1098989367538040865) (lf 57729796874309) (lf 57729796874309)) (node (lf 1810593) (lf 7748371183765775745046) (lf 1810593) (lf 1810593))) (node (node (lf 113261375897744) (lf 9150539907251877609496) (lf 945863681806843972) (lf 113261375897744)) (node (lf 16174686381) (lf 725162012774154252) (lf 16174686381) (lf 16174686381)) (node (lf 1504262754990161999) (lf 6051225685288554807304) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 139104664330421) (lf 9224434968838395494422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488019) (lf 6863008537417445982238) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639145) (lf 765700457674129434) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 8707773004689676255240) (lf 16443416773) (lf 16443416773)) (node (lf 140754602934462) (lf 9224317877447106904090) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 34636696870935) (lf 6863008546213539004462) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 10805379110) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 1125976880844161036) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457353) (lf 882798990016725030) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13624254603) (lf 7822257235954015617040) (lf 9224317886243199926314) (lf 13624254603)) (node (lf 59927477723179) (lf 9298140910026889052236) (lf 59927477723179) (lf 59927477723179)) (node (lf 5235114059) (lf 141304022384744) (lf 5235114059) (lf 5235114059)) (node (lf 68727060930637) (lf 82471291240470) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 8855148809891132719132) (lf 111058594103370) (lf 7674638256168252833928)) (node (lf 1482805) (lf 882782497342234636) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 7231862342004387381256) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 765696601867206682) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563877001) (lf 9371927861033094037534) (lf 14563877001) (lf 14563877001)) (node (lf 67624193450027) (lf 88521021702170) (lf 67624193450027) (lf 67624193450027)) (node (lf 999917878962176150) (lf 9224470989938833129480) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3383707) (lf 909817289648685092) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 9298239972726016966702) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 909820588183601185) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 9002812825677532119052) (lf 6241820701) (lf 6241820701)) (node (lf 3408225) (lf 97864454127654) (lf 3408225) (lf 3408225)))) (node (node (node (lf 86321394720907) (lf 6420169582758764707864) (lf 9002893911361545863218) (lf 86321394720907)) (node (lf 130304007577741) (lf 9372081014206750490710) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625469003) (lf 1157562559563251828) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399170220) (lf 8707664925995200561174) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295670931) (lf 9371765730346996776988) (lf 129749754937448) (lf 14295670931)) (node (lf 134702322573477) (lf 1157515274254319638) (lf 134702322573477) (lf 134702322573477)) (node (lf 6040502355) (lf 74774172975112) (lf 6040502355) (lf 6040502355)) (node (lf 69277555056698) (lf 8707628899397204787226) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 102814874558611) (lf 8855355982071061905448) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528610987) (lf 1157532867380150308) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 693631310979350540) (lf 14564368537) (lf 14564368537)) (node (lf 3408159) (lf 7453286336677250744356) (lf 3408159) (lf 3408159))) (node (node (lf 99517413499013) (lf 9371783759039157452854) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105535) (lf 1157532868319674418) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 8707809035685718540300) (lf 6376087583) (lf 6376087583)) (node (lf 3473785) (lf 1126010965704917030) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 115456640434214) (lf 1204357)) (node (lf 3154452519) (lf 8855355989767643299894) (lf 3154452519) (lf 3154452519)) (node (lf 1515697) (lf 945853783786012705) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 76973196771340) (lf 8523603999) (lf 8523603999))) (node (node (lf 86321394720901) (lf 7600761203478323494936) (lf 8707773027779420438578) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 9372063002007264231514) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 6051162634893771505672) (lf 59928551661581) (lf 59928551661581)) (node (lf 69276749652046) (lf 7453367393773962166294) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 14295441541) (lf 9150422815860589019164) (lf 14295441541) (lf 14295441541)) (node (lf 16443154597) (lf 765694402843910166) (lf 16443154597) (lf 16443154597)) (node (lf 119861130461395) (lf 7231889363602151653384) (lf 119861130461395) (lf 119861130461395)) (node (lf 139654890217690) (lf 7231925402294775332890) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 102815008776339) (lf 9371927866530652176424) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001260044443) (lf 90166933094433) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 7748326142271943819276) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522857) (lf 7748515306650433257508) (lf 3522857) (lf 3522857)))) (node (node (node (lf 144038573555720) (lf 6862873421732043227152) (lf 137447141720102) (lf 144038573555720)) (node (lf 101716168319113) (lf 9372080996614564446262) (lf 101716168319113) (lf 101716168319113)) (node (lf 116561924391109) (lf 1062957271447273505) (lf 116561924391109) (lf 116561924391109)) (node (lf 729121) (lf 693636812966674454) (lf 729121) (lf 729121))) (node (node (lf 13892722827) (lf 8855148807692109463576) (lf 7748542345840383574084) (lf 13892722827)) (node (lf 3288702993) (lf 738665108095639560) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 6272568599774962565128) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153054011597390000) (lf 945838392502534166) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3691241495) (lf 8855193846986918133790) (lf 3691241495) (lf 3691241495)) (node (lf 855785096552530070) (lf 1157559254720086038) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 134705007206611) (lf 9224173752363426136072) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445872513899808129212) (lf 9224254827052323602458) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164982626875817996) (lf 7600977387255553949740) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8389107741) (lf 107756703236129) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 738667312621846540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3506491) (lf 945846089083928612) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187435657) (lf 7379409277394614468624) (lf 909820590197129258) (lf 110511187435657)) (node (lf 102266259734699) (lf 9371864833728054919240) (lf 102266259734699) (lf 102266259734699)) (node (lf 12101460473106039078920) (lf 141301337882706) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1712289) (lf 738672810179985430) (lf 1712289) (lf 1712289))) (node (node (lf 10035244966473436856328) (lf 6198817663272125448220) (lf 9003074065242245660740) (lf 10035244966473436856328)) (node (lf 32439284441139) (lf 738667307118895116) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972619) (lf 7453178234893030866952) (lf 14966972619) (lf 14966972619)) (node (lf 138554908508340) (lf 6272631660065350516762) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 963870386017198226) (lf 8043618172535514284062) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622837) (lf 1157522971104264218) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 945830695518486536) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056881) (lf 1125984577426096154) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 8855274920576303972398) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 141303619682342) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 765688909446594572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490127) (lf 93465870680102) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624369291) (lf 8043699229632225706000) (lf 1125993373519118378) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 9372081008709192351820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119860593524939) (lf 1126029660020228204) (lf 119860593524939) (lf 119860593524939)) (node (lf 68177238007852) (lf 7748398205363540017174) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 10403111059) (lf 9371702679952213475356) (lf 1126010965705277514) (lf 10403111059)) (node (lf 64325524299813) (lf 1157540562351046668) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 738665113061720072) (lf 14027432137) (lf 14027432137)) (node (lf 136905641107641) (lf 84669374971930) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50031738724379) (lf 9371729708147047514152) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 141297579900954) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 6272568601973985820684) (lf 5973385289) (lf 5973385289)) (node (lf 3522833) (lf 1098968476816818212) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 9371765743541136310324) (lf 1319069) (lf 1319069)) (node (lf 499769) (lf 93465468026913) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 882782499758440460) (lf 16980353243) (lf 16980353243)) (node (lf 3539297) (lf 1062957271447273510) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1122437) (lf 3539325) (lf 134148204068902) (lf 1122437)) (node (lf 1384489) (lf 9150512902146787754038) (lf 1384489) (lf 1384489)) (node (lf 2105521) (lf 1062947379399721010) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 1098955282677874700) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479126669) (lf 9297861658262689251352) (lf 9224281861844227407922) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 9372081028500401651824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 7231754255613330292744) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 882787997719232534) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 9298077833243826683932) (lf 14295670941) (lf 14295670941)) (node (lf 65424767508519) (lf 1157522970835828758) (lf 65424767508519) (lf 65424767508519)) (node (lf 119861130453138) (lf 8707628889501600137224) (lf 119861130453138) (lf 119861130453138)) (node (lf 139654822838458) (lf 8707664928194223816730) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 120409073901723) (lf 9372080988917983051816) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 90170758905892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 9002704739286475030540) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506477) (lf 9002893903664964468772) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4899282953) (lf 8855121781696298680336) (lf 8707664936990316838954) (lf 4899282953)) (node (lf 101166412497032) (lf 9371864826031473524794) (lf 101166412497032) (lf 101166412497032)) (node (lf 116561924366468) (lf 107760797532228) (lf 116561924366468) (lf 116561924366468)) (node (lf 1827033) (lf 693636813906198550) (lf 1827033) (lf 1827033))) (node (node (lf 11745353867) (lf 6715371531134182948888) (lf 9002920942854914785348) (lf 11745353867)) (node (lf 7583703057) (lf 909815644542287880) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132620) (lf 7748308125674411048968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528305913909) (lf 1062931982680129558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 387339256781275159) (lf 8043555122140730982430) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 3825655861) (lf 738675003700289562) (lf 3825655861) (lf 3825655861)) (node (lf 16443416787) (lf 8707745983091911983112) (lf 16443416787) (lf 16443416787)) (node (lf 69826975227999) (lf 909811794506760218) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10537361549) (lf 9371900847131911159852) (lf 10537361549) (lf 10537361549)) (node (lf 16980091067) (lf 111061479538726) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 909804095509151756) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473729) (lf 90167336304676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900803498022609028) (lf 9297870661063897497616) (lf 909820591136653354) (lf 900803498022609028)) (node (lf 1417261) (lf 9372062992111659581512) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 141301337997394) (lf 14564270277) (lf 14564270277)) (node (lf 62129453998121) (lf 882787994900414486) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731940489) (lf 6715326497336932417564) (lf 8707809069770579001418) (lf 9731940489)) (node (lf 3892756531) (lf 88520081588236) (lf 3892756531) (lf 3892756531)) (node (lf 7583965263) (lf 693629116787933192) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 7748371185964799000602) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210760) (lf 9371783745845017919518) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 945840589646340122) (lf 1531963) (lf 1531963)) (node (lf 14564384979) (lf 945830696458010632) (lf 14564384979) (lf 14564384979)) (node (lf 2105585) (lf 1125984577426145306) (lf 2105585) (lf 2105585))) (node (node (lf 122606218076311) (lf 9298077843139431333934) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325111) (lf 141304022384678) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 765688910386118668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473749) (lf 882803388063301670) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42333143965709) (lf 9371927853336512643088) (lf 9224471008630530801706) (lf 42333143965709)) (node (lf 103915460059301) (lf 9298276019115222040654) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860593516682) (lf 141303619682414) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104396091565) (lf 9002776802378071228438) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 9297933718055750565916) (lf 1126015363751673938) (lf 14161240211)) (node (lf 101716973740197) (lf 141296640311308) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 765686706262556680) (lf 14027399313) (lf 14027399313)) (node (lf 140754200232120) (lf 84670314496026) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 405355854314045467) (lf 8043600163634562908200) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 138001394393267) (lf 90170758316068) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 7748308127873434304524) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 7453250307880231714852) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 9371927873127721943092) (lf 29140078370853) (lf 29140078370853)) (node (lf 466977) (lf 1098971775351734305) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 882782500697964556) (lf 14832803997) (lf 14832803997)) (node (lf 3457393) (lf 1126007667169984550) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 11074117765) (lf 3473791) (lf 1099008059235991590) (lf 11074117765)) (node (lf 57727649128485) (lf 9371909859828724056118) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 141299190448178) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 9224470992137856385036) (lf 17114587343) (lf 17114587343))) (node (node (lf 6346382602072256233604) (lf 6420178589958019465240) (lf 9002956961756329164850) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 17247830049) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629963) (lf 8707493781512778776584) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722695761) (lf 909809595080851478) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087519273106) (lf 8855419025868775440412) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 65424633258007) (lf 909815645481811990) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 9224137723566407106568) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419772) (lf 9224173762259030786074) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043492070650799079562) (lf 7527082324569524437036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124077) (lf 1125990077601628196) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195851) (lf 6272631652368769122316) (lf 67626341195851) (lf 67626341195851)) (node (lf 3375413) (lf 909817291662245924) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926082057) (lf 6862891436130552741904) (lf 7748515309948968140842) (lf 40134926082057)) (node (lf 32438747504683) (lf 8855419042361449857082) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761487) (lf 1062960569982205985) (lf 1761487) (lf 1761487)) (node (lf 1810649) (lf 6567779563046216957974) (lf 1810649) (lf 1810649))) (node (node (lf 95668115996810) (lf 9371765728147973521432) (lf 8707809066472044118084) (lf 95668115996810)) (node (lf 16174686383) (lf 1157559253780561928) (lf 16174686383) (lf 16174686383)) (node (lf 61028331806795) (lf 9002686722688942260232) (lf 61028331806795) (lf 61028331806795)) (node (lf 65978550091828) (lf 1125982378402840598) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 100615985504407) (lf 7822203200455068467230) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639529) (lf 84671052693530) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 9224254817156718952456) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754603163870) (lf 945840591123136538) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 14832345229) (lf 9298276000423524368428) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 115457378631718) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 76973196230668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375433) (lf 1098968476951674916) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1155211) (lf 6862999522521609830416) (lf 945849387618811946) (lf 1155211)) (node (lf 33538124898341) (lf 9298086866831360507980) (lf 33538124898341) (lf 33538124898341)) (node (lf 972891882211803272) (lf 141303619682408) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61579698176040) (lf 1062931982679588886) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 14026940553) (lf 7600770212876601507868) (lf 1062960569982451786) (lf 14026940553)) (node (lf 100067639189650) (lf 1157518572118163468) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436448785) (lf 738665108229881864) (lf 5436448785) (lf 5436448785)) (node (lf 65978684325942) (lf 9002749782979330211866) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 101715094462601) (lf 8855419026968287068190) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232299) (lf 141297579786266) (lf 67624059232299) (lf 67624059232299)) (node (lf 122609976631447) (lf 1098953083654569992) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 765702099425345572) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 8855419035764380090414) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 882798990016725025) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 7748434228663000907788) (lf 6241869853) (lf 6241869853)) (node (lf 3473755) (lf 1062947375842476070) (lf 3473755) (lf 3473755)))) (node (node (node (lf 41783321034765) (lf 5829873772398985314328) (lf 882803390479368242) (lf 41783321034765)) (node (lf 130303739125901) (lf 9372081013107238862932) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458688581) (lf 141304022384750) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168812) (lf 7453286328980669349910) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 14295441555) (lf 6862999529118679597084) (lf 1126015363751723090) (lf 14295441555)) (node (lf 12685058227) (lf 725164212468531222) (lf 12685058227) (lf 12685058227)) (node (lf 50033618231379) (lf 945830694041731080) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 7453250302382673575962) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 87421711769739) (lf 8043618178033072422952) (lf 87421711769739) (lf 87421711769739)) (node (lf 105015911276715) (lf 1157518573728776228) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 9002686724887965515788) (lf 14564384921) (lf 14564384921)) (node (lf 3490077) (lf 765702103988781092) (lf 3490077) (lf 3490077))) (node (node (lf 3490021413) (lf 8855274924974350483510) (lf 3490021413) (lf 3490021413)) (node (lf 1564857) (lf 1125993373518610465) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 909804098462236684) (lf 6376087639) (lf 6376087639)) (node (lf 3408249) (lf 111058056986662) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 13221798021) (lf 6198790635077291409424) (lf 7919747110) (lf 13221798021)) (node (lf 57728185999369) (lf 9371927874227233570870) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 945863679390810145) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 6567734527049943171094) (lf 778329) (lf 778329))) (node (node (lf 7527046286980775231620) (lf 7526983234382605828120) (lf 1062947376514039858) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 630578723279699976) (lf 12819226795) (lf 12819226795)) (node (lf 114912724033677) (lf 9224002615577585745928) (lf 114912724033677) (lf 114912724033677)) (node (lf 111225898279994892218925104) (lf 909809596020375574) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237015) (lf 9372026939125384740892) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1157554856673509398) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 801715507442368520) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067245805) (lf 8707745992987516633114) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618172539877081226) (lf 7527109346167288709164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094074909) (lf 93467145748518) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 7748371178268217606156) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522871) (lf 909817292601770020) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110510650499205) (lf 6346391609265000529936) (lf 9002893906963499352106) (lf 110510650499205)) (node (lf 102816082665643) (lf 9298239979323086733370) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 1157559258209747018) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777873) (lf 738672809240461334) (lf 1777873) (lf 1777873))) (node (node (lf 113261375897738) (lf 9150548914451132366872) (lf 9224317900536851087428) (lf 113261375897738)) (node (lf 11879653521) (lf 1157507577001721868) (lf 11879653521) (lf 11879653521)) (node (lf 14027448523) (lf 693629111956094984) (lf 14027448523) (lf 14027448523)) (node (lf 138555110105300) (lf 1098960780236013590) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 118208171532435) (lf 9371765731446508404766) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 1157518573057687578) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 909801898902110216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105473) (lf 1062934181703385114) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915351) (lf 7896026214343152943150) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 17247830054) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 6567806579146423091212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3539273) (lf 909820588183601190) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1269899) (lf 8043618164838932889616) (lf 1062942977796407338) (lf 1269899)) (node (lf 59926403964941) (lf 9371927886321861476428) (lf 59926403964941) (lf 59926403964941)) (node (lf 6040420427) (lf 141303082762348) (lf 6040420427) (lf 6040420427)) (node (lf 68727060930605) (lf 1125982378402299926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237139) (lf 9150296715071022415900) (lf 1126010965705162826) (lf 1237139)) (node (lf 31339638579237) (lf 882794047046451212) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448525) (lf 7453223270889304653832) (lf 14027448525) (lf 14027448525)) (node (lf 66528440295513) (lf 801725399423041562) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7969822190145161576584) (lf 9372026940224896368670) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 32439015923739) (lf 141297579835418) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 1125974681821560840) (lf 1777753) (lf 1777753)) (node (lf 3408145) (lf 945846087204519972) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 9372026949020989390894) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 1157536166317735978) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 801717707405148172) (lf 8389369933) (lf 8389369933)) (node (lf 3440993) (lf 1125997771565187110) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112709673787531) (lf 6641530511643681980440) (lf 882803391418892338) (lf 112709673787531)) (node (lf 103915460010125) (lf 9150666044325327929434) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688525) (lf 137447141720097) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574799) (lf 801723204426416150) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10537345157) (lf 7527109337371195686940) (lf 137447141654632) (lf 10537345157)) (node (lf 16443154611) (lf 82465922490390) (lf 16443154611) (lf 16443154611)) (node (lf 120410953392339) (lf 1098953083654029320) (lf 120410953392339) (lf 120410953392339)) (node (lf 68177976049722) (lf 765696606430642202) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 120407060603027) (lf 9371864816135868874792) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001528610971) (lf 909817289648668705) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 6272586616372495335436) (lf 16711885001) (lf 16711885001)) (node (lf 3490079) (lf 7748434241857140441124) (lf 3490079) (lf 3490079))) (node (node (lf 810742502202318980) (lf 8043681236124437119030) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548473) (lf 909824986230177825) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 945832894944395276) (lf 6376054863) (lf 6376054863)) (node (lf 3506553) (lf 115455700910118) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1204363) (lf 3441021) (lf 1126015363751493670) (lf 1204363)) (node (lf 3691323431) (lf 9371864823832450269238) (lf 3691323431) (lf 3691323431)) (node (lf 1515681) (lf 945853786940391474) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 1098955282677825548) (lf 14967070935) (lf 14967070935))) (node (node (lf 95117487743109) (lf 8043483061248158040088) (lf 909824988646293554) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 9372081016405773746266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 630578717172793352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69276749652014) (lf 7748515298953851863062) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 14295670937) (lf 9297996768450533867548) (lf 14295670937) (lf 14295670937)) (node (lf 9002857885867424759972) (lf 765700457405693974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380739747986) (lf 7453250292487068925960) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139654890217658) (lf 7453286331179692605466) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 120407194820755) (lf 9298239969427482083368) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010609527555859234970) (lf 141298250874916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626206978131) (lf 693631315408535564) (lf 67626206978131) (lf 67626206978131)) (node (lf 3391789) (lf 882795693897973796) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 7526956208386795044880) (lf 7231925411090868355114) (lf 1122313)) (node (lf 828759099802157192) (lf 8043699252721969889338) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 954875284611965060) (lf 1157554859760517188) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 663585) (lf 8707556839604143472662) (lf 663585) (lf 663585))) (node (node (lf 11745353873) (lf 9150296712871999160344) (lf 909834883848290372) (lf 11745353873)) (node (lf 7583703085) (lf 74769341095944) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 6567716504954852261896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 9002956946363166375958) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 6862963501421172195358) (lf 5838725143) (lf 5838725143)) (node (lf 101167352135830) (lf 88520753332246) (lf 101167352135830) (lf 101167352135830)) (node (lf 14832804051) (lf 7453367386077380771848) (lf 14832804051) (lf 14832804051)) (node (lf 9445872510601273245884) (lf 7748542322750639390746) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10478164998020239958042) (lf 8043699245025388494892) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107381) (lf 107762944606246) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 765688905285812236) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375425) (lf 9002956954059747770404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261177481) (lf 7526983229984559317008) (lf 8707773023381373927466) (lf 110512261177481)) (node (lf 95669055742090) (lf 8855419050058031251528) (lf 95669055742090) (lf 95669055742090)) (node (lf 12101532535098593320968) (lf 141301337931858) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9445732885817342951584) (lf 9224110709665224228886) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 10035389090458612408332) (lf 6346391615862070296604) (lf 1098986069003452484) (lf 10035389090458612408332)) (node (lf 31889461510195) (lf 738678858970333196) (lf 31889461510195) (lf 31889461510195)) (node (lf 1827023) (lf 7748326140072920563720) (lf 1827023) (lf 1827023)) (node (lf 1135043461982617780) (lf 6567779565245240213530) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 963870386419859607) (lf 8855274911780210950174) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416524441) (lf 882794047985975322) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907479) (lf 8707809033486695284744) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105599) (lf 1062934181837635610) (lf 2105599) (lf 2105599))) (node (node (lf 10551960982613844549658) (lf 9297996778346138517550) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228243487) (lf 17247944742) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 8707628891700623392780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375445) (lf 1098971775351734310) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13624500363) (lf 9298077826646756917264) (lf 9003074050948594499626) (lf 13624500363)) (node (lf 90673421238059478307602444) (lf 9371927887421373104206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981897982156300426) (lf 1157562559026380908) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61579966644268) (lf 765694407004733462) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 12013723795) (lf 6862963500321660567580) (lf 1062964968028962898) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 141296640262156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 9002749773083725561864) (lf 16174948557) (lf 16174948557)) (node (lf 140754200461528) (lf 1062934181702844442) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 50031738740763) (lf 6863008542915004121128) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550600218) (lf 1125988427864424474) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 6567716507153875517452) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 90167872634916) (lf 3408153) (lf 3408153))) (node (node (lf 1319065) (lf 8043618184630142189620) (lf 1319065) (lf 1319065)) (node (lf 499761) (lf 141298653528106) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 8707745985290935238668) (lf 14832853149) (lf 14832853149)) (node (lf 3375473) (lf 107759522054182) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 11074084997) (lf 3359103) (lf 7919697958) (lf 11074084997)) (node (lf 22542605918217) (lf 9371873831031705026614) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105505) (lf 1157554858552557618) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 76973733691404) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552868493) (lf 9371648634557661675544) (lf 945853785262669874) (lf 112711552868493)) (node (lf 1433647) (lf 9372081032898448162936) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 7453115184498247565320) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946281) (lf 882787998256103446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670917) (lf 9371864809538799108124) (lf 14295670917) (lf 14295670917)) (node (lf 65424767508503) (lf 882787994900373526) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 765686710825992200) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 801725403449671706) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868947) (lf 7527055302971760164908) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 141298250924068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909905995) (lf 693631316348059660) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359023) (lf 882795694837497892) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 9150269686876188377104) (lf 9002812842170206535722) (lf 22541666230281)) (node (lf 101166882300040) (lf 8043708259921224646714) (lf 101166882300040) (lf 101166882300040)) (node (lf 14430101705) (lf 1157540566511796298) (lf 14430101705) (lf 14430101705)) (node (lf 1827025) (lf 9224065673668950442006) (lf 1827025) (lf 1827025))) (node (node (lf 13892837515) (lf 8855193843688383250456) (lf 909834884787814468) (lf 13892837515)) (node (lf 11879702701) (lf 1157540562082611208) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 675614717875765256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 82470754910230) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301523) (lf 9371720695450234617886) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639543) (lf 738678859909857306) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 882780301137838088) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975227967) (lf 9002920919765170602010) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12684861595) (lf 9298140892434703007788) (lf 12684861595) (lf 12684861595)) (node (lf 12685058221) (lf 141300800765990) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139035) (lf 945832893064986636) (lf 138003542139035) (lf 138003542139035)) (node (lf 3506497) (lf 1062939679395774500) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812294115631236) (lf 6862963493724590800912) (lf 9224281857446180896810) (lf 900812294115631236)) (node (lf 26941055131685) (lf 9372081006510169096264) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 1157562557281550418) (lf 13490495625) (lf 13490495625)) (node (lf 66527500509225) (lf 909809593067290646) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879456909) (lf 6862900449926877265948) (lf 945866979804856394) (lf 11879456909)) (node (lf 102816619602099) (lf 76974471299084) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 9002704737087451774984) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 738675008263716890) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028833030774792) (lf 8043681222930297585694) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 33539064487979) (lf 945844442769276954) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441748119) (lf 9224317867551502254088) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 1098962979393536026) (lf 3416479) (lf 3416479))) (node (node (lf 12819095707) (lf 8855401021365870575662) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 801734195516096545) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 9224137725765430362124) (lf 6241869909) (lf 6241869909)) (node (lf 3359063) (lf 909824986230177830) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217707533) (lf 9372026932528314974224) (lf 1125993373519233066) (lf 42334217707533)) (node (lf 95119232770189) (lf 9372081009808703979598) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 17247944814) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 765694407944257558) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161436819) (lf 9371720694350722990108) (lf 1062964968163213394) (lf 14161436819)) (node (lf 12416622771) (lf 1157559254048997388) (lf 12416622771) (lf 12416622771)) (node (lf 16174948497) (lf 801715503818391560) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 1125984577425555482) (lf 2056315) (lf 2056315))) (node (node (lf 49481915793435) (lf 8855256902879259574312) (lf 49481915793435) (lf 49481915793435)) (node (lf 103916399583387) (lf 90168610832420) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384981) (lf 675616916899020812) (lf 14564384981) (lf 14564384981)) (node (lf 3375389) (lf 7748398213060121411620) (lf 3375389) (lf 3375389))) (node (node (lf 28590255439909) (lf 9372026952319524274228) (lf 28590255439909) (lf 28590255439909)) (node (lf 401441) (lf 1157559256062263338) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 909804097522712588) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 945866977925742630) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13221601413) (lf 3539327) (lf 129750291808294) (lf 13221601413)) (node (lf 57728185999397) (lf 8855419040162426601526) (lf 57728185999397) (lf 57728185999397)) (node (lf 5100863557) (lf 1157559256599134258) (lf 5100863557) (lf 5100863557)) (node (lf 14966972575) (lf 6051225692985136201750) (lf 14966972575) (lf 14966972575))) (node (node (lf 7526974222789667537028) (lf 6641539518842936737816) (lf 9224317890641246437426) (lf 7526974222789667537028)) (node (lf 61027123585067) (lf 141303082745889) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793849485) (lf 630578722004631560) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722695729) (lf 8707773012386257649686) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087250788484) (lf 9150566931048665137180) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 65425170161703) (lf 945844442500841494) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544200349672429731908) (lf 7231925392399170682888) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 114852675792889672658288700) (lf 7453367395972985421850) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618172539944263826) (lf 8855247897879028072492) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094124061) (lf 1157562554194542628) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 6567779557548658819084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 8707773020082839044132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 324281165013975049) (lf 8043483056850111528976) (lf 882798992432857130) (lf 324281165013975049)) (node (lf 3087368235) (lf 9150566947541339553850) (lf 3087368235) (lf 3087368235)) (node (lf 14362984648) (lf 1157554860163170378) (lf 14362984648) (lf 14362984648)) (node (lf 1810641) (lf 7231862349700968775702) (lf 1810641) (lf 1810641))) (node (node (lf 113260302041226) (lf 8043618169236979400728) (lf 945863681269973060) (lf 113260302041226)) (node (lf 11879686313) (lf 141296371941384) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330891) (lf 675614718815289352) (lf 61029271330891) (lf 61029271330891)) (node (lf 68177573347380) (lf 1062931982814380054) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 118208171548823) (lf 8855220868584682405918) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639513) (lf 141297579245594) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 7748542312855034740744) (lf 14832804037) (lf 14832804037)) (node (lf 140754603163838) (lf 8707809043382299934746) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 8117414157133615939724) (lf 9372062976718496792620) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 141301337702438) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 1098955282677284876) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408201) (lf 9224471005331995918372) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10403029131) (lf 9371765723749927010320) (lf 9002956957358282653738) (lf 10403029131)) (node (lf 24741897609229) (lf 9371900864724097204300) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 17247944808) (lf 1663051) (lf 1663051)) (node (lf 65977744687144) (lf 82470754369558) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 97316510998665) (lf 7895918118056491204636) (lf 111058057232458) (lf 97316510998665)) (node (lf 102266662445202) (lf 801729253753634828) (lf 102266662445202) (lf 102266662445202)) (node (lf 7583965257) (lf 6272631650169745866760) (lf 7583965257) (lf 7583965257)) (node (lf 69277219209270) (lf 738675009203240986) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 119307280507017) (lf 9150566932148176764958) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576115755) (lf 1062938033081122842) (lf 34638576115755) (lf 34638576115755)) (node (lf 14430134423) (lf 1125974681821446152) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 801730896981180452) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 9371927869829187059758) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 882798994110578730) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 801717706465624076) (lf 6241820749) (lf 6241820749)) (node (lf 3539291) (lf 97863917256742) (lf 3539291) (lf 3539291)))) (node (node (node (lf 41784394776589) (lf 6198808653873847435288) (lf 8707746006181656166450) (lf 41784394776589)) (node (lf 97318390243469) (lf 9150566962934502342742) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 141303619698804) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957301805228) (lf 7748434234160559046678) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 12147990675) (lf 6863008536317934354460) (lf 9224471030620763357266) (lf 12147990675)) (node (lf 134702859460787) (lf 738672804677034006) (lf 134702859460787) (lf 134702859460787)) (node (lf 5772050515) (lf 74773770321928) (lf 5772050515) (lf 5772050515)) (node (lf 69827243499579) (lf 7748398207562563272730) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008792731) (lf 9371783751342576058408) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 882795691481792545) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 675616917838544908) (lf 14564368585) (lf 14564368585)) (node (lf 3522845) (lf 9002776810074652622884) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 9150422830154240180278) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 1157562554597195818) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 9224281840953506480140) (lf 6376087631) (lf 6376087631)) (node (lf 3424633) (lf 1098989367538040870) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 188425) (lf 6346364587667236257808) (lf 137447141654566) (lf 188425)) (node (lf 89464347826477860678582280) (lf 9150666024534118629430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 112713432342661) (lf 945863682545041476) (lf 112713432342661) (lf 112713432342661)) (node (lf 778273) (lf 7231817313704694988822) (lf 778273) (lf 778273))) (node (node (lf 7527046286980976582788) (lf 7600770210677578252312) (lf 9224434984231558283314) (lf 7527046286980976582788)) (node (lf 104465417232554) (lf 1157502079175065608) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306960629957) (lf 5682272789415183171592) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753663525072) (lf 9224281846451064619030) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 2080579607) (lf 9372062967922403770396) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841239) (lf 88520753266710) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771155) (lf 8707664918298619166728) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067180253) (lf 882790196742488090) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 8043618180232095678508) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 141298653020198) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 738667311682322444) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359035) (lf 9224281854147646013476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370117) (lf 6420178585559972954128) (lf 882798993372381226) (lf 110511187370117)) (node (lf 102815948431499) (lf 9372026955618059157562) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259970569) (lf 141300801126474) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 8707601875600417259542) (lf 2105561) (lf 2105561))) (node (node (lf 1187857) (lf 9150566928849641881624) (lf 107759522349124) (lf 1187857)) (node (lf 16174686377) (lf 693631310643806220) (lf 16174686377) (lf 16174686377)) (node (lf 1712335) (lf 6272586614173472079880) (lf 1712335) (lf 1712335)) (node (lf 138555110105268) (lf 82471291830294) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118209782210711) (lf 7527109338470707314718) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 801725399423000602) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 9002920909869565952008) (lf 1761367) (lf 1761367)) (node (lf 1056895) (lf 84669778165786) (lf 1056895) (lf 1056895))) (node (node (lf 52231030431771) (lf 8855256906177794457646) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 129753177489446) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 7231889365801174908940) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391821) (lf 945849385739436070) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1400971) (lf 8855274904083629555728) (lf 93465871188010) (lf 1400971)) (node (lf 59926403915789) (lf 9372026965513663807564) (lf 59926403915789) (lf 59926403915789)) (node (lf 6040436811) (lf 1157559260491448428) (lf 6040436811) (lf 6040436811)) (node (lf 62129722466349) (lf 6567806584643981230102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269907) (lf 9297870667660967264284) (lf 9224434997425697816650) (lf 1269907)) (node (lf 33538661834789) (lf 882782501436162060) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 7748371176069194350600) (lf 14027448521) (lf 14027448521)) (node (lf 66528440295481) (lf 882790193923670042) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 9372080983420424912926) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 1098966830100152346) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401685) (lf 5682272791614206427148) (lf 5973401685) (lf 5973401685)) (node (lf 3440913) (lf 90166933110820) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 9298276001523035996206) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 945849385739436065) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 9224173754562449391628) (lf 8389369885) (lf 8389369885)) (node (lf 3473761) (lf 909834881834975270) (lf 3473761) (lf 3473761)))) (node (node (node (lf 95118293049483) (lf 6862891440528599253016) (lf 9224254840246463135794) (lf 95118293049483)) (node (lf 130303739076749) (lf 9298239996915272777818) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 141304022384758) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 9002812831175090257942) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147990681) (lf 7822257242551085383708) (lf 1099008059236008044) (lf 12147990681)) (node (lf 12416622757) (lf 88520752676886) (lf 12416622757) (lf 12416622757)) (node (lf 118211795902611) (lf 74774709846024) (lf 118211795902611) (lf 118211795902611)) (node (lf 69277487677498) (lf 9002776804577094483994) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 102814874558603) (lf 8855419032465845207080) (lf 102814874558603) (lf 102814874558603)) (node (lf 102816351084699) (lf 1157536165915082788) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 6567734521552385032204) (lf 14564270233) (lf 14564270233)) (node (lf 3522847) (lf 801730900605157412) (lf 3522847) (lf 3522847))) (node (node (lf 94569275629700) (lf 8855337975369133785142) (lf 94569275629700) (lf 94569275629700)) (node (lf 1548465) (lf 909824992068845618) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 9002956940865608237068) (lf 8523604055) (lf 8523604055)) (node (lf 3539321) (lf 1062964968028782630) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 9799024772) (lf 3473789) (lf 129749620686886) (lf 9799024772)) (node (lf 3691372583) (lf 7896134305132256542774) (lf 3691372583) (lf 3691372583)) (node (lf 2105529) (lf 1157540564901183538) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 1125976880844701708) (lf 14967070927) (lf 14967070927))) (node (node (lf 112709673787525) (lf 8855139800492854706200) (lf 9002920932959310135346) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 9298276037806919712880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 6272523563778688778248) (lf 114912724082885) (lf 114912724082885)) (node (lf 61580100878382) (lf 882787997316579350) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 12147990661) (lf 9371783744745506291740) (lf 12147990661) (lf 12147990661)) (node (lf 1499191) (lf 1157518572789252118) (lf 1499191) (lf 1499191)) (node (lf 117661972979858) (lf 7748398197666958622728) (lf 117661972979858) (lf 117661972979858)) (node (lf 1144052860663316666) (lf 7748434236359582302234) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 102815008776331) (lf 9372026945722454507560) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 1062939679260966945) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278171) (lf 8707556834106585333772) (lf 51133398278171) (lf 51133398278171)) (node (lf 3440941) (lf 8707745998485074772004) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1677860873) (lf 7822104113566684741648) (lf 7453286339975785627690) (lf 1677860873)) (node (lf 101166882300068) (lf 8855355991966666555450) (lf 101166882300068) (lf 101166882300068)) (node (lf 112163609419908) (lf 141300398407748) (lf 112163609419908) (lf 112163609419908)) (node (lf 106390194915959185433296928) (lf 693636813369327638) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 13892837521) (lf 9297870665461944008728) (lf 8707773037675025088580) (lf 13892837521)) (node (lf 3288670225) (lf 88519813152776) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 7231799291609604079624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867093) (lf 945838393039405078) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 7379472335485979164702) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465954168982) (lf 141297311465494) (lf 104465954168982) (lf 104465954168982)) (node (lf 134704470319301) (lf 7748515291257270468616) (lf 134704470319301) (lf 134704470319301)) (node (lf 2089087) (lf 909811794104107034) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280076) (lf 8855355984270085161004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 107760797122598) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 801717702841647116) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408193) (lf 945846089620799524) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261243017) (lf 7822131135164449013776) (lf 909820590599782442) (lf 110512261243017)) (node (lf 102266125508746) (lf 9150566955237920948296) (lf 102266125508746) (lf 102266125508746)) (node (lf 99135754527527676485861384) (lf 1157559258746617938) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 765694402843951126) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035389090458612408328) (lf 6420178592157042720796) (lf 1126007667170394180) (lf 10035389090458612408328)) (node (lf 3624304691) (lf 1157515273583230988) (lf 3624304691) (lf 3624304691)) (node (lf 5436465229) (lf 693629116385280008) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 7231862351899992031258) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419851410) (lf 9150422816960100646942) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622825) (lf 909815645750247450) (lf 16711622825) (lf 16711622825)) (node (lf 12617996333166656897046) (lf 945830695921139720) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105597) (lf 9224434971037418749978) (lf 2105597) (lf 2105597))) (node (node (lf 10551960982613844549654) (lf 9371783754641110941742) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341871) (lf 137447141064737) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 765688909849247756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391829) (lf 93466407551014) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155085) (lf 9371864802941729341456) (lf 9224434979833511772202) (lf 1155085)) (node (lf 97318390292645) (lf 9298239990318203011150) (lf 97318390292645) (lf 97318390292645)) (node (lf 113263389532298) (lf 134148204118049) (lf 113263389532298) (lf 113263389532298)) (node (lf 68177036410924) (lf 8707628897198181531670) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 14161207443) (lf 7527046286976412385308) (lf 115456103743570) (lf 14161207443)) (node (lf 11363716799950966136882) (lf 1062926485121409036) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432081) (lf 738665113598590984) (lf 14027432081) (lf 14027432081)) (node (lf 140754200461496) (lf 84669777625114) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 31887850700827) (lf 7379517376979811090472) (lf 31887850700827) (lf 31887850700827)) (node (lf 103916399648939) (lf 1157562553523453978) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 7231799293808627335180) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 1125990074983694372) (lf 3424537) (lf 3424537))) (node (node (lf 1319057) (lf 9371864822732938641460) (lf 1319057) (lf 1319057)) (node (lf 499745) (lf 1157554858015686698) (lf 499745) (lf 499745)) (node (lf 14832804045) (lf 882782500161093644) (lf 14832804045) (lf 14832804045)) (node (lf 3408241) (lf 1098986069003108390) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 13221568645) (lf 3383707) (lf 137447141605414) (lf 13221568645)) (node (lf 57727112241189) (lf 9371900852629469298742) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 97863917256737) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 1125976880844750860) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835717) (lf 6198817661073102192664) (lf 8707809056576439468082) (lf 112711552835717)) (node (lf 61026184060971) (lf 88520082333708) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 7748263089678137262088) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 9224254824853300346902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 810733705035399300) (lf 8043708243428550230044) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 30239992635415) (lf 882794047717539862) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 9002776794681489833992) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727732084845) (lf 9002812833374113513498) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120409073868939) (lf 8855220876281263800364) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 1157559255659610148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626341195859) (lf 9224065668171392303116) (lf 67626341195859) (lf 67626341195859)) (node (lf 3457327) (lf 9224254832549881741348) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 9297843639466133225488) (lf 9224173771055123808298) (lf 40133852274697)) (node (lf 828759099802157192) (lf 9371873833230728282170) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1695945) (lf 111061479784522) (lf 1695945) (lf 1695945)) (node (lf 2105567) (lf 738672804811276310) (lf 2105567) (lf 2105567))) (node (node (lf 13892968587) (lf 7527046284777389129752) (lf 9224281871739832057924) (lf 13892968587)) (node (lf 11879702697) (lf 141296371826696) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898083468) (lf 8707538817509052563464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68177774944340) (lf 1098960780235964438) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 100615582834835) (lf 6862972508620426952734) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639465) (lf 84664945745946) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 9002893888271801679880) (lf 14564368581) (lf 14564368581)) (node (lf 115457138711704186634616894) (lf 909811795043631130) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14832345243) (lf 9371927868729675431980) (lf 14832345243) (lf 14832345243)) (node (lf 12685058205) (lf 115454224154657) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 76972793577484) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522881) (lf 1098968476817408036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652502148) (lf 9371720687753653223440) (lf 945849387216158762) (lf 900812294652502148)) (node (lf 26941055131661) (lf 8043708269816829296716) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399305) (lf 141303082745960) (lf 14027399305) (lf 14027399305)) (node (lf 65978214719560) (lf 945838390623125526) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 14026940557) (lf 7379409283991684235292) (lf 945866980341727306) (lf 14026940557)) (node (lf 102816619585683) (lf 141296639721484) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448841) (lf 693629117324804104) (lf 5436448841) (lf 5436448841)) (node (lf 69277286588502) (lf 8707601877799440515098) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 10268893321) (lf 8043699237328807100446) (lf 10268893321) (lf 10268893321)) (node (lf 33539064487963) (lf 1157540563290570778) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384919) (lf 1062924286098735112) (lf 14564384919) (lf 14564384919)) (node (lf 3449251) (lf 9224470999834437779482) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 9150548926545760272430) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 801734202965245994) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 7231925394598193938444) (lf 6241869901) (lf 6241869901)) (node (lf 3359067) (lf 945853783786012710) (lf 3359067) (lf 3359067)))) (node (node (node (lf 42334217805837) (lf 9298275985030361579536) (lf 7453367409167124955186) (lf 42334217805837)) (node (lf 130303739125925) (lf 9150566961834990714964) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 137447141654561) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 9224137731262988501014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537345171) (lf 8855220867485170778140) (lf 1062964968700084306) (lf 10537345171)) (node (lf 134702591025331) (lf 76974471954444) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855378520966094717072) (lf 882780298319020040) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827377979483) (lf 6567806586843004485658) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 49481915809819) (lf 9150404808059149271080) (lf 49481915809819) (lf 49481915809819)) (node (lf 138001394393259) (lf 141298250334244) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 8707538819708075819020) (lf 14564384969) (lf 14564384969)) (node (lf 3391773) (lf 765702103586127908) (lf 3391773) (lf 3391773))) (node (node (lf 2953117733) (lf 9372080995515052818484) (lf 2953117733) (lf 2953117733)) (node (lf 96718788214909369626001440) (lf 93466407551009) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 8707773006888699510796) (lf 14832738461) (lf 14832738461)) (node (lf 3506545) (lf 111057654333478) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1351813) (lf 5756068777307456864272) (lf 1126029657402867750) (lf 1351813)) (node (lf 57727112224777) (lf 9150566945342316298294) (lf 57727112224777) (lf 57727112224777)) (node (lf 5637734469) (lf 141299190513714) (lf 5637734469) (lf 5637734469)) (node (lf 17114587295) (lf 693636808537489430) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046280383705464964) (lf 6862900447727854010392) (lf 97863917699122) (lf 7527046280383705464964)) (node (lf 11142328850567662002218) (lf 141303619682337) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 130305886871693) (lf 9002641686692668473352) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279995991998988336) (lf 909809595483504662) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 954862087519223940) (lf 9298140883638609985564) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 65424633159703) (lf 141297311350806) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 7453286321284087955464) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 114852675792889672121417788) (lf 7748515301152875118618) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618172539944263818) (lf 9297969755648862617644) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107771) (lf 93461307244577) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 7231862344203410636812) (lf 67626341195803) (lf 67626341195803)) (node (lf 3424565) (lf 909817292064899108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 84122371432581) (lf 9371648630159615164432) (lf 8707746001783609655338) (lf 84122371432581)) (node (lf 3892674603) (lf 9298140900131284402234) (lf 3892674603) (lf 3892674603)) (node (lf 1646665) (lf 141300801060938) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 7453223278585886048278) (lf 2105565) (lf 2105565))) (node (node (lf 113261375783050) (lf 9371864807339775852568) (lf 9002956971651933814852) (lf 113261375783050)) (node (lf 11879686289) (lf 675616912134291468) (lf 11879686289) (lf 11879686289)) (node (lf 12322920488879407095882) (lf 9224047651573859532808) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 136905641074869) (lf 1062931983351250966) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782161559) (lf 7379508364282998194206) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 765696601867165722) (lf 12416639157) (lf 12416639157)) (node (lf 16443482325) (lf 909801898499457032) (lf 16443482325) (lf 16443482325)) (node (lf 1153061709118423230) (lf 945840591525789722) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1302559) (lf 9372080991117006307372) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 6979633185) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356763) (lf 76973733101580) (lf 138003676356763) (lf 138003676356763)) (node (lf 3424585) (lf 801734195516096550) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476770955) (lf 7527109330774125920272) (lf 945849388155682858) (lf 11476770955)) (node (lf 59926403964965) (lf 8855419052257054507084) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 137449758998632) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 1098960780235423766) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 8043492070646436053020) (lf 1098989367538286666) (lf 114910844559497)) (node (lf 102266796662930) (lf 1157522970164740108) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436416017) (lf 6567779555349635563528) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 9224110711864247484442) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 9298140884738121613342) (lf 12416393353) (lf 12416393353)) (node (lf 34638576050203) (lf 1157554856941944858) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038103) (lf 1125974681821495304) (lf 14967038103) (lf 14967038103)) (node (lf 3358983) (lf 882795691481808932) (lf 3358983) (lf 3358983))) (node (node (lf 1318945) (lf 9150666020136072118318) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 1157532867782803498) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 801717706868277260) (lf 8389369941) (lf 8389369941)) (node (lf 3375457) (lf 1098976173398310950) (lf 3375457) (lf 3375457)))) (node (node (node (lf 41784394874893) (lf 6346382606463792283672) (lf 882803390882021426) (lf 41784394874893)) (node (lf 130304007577765) (lf 9372026971011221946454) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 1126034055449444385) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371571884) (lf 801723204023762966) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14295474323) (lf 8043600157037493141532) (lf 1126015363751788626) (lf 14295474323)) (node (lf 12148170917) (lf 738678859641421846) (lf 12148170917) (lf 12148170917)) (node (lf 6040485971) (lf 1062924286098194440) (lf 6040485971) (lf 6040485971)) (node (lf 69277555056730) (lf 765696606027989018) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 120407194837147) (lf 9371846801737359360040) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001528610995) (lf 882795695575695396) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 6051225687487578062860) (lf 16711885013) (lf 16711885013)) (node (lf 3359007) (lf 7231925407792333471780) (lf 3359007) (lf 3359007))) (node (node (lf 99517145063557) (lf 9297996782744185028662) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564833) (lf 882803394304573490) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 945832894541742092) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 111058593857574) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 319497) (lf 6420151563962208682000) (lf 134148338384934) (lf 319497)) (node (lf 89464347826477860678565896) (lf 9372026953419035902006) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111478853765) (lf 107760797417540) (lf 117111478853765) (lf 117111478853765)) (node (lf 761937) (lf 7453178242589612261398) (lf 761937) (lf 761937))) (node (node (lf 10671497355) (lf 7822131139562495524888) (lf 1098976173398802482) (lf 10671497355)) (node (lf 3288719377) (lf 725162012505718792) (lf 3288719377) (lf 3288719377)) (node (lf 121509793800333) (lf 6051207670890045292552) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663525040) (lf 945838392099880982) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 30238650343447) (lf 9372080982320913285148) (lf 30238650343447) (lf 30238650343447)) (node (lf 855785096552530070) (lf 141297311399958) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564368595) (lf 801715507845021704) (lf 14564368595) (lf 14564368595)) (node (lf 139104664527037) (lf 9002893898167406329882) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537051025421) (lf 9297996777246626889772) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 97859890626593) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 738667312084975628) (lf 67626072629275) (lf 67626072629275)) (node (lf 3391803) (lf 945846088681275428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261111941) (lf 6641539514444890226704) (lf 9224254835848416624682) (lf 110512261111941)) (node (lf 102816082649227) (lf 9372062984415078187066) (lf 102816082649227) (lf 102816082649227)) (node (lf 57730333745161) (lf 1126010965704917025) (lf 57730333745161) (lf 57730333745161)) (node (lf 1777825) (lf 738672809643114518) (lf 1777825) (lf 1777825))) (node (node (lf 44531361882121) (lf 9372026936926361485336) (lf 107760059220036) (lf 44531361882121)) (node (lf 16174686353) (lf 725164211797442572) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 6567734519353361776648) (lf 14966972619) (lf 14966972619)) (node (lf 1135043461982617780) (lf 1098960780370280470) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 819742003801809042) (lf 7600896314765679738910) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416622761) (lf 801729254693158938) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 909801899438981128) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056893) (lf 1098962979259219994) (lf 1056893) (lf 1056893))) (node (node (lf 52231030431767) (lf 9150404811357684154414) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341883) (lf 141303082745894) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 7453250294686092181516) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359055) (lf 93465468026918) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1663115) (lf 9297996761853464100880) (lf 1098971775352242218) (lf 1663115)) (node (lf 59927477723149) (lf 9298276018015710412876) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410416455883) (lf 141303082827884) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 7231889371298733047830) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1466515) (lf 9371657643955939688476) (lf 1098989367672602698) (lf 1466515)) (node (lf 64325524299827) (lf 1157532865769537548) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948559) (lf 738665112659066888) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 909811792090546202) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 32437673631771) (lf 8855211866882985787432) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924949019) (lf 1157559254988521498) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401673) (lf 6051207673089068548108) (lf 5973401673) (lf 5973401673)) (node (lf 3457297) (lf 1062939679260983332) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 9372062977818008420398) (lf 270353) (lf 270353)) (node (lf 516153) (lf 945849388893880362) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 7453367388276404027404) (lf 14832853205) (lf 14832853205)) (node (lf 3490145) (lf 945863679390810150) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112710479093899) (lf 7379400274593406222360) (lf 7748542335944778924082) (lf 112710479093899)) (node (lf 130304812884109) (lf 9372026973210245202010) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 5534653800828964536328) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856700463) (lf 801723204963287062) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295474329) (lf 8043618171436002656284) (lf 14295474329) (lf 14295474329)) (node (lf 16443187381) (lf 82472029437974) (lf 16443187381) (lf 16443187381)) (node (lf 120410819158163) (lf 1125974681820905480) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204713140443) (lf 765696606967513114) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120407060603019) (lf 9150566937645734903848) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001260109995) (lf 945846087204503585) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 7231817308207136849932) (lf 16711884953) (lf 16711884953)) (node (lf 3424553) (lf 801730901007810596) (lf 3424553) (lf 3424553))) (node (node (lf 98967322140804) (lf 9150485880549023481910) (lf 98967322140804) (lf 98967322140804)) (node (lf 1548449) (lf 909824989921361970) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 945832895481266188) (lf 6376054815) (lf 6376054815)) (node (lf 3375485) (lf 115456103563302) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p38957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190431e80150012114a8e1c7470e8a1c0c2de82c4a38303ac8dfc05b000d46f63a587470ce146762f2817f036923ae8ce8397072623aa8cec8e5074224120bed19d035105e60be8179000d466631391990a3146ee39e85cd0dea189c397880d0fad46e63ca82e8a36f078c1d483cb081d46d61e991b385aa0c7a8d8c5070b85065e02a8006832b065c0028194a34f181c8d691a6a35f106c2f384a68d471d2c35151ad8bbe178421551ab8f4e0fba8d4c68d0d0d469e26e844b0c8946568ca83eea34b07d411751a380aa024a8d0c7550fc5467e3a787f4a33b189c3b788030fb11e164018784a337078c2f78091036946663ec919790061f1a3efc7530fbe189a8cac7a5101b203c40651939f52166c7ce51918af61baa8c7c5650bb214643e387c90e9a1d3c3f987710dc20f8c0d4518d86be40928c5c63308a546262b28518a30f229c35488a4972b0ad41d681f505012e4e5c98b95081d46160f291710c7a103a8c1c1a905d21dc48c0c7f70f2d45fe0fa83ad060945f620d8452a2f7182c2e14bcf97a22f3c207517997322e74207517787960e128bac57922e145ce17b810ea2e307940ad516d874645b23cec80f0f3945be1bf8248a2db1cfc2ee83ef03521e9c8b5c8030edd45a61f787eb0fda1eaa8b3c73f0e86198a8b2c5290a11458e02b826d0125458606f80068f9b203c3e6515f901e1efa536c3030401299e3a587470e8a29b433e8a66a2bb18dc317840d07f206142e280e703a9456e31b862f01da03a42e251598c8218dc003800f001212ba8abc4b108b945560db816ea2a715540a34ab5841608441078ab51722454600681fca29f003c003514b802e001a886c1b7028d28763a587490c96193450e42c58e8e1d141628702980330042cd8b4297c3083c35fc7490e8e07c427b82d90a1a1afa4afc46d08310b164af87470e8a1c141a582c506fe44345f0513f802a1244215510d8e8e1d1438282c506fe18dc317895f0b861d24886913785f61af2886c34b0b0244dc6358be909ee1434289913f184e00642158491221944de1a59137220a2fb289bc34b0b02450c27b850d220a2f5c00c80df226d450e28984f6858b1d1c3a28705058a18dc317895f0b86160420083f9180e0e1427c8c07228614f4032914aa29b0064003514b81b6190431e80070032002c2299145898210d28a1cb0b0a86305a897c74b0e8e451256fc10d10df03e400342c592be16043a387450e0a0d2c4378adf188e0b141888c4a858b1d1c3a486bd05b20b1256fc7490e8e13dc28686bb15bd2a1e16c82c890df0d2c437899718d929ae00b913a94bf1aa4164486f869621bc8a149dd80da2ba24d9c01b085521be160840107f20e141a586370c5e170c2c0874b0e921d1c3a282c9223e45248a58a87151a19f433d89dd14d608ec054845f0ce626cc4378a5f00da1974574912f1711452e35584f6a2931ab427b5147802e08028a2c26f0ce5450e4cb8c4a94171d2c3a487451442287433d8a0a940f19ec5035141852608d289fc74b0e8e316c89c8c26a27b0d6c165513b81b6001a89cc48f0ce144de2158461000d2fe610781f093270054003495f8e8e1d1438285b912be0dfc2c0874b132630045fc8c0d226b26143384bf99802160489a805708b611b423a8bf9002a10ac27f8006a26b300456b912988fa116a890c0172251446600b8116932716e43a387450e0a257c1bf8581223244841a5899322670384898c017225701740035129800e08f41005123803607fa5bec05d04892de61878b26932b149c35d4993880e100489383051326265456fcc75132f0c441654995932a447c5be499588b611b423a911f22462de24c9c9930cae1004205828b0c6e1904255874b18762e3c576825d08fa269c3468c52932718dc200840d036a264c22d847d08ea2b7c07091289327195c200840b051618dc32084ab0e961d1c5be8ae104ba0b844c989950cb2265a890c34b0e961d1c8908c350ce609bc5be9127223e30ea890c34b0e961d1c22d846d0ce244ac8978ae908ee309400d9120a25f015c009826d0402026c896c0f5000d44ae5c4912718ba447e17082c8a233257c2c08c372232447a894c0190a52045a88fcb5b069616043a587470ce2316c88f816d08b6067423e8aeb00ae004404d51278e921d1c29586baa23f08f488f80e1000d447e008840b0802005c145495f869616043a5874708020fe41c2895f17d244643388c5b223e092c11b512580a602da88fd11f046d448e00a91218a5210aa88fc25b04ae2bac5c68013223b0bdc100511b80a6026a88ccc37130b11b422d495f88020fe41c2834b0b021d2c3a3895f0ce211b42c08984a2071b344ef49858696441422d8bda92bf03b44af910517b62f9c4c2845b17ae11f400d910f15a527663a4874705f21af24afd1052206257a4c7c74b0e8e27644c7498588222f6c5f38bd712f311d422d495fa20a101c205822708020a0c3a587470c8218dc5f38b7317ca1a344c2895f0cbe09744bc8ad3094a445e00a910ea22b014c06580b693b31d2c3a3865d0cbe27624c8c20b0411263e4c88659131d444e0728006a2230024887c053000d4436575910b84b608da884c25b08fa2692883c5550a152f86622910517c12c1e58f8293160d44161498238a2072f941078b72a20331141498bb4a1ff1354154864b0d31) (ReplayFast.packedGroup 6 0x1a9c2b285d70dc21fcc3a687c723b2196c4cc8bed10aa00b4459917101b6146420884a5095e01640478006a3b31d1c3a28a230e92288450786a701f644bc62e51c381c6001a897c7490e8e1aea509c059000d1ef63a2874b143e136415581df0e92288439d87bc941b1d1c3a28a230e96287c26c82ab03be1d24510873b0d4e15943dec6e10fea1d3c3ae80c48f03121401286978816101c116448581f61d143a48a210e96287c3a38a230c8218f420584070f0219244b884851562114c117865b0cb2266450281f50836278c36286a9156512163a2874b143e1d2451087810c9225c407d874714461cec89791c3008e011401f88b310aa07742b584d923b228142ed865923d6019c064875b0eba1d7c3b0874d0e9e1d443a987bd0ece1f743f784850296189c34b84b5141a10b4509854518bd47ae3a2874b143e1d1c511865901f618dc206840b08022ba4035806d11f226648ed81b523ba0a1a8ecc7450e96287c3a48a210f0219244b8804510aa011c45991c3225e03ec320863723b247b425751e980c6001a8ecc7450e96287c26c8749144215ac0ee80671437032449dc75d0e9e1d9c0a641bf82361d1c3a28a230e7618bc20683f90bba0e8c31381a707de06fc0ae81d512751e0607d87450e96287c3a38a230c8218dc8ec865b0cb2266450291e90f02286c2578067011a024442a88f903be0aac2ee83a303da1d6c3a6876f035147a63a2874b143e1d1c5118659140a196c4cc80fb0e92288431e840b080e100419983350662470c4b888b313c607d48b881010516036c8f3c081000d1e063a287491442283c3a38a230d4e1e0435d8ab28f031d143a48a21141e15943a38a230d4e1cec37087f90ea21e043fa874f0eba1d2c50f91d90cb2281432d899901f6102c200912f03da0a2c0f48c53043e1b140fa897083db019c046885503be07b28ecc0fb189d470e199833512e2011c459512f85520aac4b8804510a9286e07d87450e96287c3a38a2308361ed65028659189d07b626c80c881f71d143a48a210e961d1c31e86370ce207b407d85650ad215ac5078a011166106c29d81050d7903ee0f6874b0e8e19c407d86570e8a1d245108a230e7618f431b862f225e1a9435386a9141e278c29d810502161044247841b116623e450081dd0bba0e8c3da874d0ede20040d2871702ba170c50d859d185b167c61647b58e8a1d2c50f84d50f6a1102897c0fb0cae1d143a48a210e96287c3a38a230e761904206840b225e23e40ed85dd0746308438c83e906660cd4400880912e222cc3a687530fce1dcc34d81a909aa13640338a0110aa011c06c512f8e961d1c338867301f6195c3a287491442287c39d912f0dc21fcc3fa87fb0e9a1d3c3a988010fd21da48e188b303ba05340128bed10aa474e15584d90d35470e3a3874514461cec07f80fd141e278c2eb9197873a1c62897c335066222cc07e89e298430e8c2ee86e10e322e563f98b8f900620020f6c7450e9228840f68971066613c43a380fb14461cec5ca8b8e97db1904206840b011a03625cac6a70aca175c3708517232e1fca5c7c74b0e8e19c423680fb0e8a283c29482e5883230820f6c74b0e8e19cc12580fb0e92082c17286bd05b207b2172c7450e96082c3a38673049603ec17289f993c607b60fa81ed17090b963a2874914421d1c07d8a230d52314a07dc7450e9228843a58a1f0e8e19244b891e70e8a1d2c50f8749144219244b8840b080e08b417287450e9228843a38a230e96287c3248971080e19cc8bf89e30d5203ec3238a01007e011c5c7912f178647648e18bed13f12e3e3a2874914421d1c51189e30d520384087800700fa474c5c742e581f61d143a58a1f0e9228843238a010c9225c407682d705a61d2c3a3840b080e19cc33881f5045e00fc003823d01022e5207dc7450e96287c3a48a210c8e280432489710cae1d1c511873b0816101c8f491eb058219cc33880fb0836283c35385d723da08bc0f481f513c60e7419882e50e3247be3cb87f7100947b63a2874914421d2c50f8647089a280207dc7450e96287c3a48a210c8e280432489710e8e288c320863d0c6e100429d8453141e00fc02386a701be044407d919a8ed71d543b551eba3d21d143a58a1f0e9228843238a010c9225c432b874714461cec20386730ce245fc4f186a9073a47ac208841b141e15942eb8719100a1d3c3e48518a3d71d143a48a210e96287c3238a010c9225c4320863d0c6e14ec229803f008e046408a809123b547a63a2874b143e1d24510864912e21d1c8f3c6730e921d1c20584070d7a07d411351e586061af28f1c16323c31bcc5b34c158bba06a25f6cc7917da0d7460a4b8997ce2ba412a8b88a3bf1d2c3a38672a3b718dc206840123bd474e3a28637081a10048e991db11f2477e06e81b4a3b71d14317840d07f2476c4fc80dd16be057c49d80db03a9476e06e80df23aa2f0a8e9d1d322552e3e5f68aed0e8a102c20091db171d4776030800681f71d140d591bf01f622cc3a28641081a102c203800b002e2acc06c8855005a08944b851db850209544cc51d99786474c8e091d4a3af03ac00351d588020fe41628388a3a7005c5e187450816101c5c7800b156608941068970a3a30e0407482d6a39f2f9c62d8293177d473602d819aa3970e040c851c98356471e0e48192a38b)) (q (ReplayFast.packedGroup 6 0x102c172803f0516019c3a38a630c5e10341fc800301ba036c5a98b1703aa25440dc916d121a02240778867009222dc49dc02d155d22ce01f82e50816101c11788b3237a100414580090fea001c49d80f11333032c025493b85ca46f4200840b007e0a2c0338407045e00944cc87490e8a29843a58a5d1166290c3238c53152615a400487f5000e1d1c531873b13ce1b141ce83310dc21fcc07b874d121a1dbc60a48b3a37a100420582e505161d1403380250e9229843a58a5d008a011c43388b703be0aac26c80c90ad60cd449d403f85ca46f43a2874914c21d1c531874b14ba18dc206840b080e10044d4865b189e191c3248a4312f608bc0128045007e219c3de890d11662e248ed91dd036922ce3a5874514ba219c26c91bd0e8e298c4d4865b152a0e84152873b00ce025c4cc80c900ae016402a875b11661d34400871285cb0b940098a0f03fa295452d89d905ca09b416c87490e8a29843a58a5d141e25ec324874714c610041fc8c090d76143451587050e06278c1c285bd188528ae6048be50e8a10041fc8c59070e0d745154a5b85ca09b412587490e8a29843a58a5d141e25ec32491bd0e8e298c52d8be5189e1c3c62c87470e8a30863828bed869608da52dc7490e8a29843a58a5d141e25ec3248c5294ab283c172801303fd283e17280130e8a1d24530874714c6283c35486a713ce29540fa810b223528860768006941f0b94009806703d21d243a28a610e8e298c507886700a62884486809b0bba0e8c0fa89e70662288e0ed918294430b9400991bd0e8a1d1c531874b14ba02244d4865b14da3172507d1bd0e8a1d1c531874b14ba283c0fa89a90cb60c0c62e4a0f8e961d1452e84d90556077c172806703d21d24530874714c6279c1ce833105d21e543a6875b01890b960f487490e8a29843a58a5d05ca191c3248a4312f628144338a0f03be28840fa89e70e921d1453083310e8e298c1ce874b14ba19244bd864714860ba43ca874d0eca1a5c0128047116e15ac0a64a21941e1d143a58a5d237a1d1c53189a90cb6317450fc303228d283e3a2874914c21d2c52e82e50c8e290c324897b140a219c8de874714c61aa435389e714aa07d40fb89a90f7a042c4864a058c821034205804501b128065df89f986420c4407d42e5880246f420587450e9629743a38a63189e196c4d482870e9229841728c530d521c3c62c87470e8a1c141a5837f05923022172c7450e8e298c3a489d918121af435d82d90a1a278c621852705c9278e3a38745059213dc1a586f30e0a31624ccc7490e8a29843a38a630d521a9c4f38a550216041448688b703b617741d181a90ad60cd40a688f98ede200c3b247eb8ea21faa459c6ed0e8a1d1c53186370c5e10041fc838b0b8e215651586f314b51fd620584010516015c14147bd833a092c32d8069013a2ba23dac74b0e8e19cc62f8317177d1e063f687b8890b1fa43a787b7088907b60048006837f102c2038227045a003400340fb8e961d243a387450e76288c50f8a21090a280426a85690c8e1ef445981dd066a07b44cc82a50cb61a6c3f4874f0ece053407d80670e8a1ef4459848514021904206840b004a00bc06c885481f71d143a58a1f090a280426a87491442191c3a38a2303da266432d873b054a1a6c3f587510fba1eac3f4874f0ece1f9c3a6876f13f203ec62e86a913c61ef4459833503ba1e042b4810b029206fc47c41ed8e8a1d2c50f874914421214500864701f61d1c51181ed0f69111e02b800683db1d143a48a210f7a22cc19a81dd090a28042b4874b143e1354507844700ce024404688f910aa0aac0f6875b0eba1d7c3a6874f0ea21dbc3b387ab0fba06fc0a54447941e1d143a48a210e8e288c3fa86a913c61ef445983350e96287c2428a010c8e15a426a80fb0c8218dc2058401095e0a2c20881e903ea111c4b887bb0552087c3c1c7550f051fd63a2874914421ef4459833513f21d2c50f84851402191c2b484d501f61d1c511873b0c8218dc62e86e10cb21fe450287510f72283c22387f5082212ba507c7450f7a22cc2428a01004a00bc5f688548f7b1e043a2874b143e1d2451084851402191c2b480fb0e8e288c39d840b0802283c610810501fe278c47c839d06621b843de87f305161d340f491b898431e043a2874914421d1c51186a9020a278a507c7450e96287c3a48a21090a280432380fb0e8e288c4cc865b189d1fd603387450e96287c3a48a21090a2804323856909aa1cec19a86e10fea1d3c3de81dd0eba23e40448855055603223dec0670e8a1d2c50f87491442121450086470ad21d1c511873b18421ef432c8855011a28124fcc6a50e8a1d2c50f87491442121450086470ad203ec3a38a230c8218dc627865b0cb226645028a0f095e019c04688550f7a0ccc19889f912e1283e29c8781890a1e04506c01908511e063a3874514461d245108a0f0d4e1d2c50f84851402191c07d86410c6e101c3c08a05094a12bc02c8067225e317432d8999011a023c42a8a0d06660cc44b889e322c245fa3c0c65908263092242c0fb0e8a1d2c50f874714461e045028659090a00943a48a210816101c6278649045a25c23c0c485004a190431e917d0f01476600880068f031d143a58a1f0e9228843c089710c920ccc242802501f61d1c511873b0c8218f431b8407141e) (q (ReplayFast.packedGroup 6 0x8fc538863d22f90f7e3a58745025a1d3411f8a7110021dbc3a38a8b0746177439d87150e32195c37687450e961904205840d01860364436874715160e8c2ee81db0c6e18bc55881a500d6057401f84af0a7214a42e28c470b3a29fa11fc7450e961904205840d0186036443688010f8e1dbc3a38a8b074617740ed874915121cec31b86a70aca1c6432b8ab10a3201ac20884af007d07063a2874b0e8e2a2c1d185dd03b606a2096c7450e96076c3a48a890eca04b445f856b066a0522096c7450e9604b44f687490e8e070409881050d762c8a0e0c0c30e8a1d2c320840d08160704436814f01b107063a287490e962a242cb8a770ef2076c0e083df065a03ec099895b0bfe071a0e0c7f30e8a1d2c09689ed0e922a242cb8a770ac2186c3d387790e8e2a2c1d181db0e7610041fc83ef01e204c408086df0d9603ec099895b000e17fc1e283bd13b628f4166823f070a05740e0461b8e961d1415382a3130e26c40a78a5a8b2f1d143a5812d13da1e9c3a38a8b0746076c061874915121cec320840d081604d409b895b01f60cb41e183ef029e036443682a70546261c52d89b0825b1de43b287470e8a1d2c54581db0e922a2435491dd117e04b430d85610aca29dc53880f30b2e04d409b895b01f60f0c0e3459781862c8c08180330a72165a096c7450e921d2c54483310e8e2a2c354873b0fe61b843b291dd117e1f6451187470e8a1d2c545874915121aa416c80c30816101c20083f9025a4614591800b0d8a00cc29c80f30b2f446c003412d8e8a1d243a58a8906621d1c54586a905b20e8c2ee81db033a030c39d86410c6e18bc206840b080e053c06d80d910da01ac01f8abb1492283c26b822f0c4e07a400b9119000e0ba488d87970a521d3c3b88805034a1c540ae859702592aee320863d08a6006420d811694471d143a4874b15120cc43a38a8b0d520e8c2ee80c30816101c55d8a23029e07a454e822f042e261a8eec33103b615ac0a451b982c247828cbc15f147926563a487471329463e07181968f530fbc0a587a90ecf1fdc3b351838c5e10341fc80e501d207528bfc01122db03740034aa18f520fba112c35f1479030e061822500a644ea096c6ed0b8a29fa061c2250e8a1d2c09688bf0186014c003874b0e8a18bc206840707f2037406f81d5063e256c08f80fa952f101c20080df06090896096840b080e004c0048225238a243250dc6f314fd030e54b87450e921d2c544812d117e0cd42b581dd00ce102c2038a1b004a0024065814b10da01243b3874f044e1d7413680c3054626c250dcaa116021d2c3a2840b080e2c5c1168a1a952f2c043a5874514be2c1c4ed4a5f88160fe414e4a1b8422261a3cdc1dd14350c663b387f70eb904b654b812d228d04c63a387450e962a2c3a48a890d4e1aa4538810513d904b608d874b0e8a1d1c545874915121cec09680ef026204bc07280e312b6246c53b80fb0ac21b2c19683c316c6305c0af8a5f147a1b7c8ea87fd06321d543cd51478022443a54bc40b080e10041fc91850012019c0298007081a1d1c3a2874b15161d24544873b0c6e18bc1fc80dd01c203cc07880ef03aa29c44f686c51236256c2eb86a7073a2a5c5588b5f0ee605843a98a7f101244be2e286ed0e29446e320863700be129a62ec657095d1da63f08768984b017c0034c1581ba46fa5bcc13722e12ac61d181a8952b03842834a618d52465a521c75303ba1da40a64a0f8e961d1450786471485283e3a58745141e292252dc40b080e469249dc649127529563bb87d68ebf1d443af4777901e1dda0c4c189000d28ae00c842a806700cc8974a0186be0b2a4bdcb1b181a101c1fc832318be254618980fa8067279c01947f5a3de0b9a019ca0101f614ac01f874b0e8e18f431787f5006615644bd47f58e921d1c8f2403385ca00cc06d800b007e1d2c3a3867112a21fd44594a01880e0fe4190497b916e25ec33889509353053c06d814292f71d2c3a48745135122ce3a587470e8a22cc4bd8a8a93cf1d243a3913692a3303462f840707f2280234bc0d910d900ce352803f0e921d1c3a2873b0c8218f4205840708020fe422991bd006646144f380db0d2e28ac52d83030202041452a8659151a293448f895114e6191c0ed80670826463a52dc7490e8e1d14362810303fe295432c865d0fea26da52ac74b0e8e1d1454587f5116528ae320863d08a61d2c3a487451456313c5448a49148719344c340338816101c11686410c7a114c3a487470e8a24345158659151a2934460898b0c8e00ca515c6410c7a114c3a48745189e3094558843d141e292a4bbc43d12ed283e324897693cf1d243a380ff01fa1b124f1c7470e8a1d24546874b1516190431e8453149a191c0178aae935326a432c8a890d9629da4d4c7490e8e1d1454686cb14f125ee32e89b692a31d1c3a2874b15161904206840b080203641458871136e01b432e8ae891671d2c3a288b2921b1d2c3a48745151222fc4c38a490c9a00ce0198aae916f305c5bc8bc49167196432f89b081ef1d243a380f701ea1b12172c539225d02163aa8762807f0b948de87490e8a29843a58a5d0816100401f828b116625ec32488b7238a00240428a43155e00c443348b7916e0b948de803f0feb1fd400348b78e921d14530874b14ba22cc4bd864915260aa419991bd0802) (ReplayFast.packedGroup 6 0x449c2948aed185230ec2538477007d0436060812d02361d1c3a2874b15160e8c2ee874915121cec31b862f081a0fe43538565021a05740ea895b02c229fc2e385c30dda13c438a880501e71d3c079410d8e8a1d243a58a890aca1d1c54586a701820e8c2ee81db01861cec3208637034a1dc43b9874f0ea61f2440485190e321044253803f0066120c57640c181820374086451783b60cd411fc14d11f20692086c10d0182018c090c00b000d0436060874b0e8a145c53f85bf025a046c205840708020fe48c288bf021a456c8ae895b023e048407d410d8e961d14060815d047e0434538423f8e8a1d243a58a8908160fe42008407025a046c8c288bf066a15ac320840d01860364436874715160e8c2ee81db0c7a1a9c11f81a50e9a1dc43b2874f029a1f24017851914921044229410d8182018c003850d0e8a1d2c20583f90802101c096811b230a22fc320840d0186036443680c10a2e29fc2dd810d149200bc27b8aac821b1d243a3863d0c6e107c29d810d0d79145e2c080c100c60706260846a8243101c1fc831e81831154096811b01861d2c3a2862f081a0fe40ea895b018229fc0b085f91582048445f87450e921d2c54483350ad61d1c54583a30bba076c061873b0c82103420581a50ede1d343b287d9029a189c01280bf0d2d04863a2874b07f218bc096811b081a07544ad85f902c21d1c54583a30bba076c2008131034a2d7c3b687590f9e168c37686f3147a279c1c440c18e8e1d143a58a8b074617740ed80c30e76190431b80c1024222fc09881a516be1dcc019875310121c640e08c5c824304b43a2874b07f218bc08d840d03aa256c0908749151215ac06085810e8e2a2c1d185dd03b61e9c53886a7034a1dc43a784f901e71f2428b40c18e8a1d2c1fc862f025a046c20681d512b610040dd815f147a03cc3e38a710ac21bb41c580650182001a3e3c7450e961e9c45f810300be03cc00347a78e8a1d2c1fc862f025a046c20681d512b618f40908a770b2f13ec2ac40f38e8a1d2c1fc862f025a046c20681d512b6057c51e81bb0c7a100406f83890dda16e42b08a7101e622fc090855914ed15863a387450e962a2c1d185dd03b6030c3a48a890e761904206840b0d4e159438a8801100a20243a6874f0ea61d943ec87c90ee6189c28c8ab1090200fc22f8a69099a13244368a4901b228140218025130e22fc199814c81831d143a583f90c5e04b408d840d03aa256c0dd81b90ac229c43a287490e962a242b2812d02361d1c54583a30bba076c061873b0c821034205840708020fe400580d9230a08fc43688bf0e9a0cd43b287a70fb205341f780c10c4d15863a2874b07f218bc08d840d03aa256c3a487470c7a18dc081810d003222fc0908a7709f61af429d42258802102c140874b0e8e00fc33c88b3171107061d185dd0e7618dc31786a5132a44ba096c7470e8a1d2c54583a30bba076c061874915121cec2058401025a1d343b78801044a070432b8a610e321c5c4f686a50d4e2a5c538810d034a05742cb89b10502001c37687470e8a1d2c54586370c5e019411e85608b2f1d1c3a2874b15161774096874d044a1cec3a48a891002070432b8a6113da0e8c38c86a50d4e29c40868a970f8e092c2cb8006838304b43a6876f038221bc3a2874b018610042058225051626c431b86410f8e12ac206806904b609744368b7315f203640329159048e038c07291d516dd21be3a2874b018610042058225051626c431b86410f8e12ac096874d10021d1c54583a30bba1d24544873b081a29845748719171227b403486a500ca2a5c436915901b11f1e11280c30e961d142058401007e46f414589b111660f7e0378ae8844b1d1c3a5822507be19c22b0ca3d0b8e286a1efc74b0e8a1d1c545874915120e8c096874d1002177439d82250cae1c643538a7114c227b42b083df001a030c20d911b10dd08962b0812d0e9a1f1c3a387450e962a2c2ee80c30e922a243208637044a12bc208841b14e21a9c8c4479580ca001a112c7450e961d1c54587491512089435489ed07be04b43a68795007e00343b785dd03b6030c2058401156201bc07c89b122560a1a112c3df0ac204b43a68795007e0034400876f0e8e1d143a58a8b07461774061873b0816100438a871911660a1c112806b10da281402e890d90de07fa112c6ed0e8e1d143a58a8b074617740ed80c308020fe40d38aed02ba27641c4822515ad1e5601f88010e8e1d143a58a8b074617743a48a890e7629c435385650e321f1c3b785dd03b62ac424185188ac30f7c006812d0e9a20043e387470e8a1d2c54583a30bba030c3a48a890e76190431b8a490ad2158453886a70e32195c21484af007e104c28c461b895622cc01f45ff80b6470a2cbc7470e96030c320863700be19cc255456187be00340f4812d0e9a1e543b787470e8a1d2c54583a30bba076c3a48a8908020fe455881a502ba0cc44f6856110da165c17b80f9037e017404f8385232e256a2cbc105009d15863a58745017a01a42b089b086631aa419882e88ac300340fa804c87bf04b43a6876f0e8e1d143a58a8b0bba076c061874915121904206840b01b221b411f8a7107be1aa44f68ab100d226c40fa8561020a24322b0c0c30e8a1d2c320840b081a03644368747151617740ed812d0e9a1dbc558806b007e)))) (q (q (ReplayFast.packedGroup 6 0x1d1c3a2840107f2001c06e813181be0e1452087050eb1043611f87470e8a103431b840b0802298c8de8287136e04c4112806f001a043448f444198a20a4c5dd423f8e8e1d143a5840d0c82102c20080d910e208fc2208671050d11063a2874714c626dc0368130847f1904205840d01b203e431b83f9094e017c260829d016d08be32086370816100414384ab047d03e620887470e8a1d24546802f0e76103431b862f080203e452684d50c8e15a42208a930f6e1ee43fb87ed0fb61f2c1178679222e001c572805b00be2d4c0da8c31123e06843138595150a170c27885290a2a29ca33cc0df0cf108be007801b045d19e601787470e8a1d2454680f9149a191c33c8713125a00bc3a387450e922a3452686470e9a47545dd474d96a630243a3874514820d7c62c82c5177503e63a387450e922a34017840b080e113407c86490e9903e622687470e8a102c20380f90e9b08b44c5471398121d1c3a2840107f2016c02e871281f308bc00d87470e8a1d24546802f081a1904205820b03fe07f43a688c1127621c406c808d222e03e4215474d8e8e1d1420083f901920bdc02d805d18121c4e1c28b5317ca0d6c520422f8e8e1d143a48a8d005e102c2038401045e262c3248b850cf2006406f8007222e0174572828117ca09544db44478022111a33cc03318a62e143a38745080e10041828c0905c227ba230c49100b20252152c7630f621eea132c7ef03531f843b0410185561364062407b80aa475a019c03300f503c629c8a0c818317042e2846122d900ce01980c0819303c40808006806700cc3a38745081a18bc1fc801101020324093c00701c2037c06d80f783aa049a064c033010245fa03dc0330182004403387470e8a261c07b805700b201fc03d80c9136e29b413281a917ca095c5c242658352477c62741a98e8e1d143a48a8d006600bc32086370816101c324864713162934117844d23be1292064c6a5005e1d243a2873b0816101c0d4891d11da20dc15283a10cb6077c26c87131002201c3a687510eb61f9c3c480c923a60994012864903d208bc47141a980661a9401787490e8a1cec320863703b617741d181a912361dc432b865b0e9e12944da87c9082214e48c489aa81ef1a9406089870022019c3a387450e7618dc317840d08020fe400380f701c2037c06d81d523be25ec4db88ed0746076c2ee81a90ee61d4c40487150dda0e242e2867892f70fe4317840d03aa00bc3a3874512f6196c093c95d0e8e1d143a48a8d0c7a18bc20383f90ab20c8c53c80fb0d96049c593491b8bba2ac448d8718930f01548bf49758aaa0502098c74b0e8e04c401f495b801e1134213492d81ba452a48dc80912331f843b949078c8218f447cc453086923c6226804e917f0724193486f884212ba427c74b0e8e19cc42740c18e921d1c35d86bd01822b7a427cbc117761a345df45618ac22464483816511bd15862b0894b02c228e23e3c4c108cd1e9e01d80d88f2f0bec16a477d8842129a3b7c0e7220d1d663ac876f06be0d845e8476f97ea0d6c60c40c180be03023aac7550ef91d6659d8b6706ba2d0a33cc7470e8a26dc49689af2372268211fc74b0e8e00fc33c88b3047d1c4e3a38745123e1cec31b862f0e321c4c2e886ed0b8e2462199c64906661b7e8b4869a8d2f1134026461b805e1d243a28a3f0c9225d22b0c16302be256205fc40b080202fa28bc7450a2e23c22a2c361046d145e3a3874513c227548f189c685cb058c5b3423f8e8a102c2008ae9050e08fc41b806f109d08fe035806d11d9030e5dd8c5506223022060c6410c6e00cc17284a6805f1d2c3a28637081a1004061802f1236476c0da80c103eb002c8df412d889a012a060c0c10e8a1d2c320840b081a030c06c8637080200bc48d81b500b604b400c84a7098211ac0bb80b4825b1d143a5840d018618dc200802f123604360da805b23b6001a060c7450e961904205840d0186036443680c1237a18dc0618401081a1d143a5802f123606d402d91db0816452c14540c1807e030c3a587470e8a26c433c88b313b900be06187470e8a1d2c545874915121904206840b080e10041fc812d0236043406c918510da22fc017803f00d62a74016898700662bb435489ed018204c633c88b315d10306205840103ea02fe8de828a805f1d143a4874b1512102c1fc8401080e04b408d810d230a22fc19a856b0c82103406180d910da03043a38a8b0746177405f86a714e215848d78a49005e08fa05fc0bf0c82030c0608637094e00643a2874b08160fe42008407025a046c0869185117e103406c886d033a2acc576802f005a01a45248987136246bc52d8118817f190406180c10c6e129c25586570e8a1d243a58a8908160fe42008407025a046c0869185117e0cd42b5840d01b221b43a38a8b074617740ed873b0c7a18bc35289950e3220043a687d90fe61b7c2ac8a770a8615145718aad017e189a086c7470e8a1d2c54583a30bba1d245448025021a29c42b08131117e15ac28b4331969211f4560423f83b608fa098c56101821d1c3a2874b15160e8c2ee81db01861d24544873b0c8218dc2058401026204144f681a50ee21dcc3a787530f2e2024198871903d2195c145861a8ac30304096811b01861d2c3a286410c6e18bc20683f902ba07544ad816114fe170c3d388bf0262) (q (ReplayFast.packedGroup 6 0xb923b0c74b0e8e116411b865f0cba28ea3adcbbf18be0c4460647518e8e03ec4f886ef13ed1d3e37a86f300651cee01f840707f203a416b88bf0335145e1258c4f04b6095c5728b85045f004c0fe40ad8c6e18bc205840107f20e2c2e3822f015a2fd45f4829d0eb62fc2056c6370c5e171c20083f907161d1c0568c4116920d8452f8517015d02b63a587470e9e1cec31b862f0b8e10041fc838b0e96102c14e80af015a1ca462f8c5516c61a341b087508eb71ca4057473b8e961d1c39d8c650e9f19cc12582348e7731cc20083f907161d2c205873b18b20a7434689c28e7731cc5b386370c5e171c3a58749081a102c1fc8c59053a31f434689d3005e275c0b286c70d9224d44e689bd027a0752198c361047108be1178bf517b62cec2cf8be90ec61172117c28d08020fe41c5874b0e8e0cc411786710ce611b48cd8770866330dc1498bac845f18dc31785c708020fe41c5874b0e7608bc198874f0526213c59a87518b3e28ca3a7c74b0e8e316c3b0899d1466196c51b474d802a109a39dc24b045e08dc198c75b06c20a4c59a422f98e60a4c5e540af8e8a00cc4ea86f3138d02b63a38c730eb6145a01fc05d0e761d2c3a38745081a18dc317840107f200fc057805300b6017c05681b515c22d245d682c50716171c62083310ac20d843398c3504b608ba198c05f00ba092c02d803f015e2d2439d8545188108be3db86ef133d02be258805d0e7600043a587470c8218dc22a805300b6028c05680af085e0cc433984ab045e109c1628ba9159e2efc427847704b6269a198c05d0e961d1c2058401050e0b96338846d08b108be22a8637080210340da822f0c8212ac3a587470c5e0fe41c585c70e9a0b943a7833110ae23ec51387bd14510cc622a83310b3e1dca3a7c74b0e8e1ee2172c74d0c82115431b84ab0e8e08cc17289cb0de21f2a3a6c4550c6e18bc2e387470e9a0cc43b9859f0f6d1d3622a86370c5e171c32084ab0fde1f2a172c45506620d843b9403f80ba1cec3a587470e8a00fc029805f15c21d343398c3504b60b923a6c05d0e761d1c3a2824b05cb308402f8c3700b618dc200840d00a606d402e873b08160fe41c5829d169231041b086370c5e171c17287291879145e4e086ef13890b963a2802f0a2e19fc517403f8e8e1d143a8805300b600fc16287050e060d2c2c082e508b50f7e575825b18b50b9631b8401081a06d402e840b07f20a743a587470ce60b9402e873b046e1d341ef845d131e19ec574806f11dd0f7e3a586810cfa299c488865f07bd1d363a587470ce622cc5df42e595d611f462d403f8c6e1004206805300b606d43a587470ce6190422a84ab00ba1cec000862f07f20e2c2e38801007e20dc3b0874d05ca1a0405080ab0f751d363a587470ce6190422a8637095600fc3a6874e906f00fc3a58a57144a293c33d875a9003115431b862f0b8e100420681b50e961d143b9833106c2167c5168a3311fe28e44ce867b00de2baa3ddc4550c6e100420681b5045e190425587470c5e0fe41c585c70f761f2c3f788010dde1bd451448018e961d1c52b890914b21ef443147ef93361bd44d247cb88aa18dc31785c70c8212ac5788b6718ca442412d899b02ca24a23ddc4550c6e18bc2e38401081a06d432084ab0e961d1c3b9823506620d842cf87b9946623fc51b87bd10b50cc61988b568f6f267437889ac8ee72bc423e8c648ea3014c125805d0e761d1c3a28c2100ba092c39d87510c6e016c200805d07f20e2c20681b50e961d1c20582870ce211b43b8c4550c6e18bc2e3845b08b21d84172c2e50ec71a0433f802e85cb1d2c28b867b138623bc37a82e48ec32d6c2cf8c728eb72d6c1b08c728ea30a3411a474f95e21d2c3a386410c6e19cc2558c6508fa1d423a6c6ef14a51cee5ce863708021034029805b036a2cec3a587470e9a2f9c338874f091e2f6c5f4862f08160fe4162829d17ea0e2c2e3859f0e76016c3a2802f0a2e158433f80ad14c91d662cf845a8e9b014c3a7800100be1d323a9c42f084d1d365f4840b0802195c1438ad30c8218dc5ed84ab08fa109c3a6842f0ea300fc3a587470ea229423a6c74d17c91d4633d89a30cb6294a3a7c05317ae190431b840b080e10041fc8ad300be2f6c2538477007e2fa48bc8bf10e522fd402d82c48e9b1d2c3a3867117ce00fc20583f917d21a34340829d13911cee3948bf08e27182439c4699937e440c4e7467982ae04522ebc3b70e45165627185e10c8915963a186988a2b1ae42f4872085d7103c1758280853f03b4285423f87461c5a08cc7770ffd044e08c800302250896314862d0955061e0ec84c702b7189c52a81c682631d042b28626824f076c1ca8163034904360c3800681f303e442882a110d903e6155829f13b503de39f85d70d5a1c62064c0e10a561422019c033021a01743a38745081a18bc1fc800b000e036c07080df01ba03da019c6410c7a03e422981270e8a1d1c086805d00661d24546802f149a191c09888c10192036c4f78007020629cc3558c52824f1d143a386410816103409380d910e203e431e840702b6278c46041318e8a1d1c320840b081a049c06c887101f2278a093c10d00ba1d1c3a2840d0c5e0fe4008917f024d0436086801100a61d1c3a2840107f245fc0988006821b08fc00586370c8203e408684a700be) (ReplayFast.packedGroup 6 0x10cc23580ad081631545b18c3d164e186c057859f04761e9c34687b488171ca407d876117760c5c58b41f78816101c0fb822683f3101c1fc8327007e2f046368c51163e06fc05fc317015d00ce01f81c1015a1cec060803f0e92102c203840107f200cc5e58c5918fa2d9c6268c41037e166c00387510e9e23bc05f82cd048e07e45c9820f12fe1afc47640bf8e921d1c35e8c790db227a48a48a80806702b439d80c1007e1d243a38935006631545e28c4b187a06fc3a888c118ea02fc1a586f1116e26043248a809183276446040bf8e961d1c436913518bd00ce48f8729018202b401f8935037e00cc3a88c4280671ca401f87450c8218dc0df80070ea2260c5dd893b00660b3412381f9170a08345578009001e129c05f40338e8a00cc3a487470d7a27ac8a48c5292771ca416b834b0df924d649a8c2d169d24d62ce85991691247e060803f18e62f0461b8c450b32247c003473b86fa1cea48fcc4518a2247c4ec8be11719247e6228c5118da1d2431e863718d6006436c853b184e144c53748ef8e961d2450b8a150c9225aa3a8c7490e8a00bc541864913051d3e3a587490d9a1b2453a8a7b12fe10c43258a468183037c3a787510982038401f875108ce000c31b862f018123b636c8c788ea318dc31785c701d617023a7c03f03820fe42038321080223b407580e707120b943a7891f17951d3e3a8874f122123b647683f9080e0c8447780e305ca03ec48e8bcb0e522f1248ec3f9080e0c84172891d123f0084594491d81f61ca43ad48ef91da1d1420083f9071223bc5e58ba1166a2f145da835f0e52167451c48ef88020fe41c488ed080e0c843a5874911de316463e8b67189a310460c859b062203ec50b8a150cf6191c504842f13f523be1fc8407064223bc48880db05c924463a380fb0ea21bc450c48ef8e9e1d44477831116c6167c61e48ef9802301a476c3f9080e0c842008c73178231b46098c370622238c62280eb07122d6c1af875091c703ec3a48599142e1b1c27c48c197c22e4245bc74b0e8e00bc53e86f1146522ce3a587470ce61ed458d486f8b0213e2436c70f0df5214611d86729003190431b886e8fdf1ca437e47cb86960b2a3b1c011081a190420587628f4f1d2c3a48a4514f619344be4441979631640578c19061e2ca2056c0ad08821d143a387030e0a00fc205840708020fe48bc82c50702062c0c68bcf053a2f940df8bf1064202ec188842f015d1dc612a823688831d143a380ad0e061c1401f840d0c8218dc317840b07f20a7422083810ee2170c2608467017602dc8c18007010e002c06c47718e8a1d1c3828381058a1c0c2c085b901da2eb48ab861b807e001c20686410c7a18bc1fc80bb016e07542aa8507086a00ec20f84528883102c1fc829d007e101c2008321070a062c0c680bb037e10bc21987bd05ca02bc220861b18a90b961728b01116e0c4c5d043df87be1d863a48745005e283c3b0864b149502b63d380ad007e1034320863d0c5e102c1fc829d098211ac2338517017602dc2dd915d0ab21dc234cc69918a91ef607181c9028d1e9e20583f9053a02b43bec03f081a190431b862f08160fe4260846b08ce02dc05d85c503aa45742aa8771800e10d404387a68ec700dc06c40af8e961d240578a1d13fa19244ff42e5916e0c4418b8b0a815f1d2c3a4896d12de191c4b340ad815a02bc5fa8be9007e1d2c3a386410c6e102c2008bf10e5200bc5f2868d17ce19c433982e501d2001c04784a700360a02172cbf108160fe4203840122f227e45e740af815a0b9461b8bad0526102c1fc829d188200fc3a48745187a1ca401789df186202bc32480e9037e258a3b0c7490e8a283c4c446cb861e0b2a344c7290d11186e3a487450c351a666288b1718121ca44a842e585ca02b230dc6990c361b2436389ba8c371d143a4869901f61b2c4e84517839202ea172c40b07f20a743e582e50a2e186c3b080af88160fe414e803f0e921d1431b862f080e10041c383210ec61ca401789df015e19242e0896301d606fa3b1cbc118260c441ae89b88c37102c1fc829d0f960b9428b8c6d0c361d863b087bc8eb70084593461b8e961d14203840107f20e1c1908c1706ba271c4e189b90cf61a343b8875a8a2f00fc3a587470e8a190431b8c5518a21ca41ef80e9037e001c3b080af13aa0d2c2cc8517188619c43398509011e1df21efc40707f20c8406180fa85cb102c1fc829d0f961d2c3a384411002186c1ef87630e5200bc34682e5239d0f7e01f80e9000e102c1fc829d0e961d1c3b0873b069608dc1258673239e0f7c12b801317191d8607485810fdd186e400844108160fe414e87cb007e18dc317840708020e1c190861b037e03ac07185c1220216644288bc117421d8c1ae876090a32c1c41bc54309f1186e41b8bc117421ca41ae861a906f1d2c3a4829318260c441ae89f313ea19244b2480198da0a4c5e247cb98e62f2c14988010f7a31645e5803f0f9606fc01080e31651200662c8bcb052600fc31b862f0b02170407581bf0f961fbe8ab803f0176062c3b947cb98fa2f2c3a58749080e0fe460c8321062226fc4de864912c11ef639d87bb869608e23b9c03f080e0fe416a82d7064e07243b980068f731b3437e4773820e064228bc517046d1d863b8840707f21cec19087510ec21d6a3b8c74b0e8e))) (q (ReplayFast.packedGroup 6 0x3b9a400cb9f23a22cba3fbc39106c61e7435f821303dd1fb67e891d11dc51f8e1a583070a863f5472a87e181ca0b5a3ebc7d71fa11f7612b8401046e0d2c3ad8257046e0d2c2a18e550fa23f523edc59b08b91f6616c81f28faf150c72887d181ca07cc3e7c2d905a91f262cd84f8880340442008257046e0b0c0f9403f81b600fa199c2a906650bae1d682ea82fb076c0be47c5877e46ea3e1c1db12351f0619c91b4815b018c0564679801619e23dfc00f11e11a5e0078696847f1cfc11f47b18e822982370c7410dc1069e0ed81a6834b076c0d241a383b6068a397c73d0e5d1cc639e8730818b077c062469b8e861a6a0a6c1dd029905260ee8148829707740a547158e7e1c5238cc73f0e311c5e39f87168eeb1ec43ba47b98fc21f0a3bdc7e10ef51ed63f687c08f1f1fb43c747898fda1e223d9c7f70f911ebe40187d08f3f200c3cf4023901e008a3d6c80f0f9d189e3f186268f571f7431347a78fb6189a3abc7d90c4d1d1e3eb862687df1eb41f747458f560fba011c7570045070e0ec81c2838b07640e240c783be031a0e3c1d9038d1c4e3a287128a2b1d1c28a47498e9246422ebc7470bad118600a84608f4b006c21440f7873a03da080c1df0201049e2e981268f1b078c8ce477f89c646ba3a5c01322c503660f380d8836b078c0da41d583c20752350c74b0d411a7e3a5869e8d3b1d2c34e477d8e8643fa392c7470e491ce63a287388dd71d2437546e98e921ba2373c7490dcd1b963a486e48e6f1d1439b47358e8a1cd2399c7450e651c8e3a387228e431d1c39041bf80ae06fa3b9c3b323351d8e032846a8ec31fdc3bf474f8e1a1c22200c2c705c20b1c16c82cb06b60d2c7739019080213d4369850d0dae1b02200c5431caa10042c084408e770fbc31391a10f5d190629c8a2a880f1d3c20390811ef20fe484144078622101c39d8f96880f3e5c320840721a51d6e36a84f90e4e1604385474f826242643a78f7f0ea3095c11a474f9efe101e12b84068d7f1e941f7413182623eb418886bf0e77082411a81eb058d1afe32090f88d330fbc3d887ae8c83083c4cb823303dd10860108e3c8263103421081311f4518f60e480b48a2f008471c4131881a265c1a5835b0a2e007c01081310b023b442208e3e8c6f1b54393870a8263096c12584f909ee116c22e85410a7e11b4238847908ea197425c87c10f7e1fb440787dd0f66110c327813115862a8c5ba80150c5f014c06580968a2f265c1ad834b081a08d41468ed10a2e1604220861b804238fa28bc4f908ba150c25882c51c7d110607181c9239910862068faa883f0054104801f0416337c0658696881b095c205c235080f080c0f7440188b613e422e8401098e150425c915f0f89100622d84f909ee11e423a853f0a310fe610783df84ae07ba172c2cb0f7213e2162c05b0a2d07e6407878c83ef160422e41bf84e6091a07dc05d0175030e004918e8183002c88940bf8922119a057c6d90da502b62dd846a807f001c081814080670df416b402f815a1d1c3a2802f0e0a0dfc1c182c517420d2c3a4874705960b2417282d90d7a2f0c88f8b6f01b64482017c03f0c6e18bc20383f9018200bc19081bf000e00cc05f85070a16030c21a80af09821ef42e340af87f2101c19080ae818710bc20f861a817f0fe4203832108621554057c2e5088202bc34c4033807e001c0df83f9080e0c8431b862f0066130423584670b8a030c05f8bc50eb6072407d40bf87f2101c190874b017e1ca45e58c5918320c440578a0b08621b1c5038a10817f0fe420383211782304c6288311015e10c420e861a806700fc00381bf07f2101c1908033017e31b45e2891d0f7a072421980fb816a1d8c09f40bf8066030c31b862f0b820fe42038321017e2f2c6398c5918320c4448e80af08621ef205fc729017d030e1fc840706420f7c07d84310f7a0b9205fcbc11826311461b831111c500ce31b862f0b821d2420083f9071200cc63e8c55182e2d8c49a88b706be28d43248972806710041fc83890c6e18bc2e08407064200cc5e58c5916ce31346208c190b360c44477403387f2101c19089351222030c3a78750805f0304056803f0c8218f431b862f080e0fe401981f7017e171c0fc802f179606fc260877d000e119c210803f000e31643a58747081a190431b862f07f20b5c169823b0ce6102c0ea8b29016a0c5c04380af083a12ba0fcc0330c6e18bc05680c1017e171c0fc81f7007e190431e840707f22f140df84c10efa001c23386bf08430c9c2aa8507086a108400584528d7f00fc0038c550e961d1c206862f07f20b5c169823b0ce62ad462f840b0d1a0754593896d124602d408f8763115900be0fc80330c6e18bc05680c1017e171c0fb8729017e00fc20383f909821df40038467005e0c9c2aa85070842186e0058906805f00bc16b82d301f608ec427840b062e22cc3468b1683f302b4060803303ee00fc31b862f080e0fe400380bf0b8e13043be846708da07e419385550a0e10d42108437082a309a0fcc03f000e02b43a5874705ae0b4c11d8673081607e421891c51002141a205c5550286041428341f78c6e18bc2e280bf86fa1dca019c0c1015a00fc20383f90e7600cc28584310aaa001c19382d705a607dc2058bcb18b231f405f8b288817142c218855503f2101c1fc8327007e) (q (ReplayFast.packedGroup 6 0x385471989f9862244f24c2c581130915e6562820b0422320c007804f009a109c214857901a6179c112864493ef0c5c89e49ed8696265a4f3c45b0b0214242868418893f03ac07380ed093e3b0230dc3130595127e7178f55080f0c4c89e43f987f204c44f3840708ea270c2588fa3082a10dc21a85550c35101e4f383f913da3e245c58b8d11da367c00a840713ee1d342148435093e126c28d85510c89101e258842f080d27de22689f5803e338a4f9c0211c6927be0108d5e93db04c47d149e787f23d824e7c0e10a4a14223f3c0e10a522a5428484250a9611244d343f98dda095c1fc847508b6199c3328415083207cc0f785cd073a1ab43f349bf8a7a142a48fc91f0a11269e2d385b10c891f5e88b89ce87f31f5c21889a713ce11b44df895b04ae1eac1fc8d5093d70d6c7e849e99ff6258c67949dd8e9a36b23ebc9a70fae279c236852913b9279e7f283f92179278e29389dd8a0e247e001842a8faf04c47ff83f921cd1e8e17f86c08f031c3433143158d1a194a185c313136d04c64ee81310f021e8c376891f052624743eb87c908b6116411a82390b02094412d8259069620443a1867b0daa0c4418a830b06c61e7435f8b2b0fda2b0a3ebc5430526116c11c85810b360d2c3eb49dd8f0204c43d1891f0fa211d45ba8b770a7e15042388f8493b3007c66c491f9f1211d44e184b108b616042cd8ed1123e186a3d1c7a30f0304c437689d91ec22da45b68f5708ea270c25a84b30f02116c71785830a8613d428785130f4e1f7c8cf880913ba1a3433d86d50d9e0c3437049dd8cca198412c871493b304c412b8443046a273412b847508fa36a411b834b22ce27643e48edd10de1fb24ecc4751746274429f868f88e23f82221c657080104c622187a30d1e04c248ec68d0d0a116c11c86610e4e16041a5891c93af14344e9c00f089a10a24e4c3350e751a3e34782930f9208e41a587d108b2116c2c088110d1a19ec36a83170fad204633086850e1a1c9c38347d79d9a110471d47d1852608d432e89c90d0d1b3636686848d1f0a4c11a825104b609642a0853f0fa21d0c346868f0cba36745c1845b083e160c4e547d18a7a1a1c34284b10d8e10d400f8437089a193c66f41318fa21e8c27887c90261101e22c846d08fa109c00a8d9e82633b4432b84550dda3eac203813101d2474445b83071b3e096c23e88c1046e1a5440847d18f4613c432b84550a8638fc20380e511da445c6cf47ab841a07ba3d1c4f10f461f2412b82350526195c22a840707f226ac79e47a384ae08dc1a58235052613c432b84550a86101c1fc87d11d59110e3d18f610f5610447ae8f6113a22db45b4868d0e5a1f5c1dd847104a2096422c845b0966160c22149d18b1a12d422e47d78db6193c2b184f48f572db45b484110a7e150c2a08e2f1eba1e04238c68d07761cb4128825908e11e0622c845b096216042cd891f1d8111c623c84708e5b0a54396868487771a3411b82350cc619941dd828f0bb60e5c238c47108871cec3d586dd0f02193c328821b08851e8e12b8235051a08dc1a589a708da23b43eb87c912b61e8c2d6874d139f36bc4b18c848b5b016c0178449089610bc05b80bb03ce073c0e686450e7216b438549cd88b219fc33249bf88da11f421380151b651f5e47689a708da095c11a82370776195c200828f12b61f5a4d3c257134d1f5e1a5825722ce150429f86ed08da11e423889cd12c62edc3eb81f303de0d344df49cda2ce33d45528c850d1a1d5c3a68663171e10dc1cb87150db2193a3d1cee312c632ea3bdc77b0f45272e18a830b0e75272622b84f8938711d422c47e78efa1c545c787e6937f0cbc39d49bd829e26ee005804e9373166c76e49b785c20b1a4dace4906b6385a4d7c7270e0926b61a5830705ad26ae3ec88ac934f26844d1c58108b5268611b866706961d3a4cfc01b132b166c4c9c45b09ee263e236850d0855262e23e8475130e379a408c3971021260e00d824b1306262610581fc930711b432e8427086e194a459c01b08da10ac213850d086e22ca4c0c6d90d6525fe386866692fb0724059436b86d60b524bdc47512df166c22d437b86e20dec207496b8afe04524b3c30104011fce3f98b8f0e29259624f842a92c7095c49d496185b21b024a8c2fb1159204636a86d30e7a0efc36e83630f3a1e7c35f88110c3a1cc249dc21703dd24d611b81f30f9f0d2c3e748b780aa264a200c4012021200e1ad89108803402420088031dce166c22d84f708da11f423a850d1b6622dc7f248f1874e0a1a477c51309e91a5634a82510cc9061e1e281869007057447788f11faa200c456830705f21b4c36c901891e323bc27a850d11e2395418982c70da60b6436b86d90d824062478c4f90b0213d428687e311e21164258891e9247053c088491f858a110414687ba923b1c34383491b8db61cea488c2c9046e241e16c824b040123c6236847d08ea26cc6d448ef8a8639543f18db311db096c23e88c1046e116c386834b0b021c22471c4750831230612d847d0ccd22de009842a91671b6435786590c9d10062008f60915b0e04427c0e905a9203e00d8200900310dc3fbc46d084d1fb602a80dd035606623f1c013231d1f7623a84148803404420086ed04ae1f741838235046e459c3f187c90fda20040f983c106561fda401cfd523a2) (ReplayFast.packedGroup 6 0xd348b388030dfe3ccc5a5868d1166193c33186dd12371c54476cb8f23551bfe16084f509ee115c34a89e88d63150c27a45ad813a006c1788235139a11b4213828d0b591a56346864f0d8e1a0a1ddc2f10776014c04e801b1006096c200869380b636121ddc2f100a6027400d88030822459c11a89cd08da11f4215850d00b6360c6c28abd13a213d429f83ba8803006c12589830402247416c823305910d4623a89e6861b007c69642f18802027453488ed05e2004c006801b192a28646f342f1813a100453488ed0cae0c3411b82390496080416c83510d26116422d85810d2a03b41788a150dfe142c5068377140d1a56258828d1bae299483b8a19222a347a349c475149a260c32f8a150d6243121a8c09d12220c3604e840114d223b432b834b13fe1bfc6078c111bae01ec786835106ae293434a845908b616042fa858b14be1c2c38489a1213e1c9c386824b0cc208043498a490a12140c073853d1cf61b54367830d1235293623a8a608dff03b450a832905ae29341838a050e4e1bfc4df86d494c311b483b88b30856149c84f49ff869602742008a6911da195c1ad8a6108b6160438489a10496080416c89ff1492142407580e7058e0c4c7134a6188ea29846f3807b1e3929a6534801311da380a534c8ed1c0601ec79e8803212e03b48874a6594ca039c0768e7b14cf00847ea4a658a1214342938981222e382a531c53d0a1a141a530c46d08fa22cc21585271c1601ec7a44a5f8db21c2c38487270e1a1b3c357853d0a1a140a52dc5bd01d6142a4c4c24b131128363818a0d0a1129666d48a19190928560768a1493ff273c4ff40cd819a08b252bc1d50175295600f8c9088870eb4156840e8803110c200809d046a08e4125825b069637ec0098fff03fa082c1048021060e0c4475187e12121294e38686b094a3004c0068df7191e28646f04a4d8e161c142f189fe8b1b2d3c5a6840e888710045268443013a005c11a825904b6094412581fd04020084105820906220c0c52884751386106420a845b0a26143c28884c90b1a319c63489ca94a3379c7459077149f014c8894a4d813a006c221899f004208d411c824b04b60d2c0fe820b148208241838a4d23a21f847134a4d9bae3c348c78e7a94971b6432a4a498d721c2251cc20b1471291e28986b4948b0c4416346b18db21ac2520c311041128fe236895a947b11f423a8dce947711f423a8da885e30bc41b54a3983fe0b641634a2f85721a8a516c2d903fd285617c8a149453467c3704a27803e3462511c01b1429287600d8df71d3e28740729116943b3ccc401908c943744546794a179bee463c74f4a0984964472200c28d0802439c50490b5138612c43ee843d1a8e44544768dfa941310047ff828d013a006c50b845b08b2160425888ed134228246fd49dd840207f406689dc942f11b44ad898b803e351a408d1950e611006146809d0cae10044c58811142e116c22c88ed0b3612c479e8f1d1b1244546658a19887a1f7250bc47d08ea379c78e801300a6001c3e489f90a86284683b80e51d15204632b8401013a20445084a1584020b541258bec9423006c4cf845b08b223b42c084b11b122684504d125222a033412581fd0402277619f822c93170a344ee898b00b60a3404e845b08b223b42c084b1134202ec11981cf039a1ce438581830702001c00989971bad277604e801b13ba16b44fdc7a50a1a27de22c84f5096227ae29e843493bb11b421385ad885e016c2d68007030602ea4dac2f905a52046236895b133e1f5e00f8cca8af3067403b455b8a1a127e2c084f6887f0374773441f81ba3ba21fcc47d08ea36a40fbc013221d04c612d8074819f03b416b409d826207dc1fc80cf013a116422d8581083e08e448e834b102219ec7ae85790a1614f42aa86d5060e0c5c18882d71c65107e22d85810526127c5088f56813b033c1fc813103ee11d47ab89f7052608d432e8687096a3e1423a8b7516ee11f423886db0c9e10fc04e8cd8819f0fe40fb80cf047208d41a5825b0ab624747ae8d9d083e0c1c18b83111c761f847be455b87f2033c11a825b026207dc32e86870d0a12d439e87d70ab615e607580e701da00844fd455b83ee445c6ce81f70cae04c488b8ac715862b1420883f908aa11c42ad86db136a19442248578936b282c2908a088faf04c40fb849f0fad033e1fc813103ee0a341498b6f16d6127c3eb845908b62734258858104b614246c885210a3644940678a088faf11f488b8d90826307dc0988f5b07f20a4c0fb8131136a3e0c23a87d6936b07dc09883f9052608d412d8d9b00a6092c00a801f19ba032c04b846d0faf24747cf41f787f21f5c12b8235139a11d423e8293051a08dc1a58da91fc2095c34689630cc633bc3869115096207dc38447d793ba0fe412b8235139a11b414982370fae03ac07380ed12b626d400e8cbb06b633b24f4c9eb1dc51f5e12b8235139a11f4236829312b61f5a4eec3f904ae08d44e6847502620a4c7ef83f904ae08d44e6847d08da0a4c09889e9089a2772508c509141f14344714a0d8bd21c9204ed1111b2d026604e80010131282e28485070a96269a504c9a70c8a15442854a078c1e1ce2502c7090e0a0f5c38949ff87621c924fec33d0dd10ca607682d4864b0ca41f9832493ef03ac07380ed1d8e38d44fb8f7693f7))))) (q (q (q (ReplayFast.packedGroup 6 0x4c136822f16d62e0c1004b938b3211725c8c061048d2e362cc84f6970b091c12281fd04022dcc1d28b8497070e945c14b8b87061c225c4ca7d048a2e161e68b83855e0e3a5b9c201067e07f25b7c00d044607fa5b6c43d08292dae1368013045e0cfc1004b6789d21a825b1c5e7081d2d7e02e8246895b019423344a9895a18d42544b5b8c261ce25abc56f0b292d4e2538674969f09c41b7c36f048d2d362f084a696971234225840e96930ce415a83a7071d2d0e1e58248967707840f1837d03212cd600b81e303ca037c8b94b29870e0642593c01902212c8e00d83b10cd214542154b1f89be0acc3504b1b8cee19cc27286a08c1b15b4306840e962f16e42344b0b879e182c0c581d4960f03641588b7c8f0b15c437545978ada165a195c3b9065646aa0d3c5dd171e45ac3c28717034e0d841314b018c1e0f5c39b4af9891e119a578c3b50cde1c8a576c56f0afa050a0d8c1b115d700440874ae989421d32572c057048a0f3412344438bc2179c284402f805e110a3f3c02f0fcd282e0178a0a934f00bc4d3437b805e0dea2cac02f0b290bae01782ea95c700bc8d34645805e46da207c02f0c890e3e017840e871b0e341f8838e933300240aa89988d3b1a8434e82b315c309a412249c78526271a56bc50d09ed2a96552895695a7092c37f490582c224124e2c9c5138e1bbc4e04acf86ba0b224c4c65313121992563c58103812b161679176958324244a7815f144924ae07585bd03252496462892b02c6249255dc4fb0b852ad6494811d115d2ace1c182468ff31fac3fc4ab1803607f2557c2370cbe1bea556c30f058d18f602d863c954b28dc0af8916954703848b2462f80ae025a222c0090c5d0a961528444953b166c27b4a9780aa06ac04d4a9381b64762545c64b03dd2a260089160950b00440d580dd022d2a0616a824b0fb129fe02f80ba92971bbc4a54a7d80ca091a53dc065049102fe02c80be845f09b41174a7986261b4a53bc019084d29d639486ce94e70d7411c4a7184e6129a537c513082d29b618382d905a528b61058a2c94d3082c0264a65807602d2530c4c1140d297e12581ee94b309cc02b824494a304e40ea4a4d971e1d5a524c05b0322020c0594a238a1a105a50ec35d0595286e2cc84f8942f1b6439486d0942b01841c18248941b0df4124418f831e001a503c059092e119a4ffc25503dd27a619e86ea93a306d41d78114937317ac4d0c3a90369260e2ef85c69237075406d8c24921b037c459c2f705a91f4600d84268e5b0ecc143472b8a5a112c00a84288dff1a3433246db803e1b360108ca68d2b16f407585088d271c9c341468f8db21942343c0bb016a11e615880d888e3007c69343f9803e3302178ccef003a392a0b3c2f102ce0fe404e868708e211d44e184b10d1e247411a82391e663fec12d835b14a237dc8468053000e03940108e9e88e302748588c1d18363f7c34682930d0a247411a872b08da11f4238824b1bc2294436d805308f11a1e178816707f202743438475138612c4347891d046a3fec12d8a510042285a347c475051a0a4c4e68ffb04b6286450d8dac8d0f02748588c1d18363f7c346829300b61a1c48e8235096a11b423e84710496378452886db08f3025c32880cb0422349a1fcc2f102ce027434983f908f2005c1498239069608d4125809d03fa082c10483070d1e116c48e859b1e121bfc16b468f852608d432e86cd0fa111e61fc868f1dc63b7423c868d08ea28643328cbb04960034100468f93a2166c3e4845b0a7e11d45d18ba70d1d11e617b8eda87f30fe414989f9148a08d452082d90496096c105801f03f6004c0068c8087f31a5423c872d0006004c00683f88e5b092c0fe82011006082c16c8ee3058e0b24346865104661b243424695938626e422e4693813a16b602d892c87f30fe422c847904b629646d7447993a208d48b389cd08ea115c5d18fe109f214fc23844018d021b521ddc0531b5909661498a4084a3014c6bc416785e2027400d83bb080211e4125825104b609640fe820b0d2616b434a868d1306194448e872d0cc2116422d87410dba1b6c11985d1096a12cc39d81d903b6059c5a54695943a00847fd45ad933e16b437f869506291bfe06f8f088d27006c12581fd0416096412880e901c61a4c602908d18061a344c186510e5a198422c845b0dba1b6c2e884b509661cea349c01b049607f41058693062a260c34ac43713f51a4e73b854309ea14343d2844d003a346a23cc401000a0eec178809d00361bb411b823505260a5414789cd08da10ac213843708f216b47fd8315041624322d6c01b08da109c21b842b0a1a267c27a84f70a86115c34a8f0901ca388a23cc01b08da109c21b842b0a1a11e48b380e901c616b48468c030d1a22cc32786630dba0e5c48d45ad89ea13dc2a184570d2a39da200c3bb05e2027400d80070802092c12d820103fa082c02d80530b5a267c6fb8dd30d1a194417c86d91bf916b66be869305f21a3432886d91b15100604e801b000e0eec1788235139a11f402d80530802267c6fb8dd31166288c17c8dfc880335f43498a2311660be46c543bb85e2027400d82c1077616b4125840104020b6416482c706220c4c4f4801b000e038c72845ad813a0bc437685ad003608d44e6846d084e10dc215850d08f20a3c149823706aa) (ReplayFast.packedGroup 6 0x20440f383ff0c72092c04c8abf10c601a448488fb04be1bb437987231215097e388895d03c2078c0ca802d129220440f3824b01322afc4318069121217e447d8b5504be08c43bd486383c2078c0ca802d16aa25740f3824b01322afc12f8949102208c4388885710c617e43bd81e707fe18e437686f30e46219242ac1e103c606540168b551292204455081e103c60654016894910222d5433386ed12ba07840f18195005a2524408863107ee1cdc42a86ef0de22892631c63107ee1cda62bc50d17830b64361495d83c2078c0ca802d16aa252440881e70c8618e425584a500ae0054049824b12ba2a865b2897f0e11257631c89490c8612944ae81e3095600540f380570126092c0f08195005a1d2c59683ff0dda1c8c0f982d90a721b0a4aec1e30c8618e44a484ab094a00540f380570126092c0f08195005a2d5440883ff0e4a2d74384876d16c9256612582469297166422d494980ca2fa2388c7fd0e2120465a38b5503ce078c2368c5f08ea02643a58c6516891fce0298bf10f6f12c422c47118e1600b40f081e3032a18c41fb8b650e221d3e39b874f0de61bc44ac474f9296250a388c1e103c606540168b650c720ffc391863107ee255c4a486f50e6e2572016c63107ee1ce40f1802d0e9e05940f0816318da23643db870b0e211d3e0f381e10c8610243a78841102200b46398cdf120615ac0eb81e103c61d3c46685d30fe61ff42b085f70c4e0cd40f38841004e25563b5814c8fe707843a7864308121d0c3f9481189b21fce35189448e9f0ffc31c87fd0e9e078c016816118da24043fe87b70e0e1c466318c710d1a315a016c7110c8610240168c78837b1fcc370402d83ca1c4445a8cdf146a15ac19a881103c623fc0f3885b03c2250c20281d708120aac26c81bd02020e6c1cf819f13ca26743cd8025005a46944b941bd83ca22d40f3885b03c2250c0dc83c507860c644e089f1037700940168bc112e504060dd84d905561cec1f781a1035204020ddc2ab037a06ec1f7876902912046388864308121d0c63c471183c228bc388815f102215ac4aa481183c21c440af8a2f10220cd44aaccdf12a920460f081e31022245e1df89158ffa1582408c71102be079c0f088490c86102440882ab0d46254a408c1d70e22057c48a839515421d9c5178811029924560f0874318da254a408c71103c2057c51781e7004e2122388c7110ffb18c41fb87388e23078c38889170c720ffc3a7c70b0e451c460f081e311ae0ef4517839719be245419a856b0e9e1cfc0f181e7106a078446b87b70c62075c321840907ee318c39b85610c061c44351891305561a34408471183c2078c46b86030e7e079c41a81d718da244c15584d90d321cec3fe87110dc1337e31f84050dd51ede31883f70dda1cdc3db4c7d83ce078442082ab1289240e0f081e3128e0584481490583c2078c4824c7383c2078c0f2887d02c2225a634c91502be2552517c1e103c60794450815f11091ede31c83ff0dda1c8c0f381e103c6190c2b08c6918ce216c63982a305561edc5178a3298e7078c47f863907fe1bb43918a370bba0e8c0f089430c060f2439e8643081231d46398c798d4628ca639c1d703ca22d40f3885b0c7e101426c873b0ad631ca63ac1e5116a18fc202833518e71bac51a4c6d8c8610243514c6b88120fdc14e4c6983c2078c37a86f11549319e0f081e30dde2416482894898cb079c0f183ff08120a0c1458057002a025262fcb47157e11f45aa44918922005405f846915c6109a62ec337064d316e2c0846a98b30ab41454c558a7a13d2629c0e906d20b52628c1db03be07644188043119d313e0ed81df00e131362f281b4989704f430881d48d6f0d0c35b86e8988f0adc06c4c458a5a14cc2074c43891e11a2620c46909b611aa61ec71b0e1130ee26f86a0964709f45e584a10cea2c8c33b4c378a5228aa459c37d116530d628681169863000c00091c6985b144c4c04c2985f21b0a613c00d2255308614d8299071d259600a8964983b03a416a833705ad23e6315862d11f1306e0f982c904960d2c1234b49879608045a481fe98330924385829b0e71305e22584288c1b136c221850b0c1a1422609caf90c0e11a2608c71b181f1c2438283db0e251dee1de83650ef60712606c0e9239530260f381e307fe190c31c8409094a02646018282980f0a740594c0584ba07ba601c1e703c6004c04a4c01880a07841fb81e5064204fa5fac051009600341134bf183ce078405a4be983ce07845f3c4c101692cee0748b3a8eef07840f280e712e91db63878666838706940e187770ed92f9630181c697c307840f380b297b7092c0f94bd7896202d25e8c1e703c20a340594bcf887a105a5e5c01304fa080255dc5df0c0a2aea144c59d09f10a1614283fd05112f1619b81fe8adf013c024856f09d6103a5e1c2ab09b2159218cc3350ad6052c18c80c697830ce4157822c977f167427b474d89221d325ddc27504f60e3a3e3c05f0f8d01365b386a109da01325dbc4e101b12ed6271918b095d2eb639186c295cb09b4122824715ca2daa578c5ed15e12ea61e983cb14f52e861ed8b5a9713006c0328b73040207f412383a517112bc657887230756091a5cfc065095a006c21584690fa215d430385df09ba103a5cece4901c63b6a5abc60516ad2e0e23b841496d7)) (q (ReplayFast.packedGroup 6 0x1d9c0a641bb83c617442e789050cd223ea0dcc627010a031a0d0c1e703c620cc32b81d70c3e134c47d866d0cd223ac482869910161c5a0afc6430812057c08081e103c623342e981e71082047c07c8c73066a1d04016865703ae1ff42b081b90342134c26c84cd127a251449f866d0cd22c7c4928905125e0e7c38b83c711d9068607c810103c2078c2b081b90bee23342e9811f18e615ac3a0802d0cae075c1ff86390fbe202411f81a1120906e61ff86390dda1c84633419f92aa189a0afc6a118f9047e08080f9023e05840f0816319be251a08fc10101f2337c0f081e31206059446d41018c7e101408086eb0b190406080819f03c606e41f481e111ae0794442840507ee15ac0af811f0295057e080819f109a163c0f181e7106a0a8c474802d01f223fc155877b0cda24242ed83e50cae1d945c7815f0e2d06e60f181e7106a0a9c47084050812009411641a78ad60cd43d4419f83c604040f2888503ce20d4013839b03c6079c0808835033e078446b81e5110a10141fb8319023f046c08f832711ed057e376863107ee07840f180f90b1e04040af88fe833f078c08088ff03ce20d407c840909b213343bd8c3b121d057e37887370ac1040607c8101034e057c0cf81e103c6245a0afc1e703c203e4080815f109200b40f187430e7e1dec4ab86690cd6253c04c806b151d069e0f381e101f204040af88490556068c3bd419f81f2040451783e301f204045178567033d06863858720833f075c08083952356068434c880b0e8a1d7c0f381e101f2057c424802d0cae18c40f183f7033e031430c806900d62494560866f0b1e1c5c376874e8343079c0f080f90202057c4248395005a195c0f184d309b22b043bd86690cda163c4928069034d067e3a2873b0ebe0684062410183ca22d466f858d0ad61d0463a819f03ce216c0f0894301f2075c0d18a330556136408081b9078a0f0c18c89c1037616122eec5dd0e31159e19a839a87c715ac1cdccdf0b19067e07c802d07c60f941cf819f07360e8c4ce89e5146e19ac519885703ce216c26c81e5116a18fc3cd85670ad628c435b858c90af079c42d81e5004e22d2429c71909a6293236fc2ab09b21b7a426c1e303ce20d447f80f9005a0a8c15588e90cd61dea408c66918cd1dee0f081e31226057c4a9458d81f2163451a458f81f207840f18aa48b1b07840f18c688b0b03e40f081e313e224e40b088f486a7016423441c584aa07ca0e1c6a10ce903e60e281e103c6065407c8b3903ce01745eb81e103c6065407c8b3900ba2d945b08b5904920a3434440f9838607840f1819516ca18c41ff863907ee1cdc07c87210b0a07840f1819516b22d843948353138a1bcc4f0435383c2078c0ca858c838707840f1819516ca0ffc31c8c6301f21c841a981c303c2078c0ca8b5d0c7e10145b086e90ef61bcc2c78a828ef707840f1819516c22a342c7c6d916a10d4e146823881f303e40f081e3032a2d941a9858583c2078c0ca858d0b0a27522c6cb5905262cc22c2c1e103c606540e14353846231aa0d1c64308121a8207cc1e103c6065407c81a303c2078c0ca8b6503872d643948b6083472cc4118840907ee2d6414e89c681f307840f1819516622d940d18231152210141ff840907ee0d641a986f5038616342c2858f16b20a7414981e5116218fc20281e703ae190c20486a113b603e426c877b0dd6277a0e1c1e103c606545b286f30dea070c59f83ff10aa2cc4118840907ee2d6414e829313c11dee2b589c88ef31ca436a41c383c2078c0ca8b65038614561ae823689a3016424b8468838707840f1819516ca0d740d1802d080a0ffc20483f709a2070c42b8abe838707840f1819509a200b40338255165a1de40e18b4689a3092c0f381e301322afc036806911f5070e1258497157e095450f8b2c834707840f1819516ca21940d181c310be2cfa0e1c1e703c2078c0f2835d1082208c419886110a617e42e983c90736070c08f82ca83470ffc31c81e103c606545b281e710ca097c390881104622a4401681d70812079428a8867167e0d74420884d104620cc42c85f90cde19ac2e985670ef6217426883030eae0a048b580670345219e16c83ff0c7207840f1819516ca079c432825f0e42204417c81f3165921960f081e3032a2d940f383ff0c72216c435835d0de22cfc434872110c70bec42fc0df05a9204612581e103c606545b2802d080a079c1ff863908120fdc12f872110222cb412a8abf0132215e24b8b470b3203242c6485581da0ca428a850890230ffc31c81e103c606545b281e704be1c843f9c24b143d1dee42b86f510cd1de60f081e3032a10141ff86430c7210241fb84550b32129c2c6801b0a4e140c218842884bf097c37986ef10c1097e42f86f510e107163fe870a805b00b40f081e3032a071412f8b4700be1c46236846884bf11b45aa81e703c6115423a8c5f168a00540298094838b07840f18195005a2d5412f8b3903ce0714125825704b62cb455f801300a6024a0e2c02d03c2078c0ca86430c7207143888b470fe612aa388c1e103c60654016825f167208d402f8bd0877b174437985a2838b00b40f1825f0e220ffc204877b050e239c4d2899b0ba617e41de8395038a1de48b581a48ef7079c0f183ff0812026414180531805097e42a895d03c2078c0ca802d1292) (q (ReplayFast.packedGroup 6 0x2c7e06f80db1ce12c5e06f80e120e12c1e73980e720fd2b0606d8e72957f39cc0718f049567037406d8e1a955b0f3c0ea48fb955a039447d4aad9ce2038c781494f929e03ac07380ed1c35255e0708956954b39dc0718f0886af0d5c39d4aa181be03747824a97952e03ac0738e14952f3b2c0718e3895230de41244a8f88da1112546c0db1d0d2a2e06d80e11cc52a0e06d80e11d0928de06d80e11c9d278607089e0946b036c7304a3381b63a4a518c0db01ba3862517c0db01ba385a512c0db1cd5283606d8e8293e3037477240fb800a092407d834b22a9279607080dd1dc1278606d8e9e93bf277c07580e71c45277e79980e31d3d276e6c3844519912526070894893ab036c74c49c981b6037471149c781ba036c70f49c581c2036c71c49c181c2036c75049bf81b638f24d2c0db1c6d26762898a9c9337144c471495da11a039474f495781b6037c73a4955a11e0394750495381be3f3a4a7c94f01c60394783494f9c4203a473a494981ba036c71049478c2a07524a2c0df01ba3c1a4a1c9431afa03b46c1494381d603a46e9493f8906097403b4939841e27fa497c51310d5249612a848310a9245e2418418922b0ecc12347f18b3a0d7c43647838efa08743c187f092273f0412e8da4921f1eb42d1490b86c22aba42ec00510ba11aa484c5bf08d5241628e850292071b5c32a469389621a4a480c2570a8923fe12b88e891fb40fc791835b20f923ee0748e1c91ef037c719486b81be21aa111c22305fa07ea47ac0db1cc923ce06d8eae91db036c71948eb81b638ea474c35b046d239e16c81f0916722cc76248e581ba036c71248e181b63aaa46bc0db1ced235606d8e48919f036c72948cb81b639e245ac0db1d75174e28982e10ba522ce0718e3291633df41088f548baf085c2eb487181b638fa435c0db1cf921a606d8e4090cf012c21b841490ab215420a486586be447a32ec93b0cba1052430c37f048d2176002885690b700846554859841e085c67948578196214c30580b490a70014429485595161992429c0cb222a02d4427c3d903a9213613984448cbb197432948358c0e260a245c0590916103c25d8466906711ac23386050bc2171240ac4bf091520461a0880d8ae645c2049c1e303ce024a3fec19d02d91f9e19b83a506091f161e9802e8f8703d404d44a38022128c0d9809a8f530d6c09482ca892b0f2c1c7448b891612523cdc4bf0aa223e23bdc44f00951dae36c8a788ecb1c041d587208ebf0d6c88f475d83ca078c087427f84fe09e41c7474f84960d2c53e4745869606fa397c1f1082e1934359435388da0d4a388c0ed05a51b7e1b091048d930d2c19446c78bbe179c23446b985c229121a9c58106a51ade00881148d6b153428346ab86fe0ca2336c5b9162e1836306846a8c3f10dc20b461985c22ab22fcc37d109d175e0f886ab0ca9174e20c86b50cbe07ca2e5c9a30a1117261a5828d0491125624a840e8b2f1714013458f86be0b222c6cb5708d516160879175022d127e24f846a8ad713dc20c85810e21159e02e8c1886671d0419945618bee1f12248c05909210cae1c8832a89a70f345b544cd88922d2a1f4c0190fcd0a861d187c2833f136c0cf402d854200b21f2c33917890f8e2478c12878b03a445943c381b60482115cc47160d08a6115840304510efe02f8be6873f004454b439b8c0a165a1cbc25b04690e560308a0c87270f5462543358aee1ada191c05f17d10c660308b3a854715c44fe423f80c22aca0ddc0ed0a0d06e62f885d6834f16044df41a180ca11a20cfc4dd084d0586001842882bf0d9c610414b81ca0b4a08fc5cb0c521722080c5e30e4103e6009827d03f900b633f8564804f03e40f181e1122a047c07c810102be058c0f081e503c6059443983350ad6079c4188741005a195c0eb86f50bee0efc01388dd0ba20e5c38b880910161f7c34c84d309b20a8c46888d90cda2492013c15f077e04042fb86f5023e03e40b181e103ca078c0b28873066a079c4188741005a195c0eb80270b9e2344334866f11b2249415583930dbe1a643238815119e1cc4397867b0d8e234c21688d4804f00b407c810102be058c0b2819f077e17dc37a8727023e07840f281e310e60cd42b581e710621d0420281d707fe0fdc3a38627101a1dac39786c90d8e232c46a81a1004e052c08d8160834307840f281e310e6079c418863f0c62156408d80270295067e0f181e703c220c426984d911a219a446c416186461c2c42a415f820203e40d0816103c2078c016815f187a318c2b085f70ba6047c63983350ad61d043218409034e1a840f081e71082075c4a284d9033d069e0f081e7004e21020d0c0f9020231cc0f381e31066009c0f081e301f200b40af8c3d18c6158408088cd0bf2079c41986a5023e31cc19a856b0e82195c0eb81a7037624040d083e505462394336866b11f6214c48241a183c6075c0f3883303c223342fc81bb12020f240dc84d30342204447d41bb855613640dc41a783c2078c46680f9005a057c61e8c630ac20f2408081e7106631cc08f874103ae17442e785cd0376241447d88fd120219bc35c82ab11ca23cc1cc811d034d057e08080f902be0584639831901f204040af816103c6068c480811f047e31ca18cc1e303ce009c419423f83ce078c41984d905560cd42b580c70eba) (ReplayFast.packedGroup 6 0x38ba8c1cf650042390a592ce6d164a2b946ba515f81be036c73f4a2d8ad61ac47fb497f9c9a03947e6478192fe10fc1928a2d22be0084192843f12fe25ec0028ac1158e28b4192897f0a1a24bc06d80df143e0c0c73b824b0d861a343c0515fa29223542a1800512f61ac427c85130b02037c7eb8fd11f9a287c5a58468a293037c7ec48d581be2352516c97f145a00844094fd581be4212409c0db01be39ea3c7c8130f1e0a5a755c00509821f1c2358c6388da27ae2c089eb082928b606f8fd492ff25fc21f8325145a00842a183130d62186c53c8289058e1434289834b0dae0b643ad86c1204128b61928c63087e25ec001880312fe00145168991148a23d47558a34945b0c94631843f12f6000c401897f183245d4346913522be45242898981145a1a3a8afc657220145260028afd1cae2b9450f8d61167f092c59f513581b6391a631c97f087e0c94631831314020c4c2a182cb00420d2c3ad901c98c725fc21f8c6318cd440620890f89d6306d40894c6380060014401899118c5319e06d8e5492ff10fc19284f1000625fc401897b18ce00847fb91011f8d319e192843f12f600145e28c67158f2b1c27b4c67864a144c6334c6d81b63ac2633c325087e25ec5e284f1220228946369060978b036c74d4aa181b639624bfd01b01b6008475e443f864a10fc6338b3112ba2f448a485430626265c1a5875b0ef244d221fc325087e2f14550918311ee25fc2a1846d22be13e2550d183154211d44bf4bc5864a15845e2918981ba036c715497f91ee150c27a850d0a2625fa8c2c0df01ba3c328c1c003000a2f144c4c991145d158606e80df1e2110fe192843f000a15844c48bc52306150c35884f90a1a144c2c0846908da25fe010800322d225fc20f5183864a10fc2b0915b13112f160108c7b0a861ac42868513230526260018005146228bc4e482930d1a46a425887c708d611b42c0898913d713e421b89ea8ac30c94278856122b6150c35884f90a1a144c8c18aa1178a059c2cc8c28a30700841898a79083e45fe163917d8dae25828adc02118f703747754561864a10fc00188f7146228bc4e389c90526270c8a0847508b61a3448e8239096212cc12585990d0a2624100843708760b6421a8a450a7a31ec2b084f4887f036c21f802122b545e62ce8c789c87036c721517581b639424b3c26b12cd45ce06d8cb0a2d72a1c361515d81b645728b4c0dd1db5459e346898898e331c407180e51e25459606d80df1d01458e06d915aa2bf16040d0458d864613042c687c6a2bb037464e515b81ba389a638ce2d01d23a0255fcabf01ca31c2560c0df158145661368a1e9853037c06e8f12978b037c5e2497f85f230a44bf8200a2af09b4100515581b639128a4c0dd1da944d606e8ed698cf03747684b3181b6319a4aec0df01ba3b12280c0df1ef10c9619285011f3e3fec59890e900060014010895d13f2264462f512f81b63a8a893c01f1a0d441e0108948a163007467c456786ba3bb2280c5010acd2ce600f8ca48acf03ac19285671dc62cc601089de9567007465d456781da039c1928003000a2acc59c847508b2105422d84b1086e16042cf8b31086a15442b38e7700423f422b3c8030ace39444c88e648acf008430d900f1f7e0d2c2b34b3996723a4a71dc01d004233c2598ceb100424032559c0e7064a2cc471d4a0380423ffa192c0e12162449c4a983250006200c06d910722023ef2192d12f0d1a0c944a9c95312ad0c9632b8003000a1044160880301b60c948838a3717623fb47de900308ea2b945598a02a20f00848838a8aa25f3ffc06d9102a163038485889c4a24f2524890c02113c94476381911b87a21ce2636c68d000613043e3846d082a106437f8661086e1434125870d086a2dcc6364a0389520c4c50151098042253a883c003000a00844c88ea6a207008475151018cae001420884c106461f1c87c876315ca11b42f08415095e10dc87fc62d0c7615662ac8434a1f3001426083230f8e1d8c57285e1095e138c273843502760efa869c6c30d7643161a18784a16300847ad509f80423f0a7d5c0211d2d3dfe010901a8a03001426087c708d611b42808f7d882a3aee21b84349d570b6410087c71697092c5a54e4186be1b2a6fec0211fb12d765ae8e329a3f38ac1878eea99bf1c345e04991932e0c441a582c704920b64146899103fd31f60108fc698f30d7c3f74c7584960902639c46d0f8d31b63c286ba95671a7c13382b3048923de06f8ab291db23dc07288ec916722cc0728c6c98e3387c0748abe98db385407488b298d739cc0768e9098d303747144c6781ba3852632c0db1ccd318e06d8e6898bf413c0738e6498970d6c165820704712156241825d10a9306606d8e4c982703541c74be781be4242281c40f134e148c281447f887211fc20a49538042254a5ebc4c5097a103a5e8c0dd1d812f1606e8eee8e5f144c170872e971f16fc2344b6b80423b625b2c25b0dfd2d862788166935f1c344d74b5d80423d5240ac0cb0129122e40a85b50b56122a5acc0211f9925fe125897e96ab0d6c882481588d620542344b518db2150c53c456b800a15aa5a5c46d0dfd2d1e286868d062a19440f884130dae0b64330870d0d892d1621e821706292cfe24186fe9677120c12e86fe967300847f74b3180423d72596c25710a9)))) (q (q (ReplayFast.packedGroup 6 0x21a42588c1101f505960108693166227e472141238e361e6430987028137026c1a7857102ca048c18588e50a86402c20f847f1fe9048e0b28c7b201a1cbc80f89f120460d7c2ce812293e303cc80a811b0e36290c4f88ff710a3001426087c70ec61224585869d10a202ea0b2cbd11eca05947ae4a43800a3044124457181360d3c8c58aa1145e319c8ba91791486463c2b8919098af013c60cc04b0576089a521c513119f0b844c0457181e6233c517871b13e2306426087c70ec6122424985b50ae20c8c207854f086a15ec2ba86ba8ae32bf420785310d7615ec2b8843493e3166c27b8c5712b1193e06d8ebe8137026c32789f11f8e3efc5a888e51f8927c61ad861b06b60014165812902461f242c081c11fed193e63d864f16a245f2472c6b10626150c80d409b869e03cc04d918b18ce2a844678a2f226a0d6c8bc856b223e14348c782c905b21b0c38d91908137000c0028c1918ce28bc89a859b06b6116c22e84f7233e11b423984b50a1e05b40b788e9047206740c3824b01362b32349c0db1c611566236843f849619d21a7c559004210fc1a785f701e6156480a900703d205944f84559887e0d3c2fb80f308222624472869322f243e40798411000a2c6475c8ae509821f1c3b185e10b6a12bc31d84e30ab11a4e07991011d6917de1918b84869f0d3c21f8455004207a42fb890f1f8e05947df45f78d26193c2fb8c7a921f000c40147998e36447461e434f81b60d3a3c0c54f0db90d3e21f800509821f1c2358581069d1b762288434869f1b74079834f0f02000c8a184f7100614347358303143e19bc3614781a31228c41888a1d058e450c27b878105b228b428687938e361b0a36ec003226a200c517434f9ca6399c75b89f911c905962a183130d622d4430d8a79058e143c1a786dd09f20ba40b28799003a290c09545f78a860c4c3588b510c360b1c50e8a790a220d3436e84f90daa0ba42fb890f0f2545762bb86ea98071c6c21b85810a7a1c0c61e843507a22d6a5e2c0db1cd9262606d8eb6887f03cc4c4802100062f145d58ff1087e2e144018fba978b2f144c88c030a86107c3e4864e883f150c18986b116a20b1c53c850d05b21b5c3e486c1083d300e0018fc7100631ea5e2d01513e22d4e2cd8836964b11dc6d84991800a2e145a986430d3923d68ba89c918da27e447a498981e6000c002915d13122f144c88c18931326241188003000a25bc23684771806264406d8b24980700144678b8518062b2a8aec0f3000646e48dd91bd0b36200c4b787c908ba44d423684770a7a12c421a801f22ba469406d8d62a37b000c8c48a31145e458c5228907228126260018005131246228aec00322ba200c06d8ca2a377000c4e38803146946e600188e5100631925a9c411000600145c2826f16a546de2e1802696a718e4321809316a546d61ae859905c946be00e8d44a357008480251a9803a33ea8d3c01d19ed419e1af906682470b2c091816ea34b000c002827d01f2011404b51a187560e228cfc47708b5240e16c89030d81467638686768a931f342a4519b900641628cbc01f1a712e16001800504de2e128cac5992285165e1fb863907fe0e242cb51698b363fe28adc4771add3aae2a784349a3f27a43604b2d81d2385a4f5c0211cc5090652f824092b3001460d48eb8626347a3a7c1f30e9e0b22192c30f0626400a079c0e101e6254c06f80f311d6256419287c7098211b44f58762864b0c940108fb71fa21f1c2368b2c92b323ac4ac897b01e63aaa897c0df1f993aae06f8b5891d725644bd80f3064a235456088130ad624bc47588d781be235a753c25722812d1e497856a95a70d843f74a0381be036c72e495981e60534079886f804223da0a6c0df22d103ce0708325029a21bc89088ff12b2280c0798021000a3fb48018ffb0c361f1c1a5846d15a6091a079c47508b2238c22d8415096a12cc010858b0ac62ebc5d990030f4e0c2c079495980423ef2437c14d064a252447f8a3702b2278442ec76715151fee070912e8ecf083c3a0c00512b1056607080db1d4d0536192915b02b2053442e447f898221bc3b1414d8a8623bc18986b114f20b1c16585110a1e1d0416d84f90b22059400e812b03ba05343b487670ff61e9c23f86e082b30c9442e915b11fe25ec0ac8eab000a28d4519820f12b3265c2e9c34b12b207ba0acc32522b625ec2e9885d18ce30648ba917910aa15ac8c78b472322082c10b80db0006001457e8d611942122c2288159009d464606d8e5aa31f036c72b518381b639ba8adc85d064a174c8ad802122fb150c189841f20361ac28adca2f145a458c4e488eb11c615ac4e3501b858e29e4634c50d22f928b606d8c6890bb0c948ad85d310ba28b406d80211d7d28b6192915b0ba621744bd8a2d00420c94636918311d615aa516c021178921760ae832520362a84806901f023621546db897b1fee28b42608b4710ba085c67e518381b63af28add15b231123ae1078b468f030374716469381ba3b62327c0dd1dc510fe06e8ede864b1e0419288ed0042037c7aa43258f0210fc19291830c9e00842a183131eba1ac45a882c714f214348be8f628c9f001443888eb0d1a25ec4d2918b132e29141a5835f05b2455432784f70b0211ac349870a8c9f143428988690d821b0c36b870d0c9e104c330518b81b6) (q (ReplayFast.packedGroup 6 0x7642c0816a821b0ca400580ed07260a7c2839111161626e40a7810e8203002c07681010652314c456818f01920a7c5e889cf17d60a8c390810d0d4f076c0ec818901fe232446e86a911b506260ee81d9230e2252080c0ed03ba076417982fb059a2fac63d85bd02022fcc0c488cd021603f4283889f114e0a8c35388a4919b07740ed81d910e6233446e81050de2141c58088de8313002c0c44c7b859a03b45e8810b00b60662636c0d3081d2de6291850891170cec5bc46ef83ba076c442888b0dde22320c7c00b031d319e58183c31551125619b84948f8b0cdc43087c522dd319638d8c3d0e0a18242ef85c298bb043c08a85eb03692de62b98b7898b7316c2cd859d215d316e85d859f214530a66148ed71d9616647644c29a326167c2ce8f9097d32fa48028ee10b3e3fb25f4cbe90b3a166476f4be9a2d23bb25e8c0ed0a112f160328244973b2e7408f47eb819e317419447a18fd61e8248ac061122a06425d8c0e901ca07525cec5c50bc212b25c7c2b701120a2a5b1c0e903220f5416b49478166251c05b44ed89da1a825aec5f103692d662f781b496af005c0fd4b4796920b52596c6c30d7615ec1a186ea95cb19d433883b50bd317a4390460d8c1a11a2552c5df0ada18142074aa1954210a24b5c96b0d810f3e1c383cf03252a862158b570a1129261af8fc89487181c2074a378852109c2b68b62944b0c0c0ff4a03898224224f8cc410bde12ba4e2c06300ca3b0a0c3c601030d259e0018a488b1b017c2c6473f80b22fa2150c73f0541132e00b89668447005c111402d899600b2096c00f025926460318b8e9213018c48448f380c223ca0cdc5810696066a397c1ab032104a609489c50e5e0d6c4c8802116a63f1a4c8c9c50042017407d8b53132127164e280211fee101c7dd49c580ba03ec0908e3a93830e9c1c249bf803a33c2472c71b0e051cbe2cd816f024a13e2094c0210252017c07d872f1eca001c3d4c01d001a33f2094c9bf02521cbe260805f11c904a68068fc70e5e0d6c80f87a911fe408c0949014932300744c849bf89821d8c2c0806501f6007441b8991824233f2428c01d19e904a638d82cb0252214427a47a98f520a224c4c05715c924be6138cfc91eb45c431981b491db007467f48e1801644aa46bcb9d01ca2cb246acaa501ca03a4711486b8006001443548718e362c6a437c71b0ce5204e386881290a314348b54813849619da349c0df0d251e76125867f8e3619da2fbc79d06c9174e18985d28ae31cf439f86f88ad719fc32943d989ee14341648cdf0df503ee27880fa829b1c6c33840fb813615c407d85f710de0f6406f814d004215aa2e9c5430ef115ae0a6800522be23b48b2881311ae167410785d30fdd053646a8fdb029a3f621ecc0df013603ec07983d90ad6008404d80fb01e60f642b58fd90a8621444778fd690a3046c2b88a430e36214237bc01d19d915ae2b5850d125e1c6c36186bb06861d243c291448bef03cc2fb80df07b321c41ec40fb8136238407d85708ac31ca437b40fb81be03ea0a6c59d106d03ee079814d1312158406d80fa8ac323d456040fb81f600142cd845d08b612c4236847709f22d7429e84350ac2091433a82b316cd1586125827303de369c1078dd4829b30a42b0814d11ee46144acc54310b9238606f80db01e6026c4ac89891322238438d8b59133a2d4c85048e181e6026c4c488e108da25bc5ac499181e6026c4ac89891ce6166c54e845b125e11b438d88e093130f6406f908316a6426a4acc09b10df21bc0a648f5a112422c2a1912f10ba3f52479c27106da091a470c6770ce20ae45b38c3b21fe1a82465c46d0ced15c606f85710136232c4708b59000a00848a484c111cb316c41b48e18f92150c6fe48cb80420532438c0211fa521ae24b87c384fa1f0c5e548698c1e1cca42ec3170ef11a4e06e8f088ae31a4c2b8809b1406204c47b8ac111aa0a4c8a0824b220a0cc41a59165168e1d9e38d8713987a1c1458d83f50e251d0627584528d2715c404d8a03102623dc2cd914311aa21ac149845b228211b412583310cee1c6c8b2464f81b62c222b8c09b01e60f6606f88ca869f091414c8b1a864b1af45b7915c82cb125c33b409b82ca00841ec809b02ca0d3c0799121064a15c47fe461384e606fc26884970e0219da2b8c2cb058e0d2c1af82e1200a290c800434f81e6026c0b283d900420d3a1ecc165013644840108fbd080e400a1a7cbb11ffa2e147ad4165813625240ac8165138a28dc4f08c4b10b9059604d80f3138225240018803151603ee2fb89908137026c07d8165069e008407983d9062200144cb82c70e820d2c1af82e1041e092447988e11822036c75943d98ece27221a7c09b0042026c07d816501e62624636820f01ba0b04002895903de0b84125864f048e09141e6829916361c6c8d0416580420d3c1ec816488ff0ce4190441f87ba1ce21ecc31101e623d44cb82c71896083c1af82d905c231940f79183144a092c38d8b1b0d861af4201915c869f05940108c4b178905960b280211462458c4e48293041e29020b2c021231103ee04d834f02ca00840798b311c8626fc438815d22f2455407d89a508fe14f4001800509821f1c1918763140e10d424485b50b2a114411583bf016e0f6448d40fb9662390c8bc91550b36265c8a1845d0696) (ReplayFast.packedGroup 6 0x1e40ba80a5049105de041804d04ce01e40ee81df04c205dc41481bd02e244ac888800f037106f6005826703ba077c03c804d07aa09840bb8829103a020c0eb8049000e0ce409c81d50c5a185c30a80b718420a641d4836f076e1a8c417825f037a20aa0bbc3d502ee182c0ea82a380160a8a0dcc1dd03be207411f81750372208c53e882f09521bcc412865f18c1098602683d504ce075c005826084e3115c61f426180920ce40c74083809a0f54133807903ae020c1248247055a09c41c78339014a002c024408380f2013413381dd03b6075c0ef808304e209cc134849506ca098440b436587aa05d40da89b90c52002c528811484c301341ea8079010609c411d826707da0f8430e81dd03b621e41308393014e220c158800702720b3c0ea83890c2e1bb444686810f1e1cc2158c03b08690986026821f83060482041c079009a091414c80a50cae099c03c862107da0fac1f381dd03b6075c0ef8025102e20740ba83a90c8a125419e8339104220b440d81eb04c21e1c3c48761100e087c3d88649105e20ac2f88669001618bc0da404d84ce01e40ee81df03b2206402680830ada0ac432b81dd04ce076c0ec8873075201e40eb8645092a0cf419c8895114a223c1b28891047611fc326864911322d9c451447f83ba076445288950cae188c31083eb08fe229c0c487b1172a1b8223fc65703ba076c0ec88730c4a188c1f683eb0be219ac0da88a3142a1a6c39087e90d4a28a21b2c1dd03b6076443983a903be206431083ed07d60f9c01281eb04c21e1c3c48761100e087c3d8864d114e22642f8803b02f206d2158c1dd04ce07640ef80cb1031020e0ee826703b60764439804d0752077c40c807903ae020c2f881b90e4a1c041c188a1036a0354045808922b2032432284950342224419c8895111e07ac5958b7b0b362dfa041c1dd04ce076c0ec8873009a0ea445380830562226c2f7800b22da06d2158c267009a07640ee81db10e60ea40ef881903ae0ac444882b7171e191424a8b6e856311b4133804d03b20774453808303b621cc0ef881900f2092c32f8245015212b41588c32810707740ed81d910e60ea40ef881903ae020c06a808b0112191424a889b11220ce444a81fb0cbe223c0f58b8685632b9c23b8c23001e10ac0bc89b8837b196c630404d8f7e17dc0ef826703b2077440c81d700f2076c43986e704920ac444b86230c420fac1f381bf048e11fc19e83370672229444787350dda0d944538189037a19343248899114600ec02645f783be099c0ec81dd1032075c03c81db10e61b9c44b86250c460fb41f588a90f7e195c0df824708fe0ecc19e83370672229444a888f0bee1bc42f8866b0e42228c35286490d361fe437046f183b2077419e8337114e062437886bd18ed17de0ee81db03b221cc1d98657112e18841f383e10dda0d9445387070f6231343ff815d0bed0d960ee81db03b221cc1d986570c4a0fb41f383e10be219ac0da88a302ba192434d87a106c91efe0ee81d904ce075c03c81db10e6077c40c86e7048e11fc1d98b8f0e5b0cdc5b746e787a62d0a133c07904ce0f4c1e586a780ba0922133c07900ba099a0b4c59b02d1040649b8927124204044a6456d856e0ac4122447f8492091c15883b3071d099e0a7800b0676458418f412f801645b2095c12f000d04060f58c2881af099c11081fc80f3042c581814f02162c0c03c80d70a1a036c183800b022a0b6417d812a81af042c58180db02162c0c0a7810b160604045ee80d708fe001c0e4805f166e2a745ec447f83ba076c0eb81df03b2050444f8873103215b42f5855718d90be617c8b46854704e400341cb87aa11fa0c7c3b3071e0ad40c741b1856a1cb206bc10b004a035a03cc10b004a01e406bc00118cd01e65f5810b160604045ee80d70a1a036c0a7811502220cdc1d78be317de053c0ee81df03b21b9c36c88a5105a04f41e188bb00f21e3427988bc81af042c58181d705460c6c18e81b101ae2324179838f0576013c21b87bf082e2f4a0d8c10b1606053c08081dd03b6077c0258817104e15d42f5812d0a75035e0858b030546039418e831b17d6075c4648115021e06c42f586a7071e06d406b82bb115a013c390857513fa103c0e581888d4f0ff435348c98216053c58146a78c8a0b52151cbeb02162c0c5e680db029e232416c82e116e21a9c8a5805b05451a9e0858b0317d62f340a780db11920b6408782e116e20f940eb83d5119a012411086a6919b043c0eb88cd0d4f1a9c1c748cd856e0aec0fd41b18362304a464c30702551aa60ba83a922ed063e15b8048820304040b5cb03021700845cb410181ce05ac0858101179a002c0a78115021e14942958beb05c22dc48a5818f0d5244440da46a980161a9e1d982008547043c08a81dd03be076440c814100f20a8c62e83b70d4d063e073817312e905ae183810102570b1c5e6410d80164702085c101179a0b6418382c682030c1c080810d05da0bcc0c7812b02d6042c6268bd082d707740ed81d703be0764439881707aa1aa2095c0ed03ba0764082814f0a0e2c0c29e812a821b040400580ed065204345e8811707524444626410d8202043419483cb001603b40ed81d703be07642958beb02d60a7c15186a70756063c4dc8c5d1062055c354c0d1071d063e076911082d70ca41a58b3703b6))) (q (ReplayFast.packedGroup 6 0x2fc2080c0a70822190c31c8a71094903fe0538027047a08ec5f040f78a261062053c0810c72190c2088323094d020604080a704fa104439f8c0881df2a9c0108a9e814f023c077846d07fe10241418497014d03be31c8643082211542538081094a09cc055c1e703c202a620483f7180d029e05381e703ca219a053caab082a10f461740a58a5e14d420740a3868e028615a822c811714e436040898c120a7a041c6eb0f0a15dc283407985760362026c36106ba3b12020c5690062193415280c680771d5c3d785a2805b013419d8079005900e604f8006805b00ec01c823103b6077c0ec883101a200b41e9829c805b076c01d81d9009a077c41880411186034c0688c510072009404181db03b2231c312862307da0fac325802d043a0a4c044402d8c961d843f4802d0efa234c33e88df07ae2d6a044c4850ac9020e35088d880f30f540998326809b076c0ee803b03be205c0ec8873014e027c0268139027a03fa026c03b03b607740ec887303be205c05380a510f2027c06883d50072075c0268877046621f403c838f01060b3c1b4800707260ac2041c1db03ba00ec0ec887307aa0c7c03cc1db03ba00ec0ef881703b221cc05288790072013443b823310fa027c11883fb00f2087c8bb407983b6077401d833710f6013443b833910ea07ac0ef881703b221cc0528879007208cc43e809f059e02a4003404d83b607740ef803b102e032c01c8231009a0fec044404d8076076c0ee81d910e6077c40b80a71106029443c80d107aa075c1c783b5074e0eb402691b31762182c30b888d0dde1c1c3408c6e809b076c0ee803b03b221cc1ea831e807701e401d804d02e20f5409c81d50c5206d41fd80a0809b00ec1ea81d7009a0cdc1d7838f01a2002c041803b075e07740ef80390462022c1ea81d7066e0e3c07b818f0145022e16686a8809b020c03c803b07aa03bc045804d01ea07248d9408b81de022c041803b07aa00e40ee81df075246cc09e8101014602ac1e141018076029c04f80ff8562001a07bc2af009103be045808300f200ec1fd833901ea072407740f580163172026c175009903be077809f024103be0ee81df1042206c40e804903d602a60068b6900422bd2051c81f103a08cc411408b83ae00e4118803b07aa01e404183b30112002c0c7408988061cb41404083807603f4077808302ea0f5419d81332365020e01d83d5067604cc077807903aa18a407e81b5075246ca03cc07901de444203cc00900760f54065805300920ce40038139064d00ee01d800b02f200ec005807901ba473203cc17f02f6001a021c3cb064d00ee02180830076010c01c823103ba077c0ec88191122022406883b30ee631340da82811136002c45085eb0be20f948a5889f114e191407a889700f2225201dc0430076002c896403b808607740ef81d900760024065808b103100ee021803b0107002c045403b8086077c0ec81dd1032034401c82310106225c119889307a602a401d83fb0016001c1e180a181be0c7a01dc1d903ba22740ef881903ae00ec62681b5071e226c23288a10bd617c419e84570d8a062461c408387522b140264043807207740eb81df03b2001402980830086206406880a1112608cc44b83a9092a0132021c1d90072020c05180a106760344322800100a6017c069804302ee03dc020824b000a053c07e80ff03f610948d983f107ae1e340da85f10e0e04dc0c18413139e04020c1cad904aa2dd209bc941046624ca07bc931046624f2051c0830496014c00280010072077c0ec80a307520edc1d78841109608cc41e814f01ee1f0412b825b03f62b0a07bc1d903be00e44208233107a20fc1f583e7029e03fc3e0884710721ab407b81eb100a460417440a38c4618841f583e703be07640da80fd01fe17bc2f8883f108e2114425865f0d5a03dc40291810f660ba428c81eb082620e402388428107014c01c81dd03be0764051881910760ecc3b980831089028e02f8053000200e411881dd03ae076406880a3026e0ecc3b982810f1a06d41f285f10c8a0e3c1eb87070306227444d88a1114e225c37982708307010407e81fe826f028c069805f00a600040ee81d91122010c09b81778bde129c07f8428826f07640ee889100be014c000892902ee060c09b843483072adc5888477084e2c320bbc021189e2b22045c0ef000d020e118862107d60f9c0ef81d9189a06d407e80ff109217c441f884710961ab403c884107960e2c1c286ed05821fd438a40798d5a188c31083eb07ce187437987150ffe20143d691810f660b9c28c835b08262af45c183bc809b26e400581148077022c5ac403980f20174133807907da0f840ee81db03be01340418177102e06f40c180a5014e0344069912b0372285443c8883007600e4580887f10ea2234340829703f21f943be86a3110d060e0de8177010601341ea826700f207740ed8185110a060c43e81df102e029405380d101a6073c50a88830d461cdc443888d0cf61bd463741bd83b607740ef826702ee205c041804d07aa01e431283ed07c2187406581bd0272029c0ea8883014a182c30b8879110a1d8c4468681044a0a5c440879108ae1ee425b41bd809a0e4c133817700f206e60ed81dd03be205c05382b1225505de026807902ee06e415183d503aa032c0528629134209220dcc04d02ee) (q (ReplayFast.packedGroup 6 0x14000814f021e01f41d980f4871f07240a043898c16184414f436d86da24521bdc68d0d090dbe151879486d3036c0a7814086cb330c6828cdb1a7a1d7c68b432380a60174643431f8a0e20d428543198a4e0af217cc0531b1d0bae06f82d685d30fec19f8c5c85cf410481988e320a10b3e79c835d1e0d0af615e8506804f009c17c42bd804e2a82158c027146d029601380a4855b009c30642a5804e1f12151c02717090a5e01389888507009c281427f804e2f5a138c0270915099e013866c84c3009c13f425f804e311211ec0270921057e013815e843f009c5dd421d804e15ba0fdc027184107e60138b4883cf009c26941e5804e2e220f1c027173d078601384cc805f009c01741d5804e0fa20e7c0271415070e01389a68373009c1bd41a3804e16520cbc02705d5063e0138ae28313009c2074177804e0e3a08ec487023a04de0008466823b1124243842681df009c02f8435154a11aa055c027091e10ac2118001089611241f18c43081e178c338867701530ae45b3409989822be204ac08d188d024e13b82bd03f9020602d81cf0d0d01b6004819680d3009c073800f089a155421a875308521dbc22184db0a36290a013c027003a008403481e703ca04b4553406b891e2be4000842680d30c8c07781e703c201a400080a880d318e43218069094e0204029809280d30c8c04a802703ce078c0f280ef0156026409b8adb023a01a4036806b00de2072036c1e703c60794034887700da205a09bc09503ce078c04c813715b504f617d8c5c812b0c8c04a4137827a04da034c1e303ca22040f381e5115e01a4412413d83ce07840f1813d11a201a4422413d83ce07840f1806f00da20c2080c581233d025604a81e703c603bc0558099004e0084321840915962e6423b810104b6070c5de413783ce07840f18929118a01ac41d4101804e07840f28ab481ff09543ec40a78016044204ac02700422eaa040c189004f020407f83231626009c23681e703c62c3c23b847515722c6404c827d0201020619180ef01fe02045908b13004e11b40f381e103c602ac04c8ab908fa2c6433f813d02ee016c29389e3084610b405a402781fe009c10f409383ce078c0fd4027812a009c07784550156029c0298092814f079c0f1809901fe020459086430c72102400a88710949025607f8081164211540778027012a2bf405380ab160a10241fb8b1d053a0a4c4c640958156190c31c80950955029e07f8ab9004e03bc582845501560204590825b1632025638d81a30ce5009e0778455027a268c1ff83f7004e0e1c0748136810303fc20281e703c60ffc35281b903f22ae4008808100ae1d2c04a8093060a11b40538319161e2bcc0c78461162a25bc589408181fe07e455c801100a603fc0f381e30102024c0ea8b0e83f303bc07f81b905b22c140e28af7166a2c240fc8af3043a0b220fcc0ff03720b6458281c515ee2cd458480dd03f20d2c543421d81fe0d6c0778b04831f03840c741bd802e1e52080c273020106e610e81bd037203fc587841908ee087e1918b12843b078c0f2850d022506e607f81bd0d4a06e455c41fb812a029c04941f983c2078c02d819081df017407741d781d246fa0eac461015506f600c875d000a03ba0dcc63f03c618e40f28113002214ec070875c832709bc0fe418980422e92077c40503ce10240f280ef17e210bc5fa417f85c207c2077c0ef01fe05fc00e8afc82ff007c077417b86fe0b5a0bac37f019d03be07f80ee828b11b43e840ff81fe00040f081e5028a03940c4814081ff0514072912b01fd05c610681f0828b051408d864f180104de0f081e302e903fe20483f7053a07840f28171026e04fc07f802703ce02cc000817b059a1d720bdc171026e30020b8c1e703c210241fb817081ff079c0f0840907ee03fc0b8c05f180d04e612a87aa81ff03fc31881e103c618e43bb85c30b82016c60640ff8eee051407f80e302fe05c45fb8139003617fa09cc0ff01c605fc09c814502e22fdc5fe80ab0b02064c00a817b15aa1c04894845b1196302a0c9c14501c610140f381e307fe468c56a89a308da11f460586770e360c143ae417f8b7616fc0bf4171828a03fc071805b0c72190c0c98411094e2ff40558ad50b0207840f1819102e21c0489486771815064e02a80110103079c0f180930102025207fc77701fd063e0f181e50a522c9a0c2c48f084d060e1088314828b060c00282c1080a079c0f083f703ca0c840c281448313079c0f08185886602d20c1c2c1180103fe19180fe82ff05fc0f081e307fe0fdc09c838700c606420bfc6310b2d05ee00180010c6207840f18639004e06442e141778c6207840f18639027a04e42e080e902eb016c0c94171827a05c409c413781ce04da09ec63107fe18e41fb813c827318c41ff863907ee0e1c2e08026815704e40ba80ff00b602aa07fc63107fe18e41fb80fe82eb10241fb829d03ce0784059877707ee18c439c813908120a740f381e107fe18e40f28001000a014c02d80b9050e0e142178433004e012c28385c70a1a1c14337842701de007c5d28bcf177105c60f081e307fe0fdc075892b165104f61c585c7004d04e659a8100826f18c41ff863907ee039407180fe82670d2c16a410188120ffc1408053015503fe1c291b6811f023c8f340a7814e040407f845f00ca) (ReplayFast.packedGroup 6 0x1061538040855f0abc14e43dd8bb61d0c32c83db949a1c5a1bcc4e7084d0ade70b83111c550a060e1850a84f315243a341818b6e062205cc18101721e4c38d86bb06861a72130c60f223506e6472860f0f3104463248a0507960c8205cc71b0ce21e4c0c083ad0d760d0c3758349218a2cb431581b907b609e40888261083e02e2130c2b702ee017c1ee80ba82231e4c38d86bb06860604078863b0c66044425383d104c109e638d8b2d0f261aec862834906861bac33882790e12117c088c79303021c6c35d834301e21bcc0088091152a044406e860884f306e438d86bb0f260d0c375862b223506e63c9871b0d760d0c0c086710dd61c1459681b904f20fd413482fb138109e63c9871b0d760d0c0c08671218a1bac319862b0e0a239459681b90dea0eb40bb837906060a020dcc8e50e361c143c981810d760d0c2df81b901e209e437946f5892e2a542e146f38c6618ec25346098e121c1430485c30c661baa350c2b90d410f6e1ed802e8d3b0ae4350863b0dd506362f086050311060638d87130e361aec1a4871b0ce619fc272818107ea1a820c0c79305f60e9438d86bb0ce619fc1a1817705661bd427285e10d3a06340c08b270de51a761c2869d14b2000400285f88deb1bac31587988d3b1a841fa869d07091bce2f0818d030216fc0888011094d1aae2bf8d29041e33ba2d5c6070b5612ec0c442bd81be0af22d9c1b30b6606220bac175054a1aaa2e8c06106fa0e542e882468bef17dc28342f585de0bd40bb46f188fa1bfa377c4370629198634686608dd30164009886b000d079e0df81e714b10256325878280f3025403c84eb084d18be25f84bb0032029431781e1085502a638d84270cfe02a43384145886e0512025c14f00951b9605a884f016d17f603b8419033a30d2025c001009515fe66c8f8504223d5a1a4c57f06921baa1e3c73d078e17f439d46e3841a083c68446a99ec633ec10b900a88c31aa42308cf88d5308341078d508bd73db47ba85131ed1153600f8cdc8a7737bc12b8d9889bb068c2da8224881f183c472436b800a1f0a19ac4bd089210d2179c4870311099e2bb833513d20b4a08ec4bb0239028e1818a1f0c72028c360421d85e60daa0efc1ab15d5077602f82668367142c28481738aa214840c4416b81be006417b86a882d31c04207410b89ba13ac05a402d821605cc01c8bdd005a05ac0738169036610d43b785070bbe09fa0d9c02d02e600e45ee816b01ce05a40a3844f0ede141c30585df031105ce01c8bdd0aaa05aa0b4c0e70a9a05540a1413f829e04fa096c1db03b205a2022c20b224500e60b580db02e601145e9810b005a003c09f8039025905ce0a7810a808b0114085caa9003e2e5a022c02d02162c0c4d4853b02e6042c58180fb17de155c5b8802d03ba053c0058be3008a08745cb8537041e045445582fb06222f32022c02d029e04fc00585570a9e011401c804a808b002c0ee81db03be113c0228189102e06cc2f78c2515a2209423b8bd88a77042c58185eb0a9e053c29d45eb805a26a20b9c10b160603ec0068007005a26a40a7854f027e14ec1818a1f021e05cc03e453b97de2f8c20884f103ba076c5f586e50a261b6445c88890bd614ea370c2fb05a51ade17b8bca8d6b0bdc16a86a983f20b4a351c0e101b632aa34dc0df004d151e2cc897889b70c6c17682d086c706dc29e81468383017c0e0432b87220b0c195879f06c509c602c827087471d1c3e68546838f181c26d81888233071c08c83a28cfb155c25f84348cdb120c12d86668cd703cc887466986fe197e16a864f05ad16ee37185310f45063e0018005031d134628f86b4855b018c2dd82ac87570cf43a441798d86006406f82d5022e0eac0bc8b5c833f13445038607092e00540c2819f085615d48d681888cb7095411a464f866e29ec53e8ba9005d0c1619b832107e20c12324c2cd1409190e072831d06e60b4231fc017099607fc10082b502ed18e600b8a24832709bc0c98247048a08045b982af096d18c61a2822c8c5f0064213842909b60292312c41b029e04b427380a50aae00640a783690096074c06980a488ff02cc23f80ba8c47027c1b4462188ea456a30ec109033118561ae8aae8c2316a44e7460d8a521a522fcc9d1022117de40881108be31adc75845dd88fa1db22e8c0e905aa307401745a380c2474415285f88b2f0ddc38583d705ad0fae6bd83eb1b1d0aae290891e84cb2f0c13282aa804f009c4da45958a562a521d1c3a30bb915be00184268adb131447c456981b6451a2b2c3e91aee3b0c12d8ece8a4f155c47c4503869215fc8b844fb986217fa26cc5e709c6062204ac4e701290aae26c82aa89c3174438c44d38aa2039c3b7860b028113363748229045a0ad450f44b7874a0f340bb44a5859213dc35686fa831f2be4621818f0309125628d8188892316fc5c5448b84b62304242c6f3046d11fe270807888cb0a7405d4461a012085c7b0442f99da33ec1708cd2884b0c4c1878cfc881f13ec36144099162083410b8fd0880b007c68843ffa0560b8483243f784aa36c21f7c0211ccd0fb61f58ddd06b6363a1f5c36106ba35f20d2c3ef123206921f4c3e904ba095477c43e99b0e095c6bd43e7a08a11dc81b42ab8556031a1f0c0e1057b006429482bc877b16f48e88c7b115903d630388f880fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf403e82228ef7005c418409f80160da40a783c3013e01222f1c60b06d1142686985090172178a311c6231e2a0f8479246238c463c9c7928edf0ef6210400f8cc3105e206a420c1bb0a1a2f3c661800d10630bdc418483f8c3e10d23bdcedf0ef63c92311cf271e4a3b243118f051dbe20fc107859502fe3cb241fcedf0ef7155440d46239e4a03b47938edf0042387c2aa876f0a0e14342ef8bcf1986053c1e1836909a2002c31183890ef6062241ec417086e20ee13f84349073143430f4835803e330a2f1c5e30b8d20c638881f90651209e2868581104d20be2aa882d93520da41ea832110570bf45b748299e520a4c00f8cc3001a19ac1cb8d808bdf169c5bc407f8bde01fc0da48278aaa039c28241fd9b5e36ac0fe8db6827702d4372813b000d20960108e8c9047008465748218a9609fa40fc0211c41206e0108e1e8acf0d6c2b348178b32167c78348119022205c8338ef8902f0d741ad8f46902340ac84e83611e151ff607d80f30136423a0a2c14506291c8e1378b5e8e072aec2ef917b028d1b1e28986b28d772b3c837469f84962ac21dbc3b716b9137e6798d43041e33721dcc3cd07720e2a035c4df09d201aa211c6c7222d0aae21182aa8cfb30ec035869e8897039c8a944238a36112c21142ab823a19f42d284bf055512562f3849486870ec437583fb06862eb21d8c6c107621aea25dc0ed0cbd0de60e0860b06f230921d8c3b10e4505ce38185510a960bcc25d842d02e6108a381c5510a960bcc33ec11d0b4a118a337c66f1bf209547d0466f84b61fd46cd45e1856a23c22e5c013142516ae0e0866f077d098638482610e0516367ee89f9206102fe08e805f038213043e3858d01de18142df80bf05be274c24644d58ffa045a246c6e501b211e41fa8a5685e712341794487895a16ac0d042ab855606221eec7c70bc2070216fc4c10cfa121c40b843483fb172c1f08dad1022369c6da86d9159207f440d84f513021abc29e853f0a820b6416f91230416292c328843709aa10d41ee87b69037172c1f08dad1022369c6da8b511ac2006c28689b308da25bc2ff8d7883fb36d42e583e11b5a20446d3801b08aa2e340fe850d04161e9440cc437149520462e583e11b5a36d44088db905ee448c1058a4b086e1e942868b8c9023172c1f08dad003636d440c85431ac20394003881d04a1172e6da88111b72172c15e8dad103635e440ec59b12de13dc236850d1455206e8e887871159206605787c9060e47446bc45cb8b96369a40bc54f031120462e58da7057a36b4403c59909ee0064286842b100b11b44a545cb9b6a364417085771302275c64241fd83fe07f42e5824b1b6209bc28a8da48aa706240e185530a15172e6d582d90b9636a400d89810a1a1e9421b89b308da459c6d945cb9302143423a8c2d1b5a03842e547c3803211344e9810518ad1aae22680f08aff1aac2bf87c3042e3f823ffd1ab1d511fe616b83a505a51fd612e82571b811fa612d88e88b4b16bc2d247e7892612240c447e591fa1f663ec836106ba3c0a3ecd18d1de11f368938fbc8f8b21640f847c3841a15fa3e0c25b04ae365a3dfc01f1a990cfe19f834502251ee607286688f630394327c0211acd077607681dc8afb1f9c3274453807a15f422947af9f9612de00f8d1485373fac2cc8fde805f0a6414d802f096e2d7a3d1c38915591e860bb81fb00ba03444a3479f84ae08da3ccc72906f51ad600b86b48baf10f42eb8bce814f053c053436786ce017457081768f27027c0254791804235ba0bcc2fb02f1041e0018001070222b42df810703311e3e0108d6c8e2f1acc357839d0e2d1e364dc810e8f130024509478785b2294c324418d8ae60632337c4e703190ed61da866f18b10e8e2fd855f07451e1636186770a1a257a397c0550e5d094602d82508f071b64368474d843a05dc176831b05a51b1e002913f0e9a02fc3638575098606223becf530eef007c66a4773803e34823b2c0211d411d860108ac08ebb008446a47578eae42542cf907e8eaf166c2ce908a85670acc34f4753803a33aa3a5ce8d01c63c823a4c0dd1c391cfe00f8d308e7b083c71a473b80423a0a39bc28d128d1cd601088fa8e63096c378472d841e05fa34ec30f0d391c96236896e8e33045408980dd0ee517de07789d28bb317dc08b45a58b4a06222bbc2e10e2915b635e86c30aee27a21f6c75920b10fae1f683eb1b760d7c6e644d983b617643a3441b89b2106c2b64679802e037c35a42ff85fe19e238ac21703e1135e63280b8899b14c44b5404189ae010215bc713056d0dae009836a88c307a42304347868e1332077c4c101dd020631680808e27046c475468781b61a1a156c0eb055905e629c817886eb0dd45b143c987922f920efc0dd03bd134607084d089b7039426d403381d200ca1c7c0e3071d1c1e02f80988127006c049408b85f6022a06bc00d01ad087606f821c838f17840e344d98aea136237ac5e30ec9107e30b841e807300e45ee434f80ba0d3a379c0e302811966006879486f3000c00280bb016a19641bc84788d3b0c4c7f4468781ba000c00287630c162c2c48d829b04911966002810b0d0d182612e87aa8b6f09548a0454986220c4c72a44ed84b64502253c53101710afe15f84ec88bf007c67343b987fa0a72195c4e301e212a2153c3b90655) (ReplayFast.packedGroup 6 0x10d2207c6490c450d4677183511e322254034887486a33b343118ee309e2103c00f8875198e039c0f6887c82eb188c1a88649123217bc4ba84f102ea3b6c4c78cbb13ca224c0f68d7882eb05d40768057114917be3118351123219242f788e311d7083c475889b06220adc7908069118523ae1f08f0291c713c48838881041e224c00f8bf903de008417088f104961dbc2aa85070a1a238c20c846d13b619dc33f86f511d5220644988809233188c771891907c23c6248cc01f10ea331c073911110fb224c6c246499d8219241f08ec68c9313c400f8cb90c92008454b4649a222224c6bb45ef81da05ea2a9c0e70aa50d46311891906a219242f7898912ea0384010820f13fe23c43b785550b02169c283845d096210d42ba8553089221f24c4c3e11de119262f784f10c9226244f28edb131e229c65d498f8aee10f410b898d90363ba24c4c4f1220e21de10789ff004223c441fc76f0aaa1604283845d0a1a12c441f464989e23b64396894110ed17be278840f9dee3b8c79e8021003e45044ef8cc704aa23020e1c0ed0bde1c6c05c82670a3a1af416c81f3049619fc43784e503860624207828086a3246431183510c9225d61f08edc8c933b8c07686491dd2224c2eb8d79222232ea324c88f1dca03b44a643518c460d4448c40cf81da1c6c05c850d04ce1af43248419019e11b41bb867f0ce20ae417a435181da0d441f0896b9de221f478c435181da224c1a8801f129a25ac1078bf903de008416c824b11420ca43b785810dea232c22d496b9182331a4a6c71b0172143413384190d7a11b416c8bdb0cfd246648c8ec51d863b547608ed106220a4c0108e15003e08242aa8cb90416027a48ccec10c463b3476a8ec31da20a4c48c823922820d2c12580cf06521d9c44cc7871da505ee44c817a928314ac05c4835906a0f0a49ecccf2222363249bd1111b0524ce4a4914c92630c1c369492b8a86286a442c8851e2124a626b892786962372120c7ef069609023c2d1471b1d0e9603e8676870b135c38d838513820e943c241ed80ae07b2491c5a7139d0a9e1618b41167a0a9a490cd892222332a48fc255046e22440f9491b81f6252c23b8d7904a24762152c2a502f5236e51688da92333b0c76782932282007c48e824b0aca2a3c65c41798a7205e448ac4a11455241e7668f3b1dee3a9c79e48fd81b64532478d1471ab923ae0df8d8a91bf0484662435181da007c4498351199244446c348b19162334246ec0b90a1a1064236879d046d236e79f8efd041e27fc8a38d8a91b3143428980b91df92356286851301723b4a469c0db2255234600c8cbf11ee386c2818006900b14e4375c805145513364a5898f171904ae00c85390256022c17d80df099a0bfc375444381da30dc2948aa3088606ec2a885c6919b083c4ff8d8d2312445a464cae91af9231e00f8cc4918b095c242c4850ccd230e00f8cce918344446c248bda28e3202422c84511770aec09048b9803e22c665e8ccb197e0a4c53948af803e3342026cec50622013416548ab80422fe471582e10aaa16547a648a981da229e88888a5912635e2451c4770831090e1258242914335748888c9c8d0b007c65c43338e520a4c8a086d10d0a08e41998208913f007c65e489d81363c1a1acc0211c5226dc70d433384a60d64199489b841207bc146824b16f9226602e82a4912f007c6644895803e331a449c47713cd223e23a888e91230b6436442a586fe0a9416a488f8832116c446c50d0b022f42444c34b0f2d221e77b809d1e752216785809d1ddd1cb63968efc910732fc8888d7c910335f400f9111197d21fe78486b91e7d21f610789ff228e35fa43dc233041121e601083511c4921de77c884f1de9219e4338ec290eb0084711472d9dde1cb477b48739dfa1ae4777486b804238aa433c09d1d9d213e0798350909729140f58a40908f007c65f48438a1a02e241ac00100ae053c03e810f022a26e4121481b882e143448181f088570b54169856d06961c3437c43af84d607ea023c303143e03c4023836682d705ac486407f801e053c1e180db0a7210ac4918115075e01fa0b8c2e102e1188e76f881b106a188c312c95b0c4a274a299c503078514b64e9850d0a6614b427a853d10751c6615d814a8a07113442343a985ee190c31f4367803614e438c89b282bf057c1b983668257037c00c808b0dc20bec3cb8539022a045c1d48a2b0a0601fc0954829886e26f2311cedf1e2a20d4421884b1e5e3c1431188291e5a213c4778e1f10b314f441648298c4603ec7978311184e3bcc7958a1d10524504798899704960d2c3b3484b9e2a3b2476f8623106a03ec793820f03e20b6400581210042387c0a781150a1a212430f82bb80960aec4de484998aa26a2421c8351dbe210c4258848909f150c477484b9e2a3cb4797862301f600347938513184e3bcc7959141120e2602424c8431e5a188c78a8edf14de10dc41a80fb0242008470f8847809626f442282bb85760ce4113484582421e4c09f4843906a188c78a80fb10863b2400680269087210c41a8f151dbe21147934843906a188c78a80fb0a1a002c17d88430dc12116107862301f6008470f91111b022fe416c82d305aa0c7418d89ff122e3bcc794815f06cd210e3cb811502ae0f2c420c14f064d20d641a8ede844726a41b483d50642)) (q (ReplayFast.packedGroup 6 0x352a396c96d12d219ec4b845f78e221c5c396811d03c217da396c0211506048238bc09b02411c4e3d081fb15211c4625f85b50ec51a4e010801f1d3e0f0c6a1464ba11a374c1078c05211e289c01084c1038239d42da87810fcd0dfe11e827106fe1f1a324d0e913f2413a2f1d12706b627e43cf90ee88d742e44fc903286ff0dfc23584710b73026c2acc011184911ae315815d0f12114426083c79332214a1bfc49720e21ff43c48a2685d70dfc430916f076a303a171c5b903810a0e2dc82e308d6310421984bf05050b8e2a5890484b3188c0ba80a9009a3cdc7a583c7003e252c665892108da11dc4ad8f1c809b188c153804d1dd63b8c76080a902ea3bb45f488370fde28bc1a582591db215645af8a811db509661a5845b12360d742368edd1db6256c16a8cbb05b21c52026c2a70c4602a402682591ea23d042cc82e301f62e34790850d13a6230a171c2e31dfe017400f8007199e00240078d8d233e3c82171c20f13fe007c49e425985c6083c010825905d6001407d801f0bc61c5c2e4872c8bc703ec16080e518e223ec64e89d717190bae107801f05d616643f785c38696297c5af42eb91c2334212cc20f00420bac2e1864b003e22c44e9850d171a3c0412c8f128b8703ec00182c118e2133447d42eb841e008417585990fde15841a5870d08ae22e45c6850d13a61f642898bf91782236a22bc20f0e210bae78089ff0f090b8e7a182eb1dee0b8c4ac89c885d73d0c149823906960d74784869305aa0b6444a81c51181013615380a91dae3b540268ec3003e256465c8b3111c1013676b87291d9a0a4c026823906960b044ae82eb0f2e0c1c3c18ed2854f05d477080211c420a9c0728648854f05d47658f331dc2083c22b8ef5003e170a054c2a70152178a34bc0b91dd1178e77383c78042458a054c3c702ea3b8415380a91dd63b6c51787130a86186c1a5875a878f188c15380a902ea0f1c2f1820f000a192407d86970e2e1cb401091890b93265c2e48a408e5b007c42389d30a1a3c4435888d08e2f083c781889b00420c443a546978c961a5c0108a310526450442588cc8d2f083c4238eef089a27fc46488848c9703ec7818ef100420a4c8a0884b0e951926002889d1e2e008449945e3854e05d479980fb1e323d0400f8cc713a6143435889c8881f14e405c43c7854e05d476580fb1d8e02a476280051daa0f1c00f8cb913a61134286899709ee13d41a585810a7a09243858ba108690a9e153840f1dcd170e4ff8350881f0a9c0548f0d054e3cf4768820f02fe3d242078f1d0d561f5a207c2a71e7a3b44107817f1e92083c00f881b1996008421b88451c4d0fa636c8716854f02a420782a707d23b6c771855980ba04848a68cbb131e3b721f4c2a7081e02a41f4855900ba007c0908cce8ab3083c00f85590487265c520834b051a090c0f7455991c232fa22bc01f00ba237a1f4c2a705c7007c4708cc6854f103c31180a902ea0a9c76d8eeb1dc63b8476c809d1dca0fa41a584d71dd20b8436c85770d8e0b8c4c043e9a23e08dc774824b04aa237433f8d7909423b72153c40f01521bb422b820f07d20a4c11c91410412093415381f087d3083c0ba8eef1dfe265c00f8873069632f426b81ef22220fa222bc0a902ea3c247a08907062221fc165834b09ad103e7608ed5078e007c4708cb8878f02a4762831102ea3b34765862310ce0b2c1a584d71da62d4405787831c2a14f4393801f0e0a1c2c65c871d0bc6170a1acc255126904ae28686b0815304ac16081751dc63bac7608ee101523b641ac800511ae03ec43086b11dba092c286893b13a632ea1acc17b1db102a609581751dc23bac16080a911ae03ec00e86b105c73b744eb8cba815304ac7758623013a3b947718ec11dce2cbc0ba8ee10152082c10b835919763ba41718edd13a6113428689bd0d62385a171c2150426144c6168a6f11de106421d8439228607ac171864b08e6115c11a83c70d0502a67718eeb13fe35e40548ee914961a3c21b868b15d23b740f785130ab21062054c94d1dba005425080a886b304ac7608ee3042e32ec1058eeb0c460274772817509ae253438d80b906ee3b7413386970d7a034417a4351926e3312095c0df06a2103c107801f02561cb432483591df51cb61bf871191ce0b52324c021041e19241078293127208e410488a106960c1c3f046499dfe386477e8cbd0bdf292c21b884482570d44095840e86b324e4490412b82560d64107896b03de25341f4850980a62a22207c2c10eba188c1a881751e66103c78c8f41003e331c4e9844d0a1a1ac44228e22881f03ec00f8cc7081e3cfc289841908ee2302207c0fb1e822534443835986fe1e5a1a8c2c106a2008445943518c463b4476a8ecd02ea05ec4338ec30526008411c8e1506961f8416a84d7113105d61a88623081e05d41ac84f11db625d44c78cbb13ca229a1acc175081e0d443118975115232ec21e82170bae26320bac3e102ea0d4420785ef0c461c44324850901c2083c0f882d910ee224c39688810622290400f88bd06b20a3441a471191563c42284c351081e05d42f784f1004219244a485088c9323ac78187e5132d142631185950a5615442aa850910f117be1f080ed06a2103c10785ef12d6226c18388e70e2117be0ba862301da007c4498021114215540dd831f1072) (q (ReplayFast.packedGroup 6 0xd3c11582c100a2013c1ea8ef505d6227400f835087ab08ac2dc822b0582017c028804f0f8e3cdc7998717092508ae501822a812316fc4c8890901220ed2115c2e304550d3e05f8f16845701440278f0704563bd41758d8300be07041ea88c685d709548a08f368457014402787b9103d013e501804e844f008471840918706285411f80b101220652027c04f047a013c138822b044e0f1c1fc42278d26013e05f8a03044e08c4027822b1d8e1f1c768846d2282106446a8564844f02fc501822b009e271476380fb02421a12027c0bf140608ac0278d7f01f6017c090801f1901013e02f822b009e095411391411e39089e07d81210845013e027822705d6083c0f742eb84563bdc78c84971129089e260822b04960974113820f05d63c0c7788f1b02fe0d3c38d8f1e85d7017c07d82af093e0484286801f199a02e4664422783821f1c02f8ef71e760d3c1138244809f08ac027805f05be108a027c05f045613041ee87c703820bac2da8ef11dee013c1078c25180a002c77c8cbd11b22f3a083c06301d2041a248c01f190d117e0108e708847095400f914119950ed61da8990820f041c00343b5942a08fc1da84908457117c11582710c76108a22fc4f1045609c431581d100a2117c02f815d09e213043e386e5010e443c04d89f288bf017c549822b89e208ac0e880510bc627e422f422b8bc607042c087c7098201443bb822b09c615f22f1c7c7098207042c085b5034615f621a853d09f1068e22881a285e71c4417941d180be01440e88f7b017e3ddc07d8575824215ce00f8cd688cb02fc7c141d183a201440ae846504e202fc1e389d888cb074402f805102ba1f1c26083dd038202fc17585b5009e153c4ec41d180a205740e8827108ca0f1c2a6446584e203ec315805f02ba443c3e384c108da11920e8c05f00a205740e887c709820f740e082eb0b6a013c2a6854f80be04820e8c41100be01440ae80fb0a9e1304157801f1f5e0744671454f80a203ec208805f02ba153c26082af1f66074422f454f8a9e0a4c07d823906960b5c183875b0a7a1f1c260846d1ef907460e085b507ba1f1c334805f03a2099c257454f81f619a402f84c103820abc7ba849f0a1a0bec3cb87010d85137628680b90bd50bce1798486847708ec68d44d58a1a13cc26a43bf81be19a219fc5e31b910b7e06f812084770f0c73b41e1841e301209ac04b0785030600582de80a3057406081e100ca01441388613098208f41e386930afe04d400f86cd1a5634a42a786ef086904d60108a931d1501460f080510f8e02fc09a857f0456122400f8c8b180a34aa115c0bf03820f7426087c700ca08ac25783bf016e107c113834f04761c1209ac1c10b021f1c0f08065017e0f7426080510e2203040ae80fb026a062427383bf016e06dc20f82270ae61c12113c3b50e0229f209ac63b045612bc24680b7169e153c0a881fb086a050c19b85750be101460f0871100ca05743e384c107ba07042c0833f0fce062426e84e7086a0efc05b86e5036e04d414c8051044e0fec62c8a7d0ae70d2c0b7433f80ca02fc1ee84c10f8e18ec22884af01de10d45a7854f0ae606d4389833f1375125e032857c83c3078413880c102ba192c3e3823d078e125c349830d003e3a9c695469381f6451a325c1e100b209c4060815d047a1f1c26081c1092e16041e386e30c9640f481c9037206a20dc3778eab1cbd192e236862b01f6443c232c0870dca153c7be43c7898218ac3c48451078d0786060846500be130405f81e10bee007c49c8c8b192a326407d82af052627e464b8239111232222fbc01f0b7735442db8c9083c31b8c00f85ba817f07042da83dd09821f1c05f81e10869178e05c8dc48b7707042c084c100be321c6028d0b0e0e340c15784f71086343a232c0c102ba017c3e384c107ba07042da81d10312114421a80ef0a7a02fc2a784af01721194010857d1d1616dc6b3457d81f60482232c0211cbe23bc73542df843a0bec3cb86e118ba0ddc19d884084cf02e438d8267226d0abe289849e831b036c22340c185c6017c15782df05d61f1c0c680211d4603044c5418d831a449c1bfd14104aa007c647418d838216d41ee84c102ba07440c48451086a153c4f58021228209546b5404f8006039437284e7091a06240688451086a0634027822707e62ec423242eb85d61f1a16fc2af05be0dfc11e82710f8e11b424b857d216a43b4079878916da351a2bec497041e18ac0ae84c103820f542be910f010e4494372828d0a9e10d457685ab860e08222bec2c1224e450412b91af12a90f5626080090f12444c42b437fa1ce413c5308ea721c90b7e11e86690f72184c00182c100423a143358954855f017c1bf87c70c9615f40ae84c107ba07042da82af05be07042da83dd09820574235809b0bc612243f3848d0a9e054421a8143028215d41ea80b906420c141fd85f0855f07042da83dd098205740e8818908a210d405f871708d50746260844f09ce10d41df86e5016e04d40e882af00a115f62be80210ff6007c0908d468afb1c44325815d0d2617dc260849307ba11c416fc11d03c20b7c2464493898208a4388809b0b5612242498b4f0fce08ac24680b70a9e05440fd8435028616ec2ba857d0be116ae208820f176a13041ee8435095e18ec27285ab083e0e4c3968311003e) (ReplayFast.packedGroup 6 0xb641708d3d01721c6c24d81030ada050c38181b8867f013c02e801f024234da166c0510c960b34443820f067e0e9401083df003e081420582d905c2092c8a38d67191637946f4800b029e127c05c85ff0f190e9619f864b1b7a44440e8433f910e083c166864b00a213c4027833f040a00841ef801f05b20b8420591470496124464983a5192d124609085eb00b635bc4948d72874b249c24f433f8042221c166864b228e358c248820f009e0484422805b086e02a44bd8dc514de07c46e4833f05b21c6c3bf83a4910f192c4438de32222226e00f8d28910f0084028864b040a0b648a38d6d0bd62952166c64b059a013c44391471133007c646488780a2013c012911110ce016c054835b220a21ca166c64b009e0b32325c0210c960144443820311320744101847710aa007c102841905c2137e28684de9133192c44382031132397c0288203041e019c0278c05040a40dc16c82e10016053c090884503ea01f481d81150efe19fa44cc64b08ee013c4b781f50151221e10184571cca40d423b804f12de02a400585fe8c970084027864b1096007c2db8d3a8c97221c49c888700ce013c7309031208e2cec822804f004a083c02882c109e22114325814f001610dc02d8a6f03e2412416c838507e23172443c04f2086013c44348959baa444468d488d9bda444469b48899b864444684405180420142299c05b11f901460288533110b01748a6453380a214cc00f88e102f622068a38c888a6701740bd853310fb007c0908ca490ef297c11f4533809e05ec00f853311c2345423b83828a6705ec4708d16870725bc22d80a90b0204f61c1844080a3014409e8533222e21dc73b89391ac921de1019117229a140c3cbc01f19111b0e43e8dd08a6704f40288e5d0a661b0a09ec05111021e5c09e480180b6453a3cbd117009e20041ac8d6d0032221460a87969003013c43b8801127222161079117003e116c236895b03e2325416c81332209200688b8203229a140c52a413d809e200400c8c150152166c00f813d19452006442801f009e083c2998d110032022c2ff8d0f015225bc4008a4a910b45342818456910301444428880910f16dc86a4885809e445c4428e93127235a2442c885222e013c8a6801f0a063232442c04f04aa007c8a085331a752206028804f1cc2013c8a685030d0921fe00f8cac90fb16dc8424879803e34da43bc5810b3602a41c084408f2f166c0544457803e3422166cdbf047744443424051847601448399025041e451c4ff8dce80a3014400f91470406378c6b38deb1916083c00588450bfe10dc52582cc80a3397c81a903d041e074481a91470016053c42285ff00a210dc1baca4b207508ee00f8797009e0dd411d84570152016c8a385798242322222bc59b228e375427b845b2286083c209881b1bb108ee1ba804f10ea02a402d8457127208ea22bc1211a010dd62bc845700b622b48e8838105b20bec1ba81211932325c6168c9086eb307402d81ab0e5e0dd445f44578af2013c054859b10ee451c8a182cd1932325c04e826719250b368a3821d001603046b98e05029e211422b843118ba0b340a148778af2451c3898c87108a030421b8a6f1b9115e623b887700b622b42bc82fb024203dc6874877809e02a443ac59b233d1e5e02787972062451c6ef8255228242a23cbc01f0f2d21860908ca88f2f013c3cb80a900b621848a3886782423232430c05b0c9609544d581211a2d1e5e027886110ce20e43cb8875228e323243ac04f10e744446f84797a20a0d2c3cb48399072345a3cbc2d505ae1e5c16c8a0517f21c3452390d690cf192c0298dbe90c30574430804f208e24e486a4861809e16dc8138e61009e21842db8d0490c30874033804f0016053c060884518ba10dc16c8a6f038a412242dc0fb163d215e58380e518d5214e4fc904089f7007c69a41098bfe042427d484d803e216a425c04f0d090d8e00f8362902b002c02d81ab1029210e8888dd2908344446dd4839a22237422bcc255070211dc2bc4835a22237023fdc0211ac515e68cf85810af206623f0cc950ad232c23ecc46d08ee21346e947d785c208123dcc8a3111a467a3d0c01f1a7d1e1600f8d2e8f03007c6874777803e34323aec01f1a491d2e00f8d3c8e5b451c64c4725803e329a1a7c01f069d1c5e0108e9a8e27328c8888d628e03008472f46ef92f24192361c01f1a011a4e00f8d168d0b007c682464b82423412309c0211cc117ae422800b029e10dc5118114840b0814163420384aa27fc1018234840b08140f845b98832105c27a85b909ed156e542855b0fd916e62f985cf0abe133c01d45658242350a26fcd0b0172343a24fcc3d130a19fa24dc3831822285224bc0db1d19124e28d855282d303242ca879705f605a20eac52903aa126c0e7446591ce0b4a211c01f19510f5629489d2875715541b4408b81161b841d580f086c70084651434f804232a2175c30706c50836392895a83a3007c6814183841a137a09ecad713a5024635c827880a3087409e404f85c6013c028809114063b2a048c04f00a2060c04889f91f4d060e028804f1ef607440838eca8123013c0288f6d01220bac13886131f4202fc1e38f831f463e7c66e843d03050bae028804f08ca014402783b51d960744032809b0457007c0908cdc80a3280c1718051009e)))) (q (q (ReplayFast.packedGroup 6 0x410c02e801f004234dc1e18e928213008400f80cf020605fc084815900ba2784003800b088e453469488931921056662f88891a123994034876f020240d2084c021003e413c6a18e9f00ba0f0a067c17f009e040c08490c9019e0084749876f0b7a02a44fc90d88213040c0bf815900b6037400f80210aca16f434a810d021232b20acc103019e05fc02780a906b61d7c00f802102b20a0449184d10aa6155413f8595086a113c6a94281932e43a20acc9e1195a3a7c75783d52222032474381011ad9040e140810302b2013c173892309a2154c316801f0ede155413f85bd23620cd421a850d086e113c20b8d2485cf0b9c08181590042013c730805d003e2182081c2e705020564107804f061a007c3b785550b7a169c2d891b109a2165413f8553086a10dc22784eb070a017489d80b702060a342d58142870b343c5258d108487083c121430d85ce0a040ac8021041e033c00f914703e20b84186812107aa017472f88930e250c366518c7f196601744a0914d195e215465342e785020564010820f019e013c00f823305ce1dbc2aa85bd01520d6c3af823704aa451c2ca8e108467083c11942e7996a44444ff8d748503056410780cf058205fc0278281003e0c34232831103e20b6417083851a0e07d417343858b860b2a173cd0720aa451c0a7800b108a113408a8c5d206614341f8838505cd1196186801f02b205fc82b88e11a950c3600f8159041e033c0bf804f061a08ce4cb840b04662902186c30d0152016c0908d4a861b0d6c11b8255228e37fa140c1590042083c0bf801f1956451c0908d6b00ba27fc7314159804205fc1408a8b000a083c06785c902b10b3682a80b920a10a0601080cf02fe25241ad899702b1033e01080ce82d324e484640cf82fe255c1408169059a033c73d85550ede141c84b858106ea083c83b919f08c9033e0678ead061a35c48888382874b1d042a886e48707007c658430d841e27fc0bd8e68819f1554283850d06ea0e0c1d2820f13fe033c6f391110619033e1c1820f13fe223c067801f0fc1033e10791111c1a382406785ef1c150e9685e88a31c06444400f8d508707155428383750ede05ec81c81011b8e44443bb42cd82d205fc8488169059a05fc1ac801f1a8e44446fd42cd82f605a40bf905282d30b34107838302d2450412a833f08e505a61c182cd050205a410783a508e711948a38d6488cb248c26885690aa612f42aa84350b2a376c21b8a4b1bb10e961d28e5d00ba21f21d2c923041e13442a985550ede09fc2ca83350b0210d421b919f20f6292c83c43758ede169c2aa8335092505a61c182cd050205ec10781691246451c1ba8d631b9215542688dcb04fe3aec525437582f6083c1ba83a5003e328a1d2c3d51126397a1bac92302d205ec2aa876f09a20f842c0827f086a467c21b837520790e0e166820f02fe0e0c8a08255067e210c513433f85260cfa1c1c2cd02fe0e0c814805d0242289a1c1c17f02f6398c0bd817f20ae083c8a38dc1180a414413390551496007c21b88451a0d0b36140817f074a0b34232838308e6451c6b687b9003e3a1c1ea8cac88e716dc2aa85070a1a1dbc2d3914709a20f8441e8de288cb05fc14083a5059a0a4c8a3865b1bed0e960bd908d070739dc3b78581003e225468d8069233e41ca166d04f1cca1dbc2c0801f11123424034919f20690a060bf804f10ae0a0400f82cd009e3a5c2aa876f0a0e169c69d851f0aa6113c42242cd82fe013c8664281859a05fc0278857050201740bd8007003e002c68b428190ae0a0400f820f0526450412a8839067f16ac232428190ae41048138e610aaa141c286876f0b4e0af42689031050209fc5e78435089e3412166c17f009e215c840817b2086435400f85b7111905fe01082cd009e0e94166833f070611cc10780fb0922007c24b917302fe1aac45a449781b63a2a248c59b01f6000c4c9845d096213e429e8435092e10dc2b58a4088e703ec546840f8b36000c4c943a581ba02a21c1c2cd067e216c001899511ed0cfe166804f067e0084519820f01f605fc4ea8a0d003e036c3558ca8867f013c3b082cd859a2214028c33f041e0b3402883a50706080c1ef8205003e0b8488b8c97081e324a1c1c2cd222e0e941c182cd00a2013c010801f190e328c00c85ff0152166c102845b09ee0b8423e84de874b0b34028804f229e016c0548c4b059a453c02880210d56140c3eb8e6a87070b3488b8051059a0cfc1c1820f009e0e944ff8898874b212c1c1c04f229e016c01080a907060d6c882893910e50e0e2818e60867f0b3419f9117003e16ec684433f859a453c01091110a0639941018d6c859b0e9419f82cd00ba01440278473041e007c01091470242322c6538c0507060814695846d05c207bc3ce8d2e88e70e94166805d0242226a1d2c2cd067e1244010801f041e0174027914702420e9463f847712de21dc05443a580a20b3419f849100ba013c107801f004204848a383a515362a643f081ef049608fc5af80a90696166c4b787db0f92265c27b846f08e612d42ae827889230b3402e914702422954166805d02420cfc1d2802110fd0e9623b804f07050cfe027833f059a0174090875c867f451c166805d009e0cfc00f8866867f0b3419f820f00ba0144278804f003e0084003812110c234ec59d8d3903e2) (q (ReplayFast.packedGroup 6 0x369a03dc0b500f639a472a8ebd0106007c0868cb0810727e4713407b816a020c03d8e59003e043465a407b8106470405a807b02020a4c02d801f220a29cc1a58159021a32da0acc0eb0b7a187434a4101803e0434651407b810603ac05a8e471c9639440808e570db201ec72d835d070a069c53a407b8d2a0b8c2868e4d0832233c23b8e2f00f63582080ce4b15fe2bec07586a5055a39344278e53092a396c1ae8729070a29cc11b86f90b020a5414783a109c2142c405853d0d3228741968a74810702d40418e2b1cb2312c736408382b20c4404189f90526388c00f8c9d046629040058a391c29020e0ac80830622397c7328e6b003e040450b8e6e820313c41718e61015e14f4545850b02021c4a041c283010627e414981752282007c520824b193a082c8a8408385060c4470c8e5f1cc20b2c163834b06be0b6400f8e6f1946033c7188b6f109e020c73341599c2e391c7258afb15fe39441ad8239059623a414a828f0612092c16482d907321afc011843d16da11b40ac8e57223e292c717820b16ad056670b82831c9a06cc4278e5b0cfe394a05ac0b5213e05641598f7f0a92008480c90090db2287480e8a5b0a7a29e20acd09f05663dfc2a48021143a407400e815919f10ace7bf909f0a92008489e8ee6816b02d41598021069210cc7f480eb0d2a0b8c2868ff70736106403684771b6d0d261ca8a5b0b7a14f41d842b3886231f205ac0b50566101c0108349203e408c775840506be447c50e801d1eca109400680e11849101e0108407203e3bac1ad875f059600747b2842509df0034401440780420b8c27884ef080e3ba40ba86231dc600743b58cbb13ca14f4006910f0a1604046bc44ef880e3b72159c0b5056610c47e38eff1c8241b2218c0b505660c4c01084308953119c0e08a07091216bc2d2848d0a961b72228c0e1229510c62f58fc8856731f401082e31f8a3efc7dc8fbb0ed614f407091470a1604046d240b5856602d42188395004210ce8118a1d003a043421243958042016c1898a1d072910c652d85bd02b214f41d883d0816b02d41a48283004210168118eeb1fee0d7c539859f0b5611721a4c0210626101c50e8eec816b02d41a483d180420e6e00e8cfc869300842038ab281a30e6c0dc40b5869200847758fe905063fdc202901501721474291827f0862001427f88e5187a107c1e880b50176034414e4431a22236dc8cf85810372142a202c0f322221fa46db434980420a0c18984070c360b1c0ba8edd0c460d2c16c8b6f109e020c77242b386920acc2028c7d01d60c4c0108fbf19d63ee47e4843d082e298c3bc440594b616f429e83b1080a3f1a1d8c3130b86186a159c0eb00da0ab415986131f750ace0108fb9112636920acc0eb02b20ab4036805b14b616f42a58551086610c40dc81890952034c05b82b309dd0a0e02f84c103820f7423382830b5e1b9427385a50a96147421a84510af6123450383b0869319f41a4866f18f90d2663e83130691020e38d80b9187a1af427f808286930384491800b0a56451c2fc82c70692258233ec0210ea519be5b5861b00422922325c35f0c190b9e17380af0ef241aa31bc15d0fca40fc818860d8b3e1fba2f7c437089e105c28681ce8bd73efc7e38a171f89068e21a85af0345125652d85bd03710aae7fa89811fdd05ce1558173023a003c2268435085212fc24a45d98aee3fd22e8c0650241022643480890e6517262c087ee8b870d2c31b40c99c8e03241468689096202b43b18e170b0231e2064ca7b06961fbc88f85810192395a294cbcf19e10eae71b80cf1c99055e74180f31d2904160768157020a0b4c021832883ab0384491860d0a522a8c54a83f10bf2152c62683fb22e1072e07081d4813f15541d589a90396027a282c9790ef2160429e8a0f0a0916ee08280a08b6704442b640a183fe028410041b183624462022c2d9008906c60ff81b1040116c62aa876f0376260c1d580f48b571a0437e45a9803a34c22b5c52b0b2a152c0ec82fb1a3d00ce1be80330dce1faa2b2c217087a206a03dc01300f5140e23b8b6c89d73f2c0348cec89a3039c41f449f862645fc53c449788ee1d621d1c4c90745060e0f48182892708c433742a9891e2b9204ac2a901290ba61a282e884cf037c133436786ce287a248cb670cf911ce072874c81eb181407a408b81be022a023c0470c711196247867683b70374397413f81b604fa0ecc0df0dc1033e0f480ce82230cdc08841a583b606920adc1d902b50fc607085d8833703ac0cd4395803a040c67f43858fde3962186c0330ba20f4c1ca42e7a0c641743bc90608367167c569419b8b6616a40d9415981d616a45bc411b88ea23144bc40c1819e066c7b680c11ef63e9c1888fa316fe2e040bf805d02b2046c1738d9b061a3e0c23b84590832116c25985cd082a0e8c36986d50c9a1a04104419b819e3e9c0108e39019e03047bd804f1f4627e4054817f00b607241738d9b061a3e0c23b91050336116a186d14f0a990b9e0bf80cf22221532060c0cf02fe05ec7b68fa71f4603047d2910506960b543c382d68183033c0bf801f19ba44440608281801630520bfc0cf009e05fc01089a482ff033c02780db01ba02a40bf80fb004238d400f820d193d05fe06d8159819e145a084c021193d040e0708120819f013c08180cf0212) (ReplayFast.packedGroup 6 0x72c03d81c304ca0a0c136805b00820a1448f828f052b36d42eb8dae851f016c5448040850b03b4678889315123212141c56b008109b60ba826d003a396c72681b31ca909b66788cff036633e2132c07b05e1070e03d804105e209947268e511942223c21e82171ca6292c0e18e5684cb01ec1788041003a0992135c54b0749099667887b90a1232120e7cc97015e32420e5ce4700f61d4a0dfd04d1cc2217482341b59b9a358c42e8dc680f701ec0da81bf03960104076911113de069c01087b91c6d072e02080ed2222072c0d380ed0042073c49c88931d25073e6b68bf91ae20b6436491048397069c02080ed222203b43fd88930c2506fe03d804101da444438089f30c9e27fc0108294836b01ec0128041036a06fc0e581cf123e108412d848301da245c8a0850d037604c411b8665082a14f41a5826505ae191c498421d80423a720e7c041039e38c47b88317122e1ee42868f6b0376079c7b9853d05cd073e1f7825d0906010407688551126199c83190430e1e079c82f41cb85c6033c1138421013a00841d541bf836a01ec02080ed0e020d644f941b580f6010407691110ff627bc3c883df041e1e3a081c77914da071203dc07b0206069e02f82b2820701040818fbb1eb203b488883591b55040e020810305bd04167dc891f1ead040e02080ed020604143dc8040820b3ee41ac8f568207016c0ba804101da44446d28d911b5236cc0d98db9008203b48888daf00b600042b581031b6a0b644c0850d039e07c42f780d314d101ee020807b020a055e02f82de822f3f047af891f1b6103ae1428fb91fc63f847f28feb01d61f04346879913620a3415f80b6820b03b48888fbb1b563fc47ac8fdd124a3fba05ac25b04ba3d4a03dc04101da444403d88930169040e10e8923036a03b408b810518b902d64478db080f73ee47f18da91fca3f843e086f0808301ec05a804100422ce203dc1d500f503ce24684e70dc902b602e828f09821f1c0e083dd0b5e02b425780d30dc902d60208e49008201ec0ea86f6808302d4020807b00ba008400f8103196902d6020807b00ba055c72c80b50f52064a05ace59202a02d40798ff6816b017426087c703820f7405a40f3a01a01740798fe9051e0e6a079c0f3143224ba0abc04100f63d940ab84c105c602b481182831dd6219480f415780ba072c7fb8fe901c2111c064c8931b6d020e0099156808301ec04180c9034e055c02040b58b5e0ab43728297016a139c2574157862201741648157051e006c8e082c705b2203c89180a104da082c03c83f30e6e29020abc311003e0b2c163834b05b2055c6538caf195a32c465b80f30f3214141468a7b1951055e1a5800d184e47045b7820104da09ac0fd8a7b02ae06fc07986211d721d6471241bf9d1e0d7c70e4041834e032403d808300ba0cb40e5805d05660c4400f82cb06120d2c0df824916be0a3412582090692391471f8e371abe1ca423b80750da2010420a4349841e0d22196c07b00ba072c03d80c9034e0c44041805d05960d2c00f8309065a0c2c1a4c10319590cb671e8e451c7e28040798e150a0a0ab471b430b841e29040f7828d18e90c260818ca6852b1cf474341a78042032603d808300ba069c72880c90566393402e81cb1c9601740708103088e32842818d608193395472d87291ca20174729868d0f320a3434184b1017602dc20f82bf0192114471740c99caa1a34394805d0462072c72580c901e62cec72680071ac211d40438a5c834f01ec18981a7052a1f2c39142b3898202b4254429580ba0c4c163810305661654295853d093d079e26080ad0505069e0d3807b226601ec02e80e10206111c00e8cf519f2334c67b8b3b1909072e070914c834f0c4c041807b00ba03848a682cb069601741248feb1fc23f947f1828d0f31020e03d805d05c6072c01081a700f6072c010808303ce0a54164c9ed0e450a5603d81cb0042033c02e801f0206327a0f3c0cf00ba11444278e3c834f11441d54083819e017404181a703ce064c00d872483cf033c00f8c9e834f017414782c91c69020e04181d5132e0d2c00f8b5f0d4e32c40d38cac810701740418e88839701ec17181cb052a3944726884f1ca607546508bcf16da143423b80b91ac2395c0f385771c5d0a5614a81d521610b260068192852b0c4c30d82c706961a9c0ea8851052a469c60887230567007421741d580ba040a0e5c05d0396392c041c28f0105072e0ea81ca852b0b2c1a58b5f0d4e069e125828d034d0a3e226914f13a6148428d84fd107507561ea808283973f847f2831305960d2c5af86a704960a340d38fe304de30447ab830b1fcd069e346837b135e198a0b9c39b1cb105667f987291ff103ae7f287291fd502d602f84c1023a05cc0e0823d0b5e123203dc3e100f5020e00c81cb03a901ee03d80831cf639247388e5d016a03ac8e0801f194a01b40068d650b6e38ca05ace771cf639fc70d80b51cfa44148a083610496007c7408ca505c6033c7398e33001a213c73c91510402088416c8a53163502d670d82831ce639ec73f81b31d0239ec88291410696092c42787671cf1020e03d8a67004202d403d8fcb01d60ab47e6801d19da01b4041410d8fca441205ac02100f63b6c7db8fd91f9602d47ed836103661fbc7e681018b02070205ac2e31f9a03848a380839126))) (q (ReplayFast.packedGroup 6 0x1dec0ba403d806615542ff838f02aa00f441d4089806600dc2aa81bb053e115403d815d0886260c0e985b0806f00cc26880368083007c6ab403787c2010401b84b7006e0224056c0330aaa072402d85ff071e1ef419d832107ea0f4c1e580bb0166259c5db4089806e0f84020807b07f2022400f83111a610226165835f00d3007c69940378066039c0348555006e115403d80891e0641ec83e9077036602b48124089806615540738041006e01a403d8089184e00343f28105132e3c82082c803132e40f201bc1c900b617fc1c787bd02a600dc19083d30165022601980e7008201ec034911108aa05d404480ada25600cc2aa806900f6039c3b78507063e260c21a862d08a6134a044c7e5015a265c85f903d127237aa01fc1c900b600fa020c03309a2115403d80330aaa02240a0829f037604140208442820b00cc2aa807b01923fac7f28fe91fce03d47f087290f0604144c1414187c201ec01985551fd63f947f48fcb01923f9c7f087290f060c1c3de864b1db9045e02e838f0f7a0cec3738320820b0c1c3de4089822e1dec0198555022e039c88880691b5211540448104822f07540198069004a01ec3b785811fd63f942758fb91fd21ca41ae86fc80f70b8c08b805d00f60504067814d08a203aa0a6c03301ce045c0bd809e828301ec17180330aaa039c7f7850706ea045c0a0817b0a1a027c29441419fba033c7c08c270eb901ee0b9811700ba1144019855501ce141c2868375022e01740bd807b0282033c04f89d882833f2c7f48fe71fc2233c2288f5680f700cc07381170aaa141c1ba850b0b4e160428e855304fe10d421b844f09d2138c0a68141019e062c0fb845b003e01ec695418b8afe3e1c7c283151f1105067f28fe11fc60c5422d820b0afe08bc51d41178066039c2aa85070a1a296c17180c90282188c0d381b7019e066c0c587a10066155417180e70a0e1434064814114b60dd408b81a7036e188c067819b03161d2c4fc8879179e34ec0da8d1683373e5c7cd8f931f320a4c4fc819b1ef106de019855514b60b8c0d381410192039c283850d06ea045c7f78bcf19e244440c58dab1eb2247c04f41a78066155407382e314b6141c28683750192050408b90431f762f3c0678d0503163daa08bc623215a42a47ee90ab214a40c408b829320de066e0d38980828305cc0a080c90066039c2aa850706ea14340cd818b0ef61eba0c5c00d1062062a0cdc0e70336033c7bb8f851f123e2c7b48f8d036b1b6414986b3034f224411c419b9f963d5c7dc83590ad236a20a0c0330aaa039c52d850b0b02141c1ba819b0582062c0a081b702e606d40e881a707f106d67dc8edd034f0d6c0b7409f813e00ca0cdc0330aaa039c283837501920b8c52d817502e6066c06780ac83373d5c7f3875f1f71050601980e70aaa141c2258141002e0f942dd418b905e00ca0b9c4d1006505663498fcc822f1634856410b94762c92076c0cf01d7007c66d40c9806615542ca40ad9ed227e47c6404183760cd428d819a8067010415e8032810f007472c4033806602b402080ed010e017422382df02163fdc0648fe8815b02b401980eb021603ac019817281d701040ab803301d601040769111022e1c5c01088931ae9045e0208f651f8e247c6db40eb806603ac0198f8d217e40f402080ed222237ac49c8fe88217007c0108cb48207436449c8df281d716a474640d989ce04da056c77b008101ee23e8c8a806701043bd804100f6021c019808980ba2884076817b053e06ec2ef830d063e171c21a838914ca03d2019c04100f6021c0198089061a05d40758041010e03b40bd834f01da02b42cf801f112600844bc8c7f196232bc3a2860c815b008400f8cb6811301ec056811700f601740208087006602b4076817b061a040c114808901b23fbc0ac8cf1042e25da081c42d04d50366020807b010e03b40bd8033015a0c340ba855100ba03642cf8759112611744bc846d09621b9415f810b1ac2040c729410b803a469c642810384e619d206cc8ed1cb502b606c8040810f017451084c1095a1d8c0d384bb061a16bc3d186e514fe021c27380ad08f100ce081804100f603b40bd8033021603b429e830d031605d2019c04100f6017451080ed02f600cc0da829f03760c7c4c18435071229920dac53d008201ec081805d01da00cc0ba817b031700847418e8f1d16167c3948779135a1bf2085c29f037603d4186898282070bc4075c04100f6036602e82de80f701ec02080ed01d618a43198635124618444e781c30b4a036418f40eb80f601040758103053e06ec07a851f04fe062421a84e30f8e042c0e585c68217016c56f810b03160ca2081c53d0a96154441081890206017c3e384e7055a1b92081c07b008203b48a3856b01d606d400f81cb021203b40818317123e073a081cc7f196e040c65841cb819e06fe00f8108836b03b43808227019e06d444981be838718d407691470c2214944e7848d0bca00041f840d98c6a010407691470c2214944e785e507e200040e187f905ae1e8c1dc838b01660fd406c41c391160e4c08982ed064e0fd41e980d9016503ae075807b022f334c00e8e2e81d7072c03d80410386017c26081dd0f36079c0d3808901d60ab402080ed0dca02f41329147022e0a54241813084cb33fc67b8901197503ae54480ea8387) (q (ReplayFast.packedGroup 6 0x265c522834b05b2135c11d8201208a2cfc6df412d81a6000c81884ef1f01043606980031f7613bc7ac40d38006034c0678c4b020b41341af89972095034e069808881cf1a9428982e105563fda069c0330136000c7dd88e9222209546d540c1833a029a044c0031fb900e6001803320fe00e40198fed219e214c0ae8089013e3e42044c0cf132e0d7c8684039800600cc85180030066433483f8fed0066026c5aa88e12081000e01c820d000500e601c800300663f3c01086251ce900e6001800f089a057401c8089013f11343d287d10bce003c02e814d052e12ac11284bd066a034c09d408980661f4423680890eb2466a044c03302a61f44236803308b6200c22c858120ae12c44cb8311086a14f42e140398006003c2268033011200e4895856f08da11643ac84b11f5243ac879900521ee10d41078311148214f420040398066022401c90531ffe034487940398066022401c895b08da1d645aa9058807300cc7ad80391f790226007844d0066039c0118f5b1ff600e47de912b0ade0584236850d2006116422d88cf09621604800843504c206e438686611ff900e6019875f0d564002011c0c1019e3e7a001c0230072000c04880890b3603ec888809f233e375a04fc8750122027c2cd914301f644446d38dd901970a4c3f98234813f166c07d919f108102460198c27029a1ff2044c02300663f3c044800500420f0c73a4089804600cc01c884308ee116c01980232122000c01c90291f9e210c006800708ee0a4c11c802102c639d45c18073086e02f4025406f81f62382001c0230072000c07d91110b360094037808910ea3652044c59b228613dc4b7841308ee369c6ec820f103501be8cf8894800700cc0118003205200e47bd8fcf019e1d5c4bc845b0fb2423a001c023006642447bd8023006601bc12582551086374c00280030196025c236845b1f9e033c3ab406f806645047e74039804600cc838803900de053483a859b08b60a5c51e406f804600e4812803320e241dc7e5859b02ba450422e845b220a092c258846d0fca1f2483d915102ce14f41109075086a2d9c33a4039804600e402e8fcb00420f0c738403980463ddc83b815d204a3f2c067810c8047008c04f8039001a00cc04d8007184e4444094800d0b36057422d880308ee13e40448d628073008c04f859b007205340378297012243048948de6815b265c522834b05b21a9c0568b5e812301742cd84f708ba116c01084b50966175409684f90aba02444cb8a4506960b645af8249015b2dbc1d74091985609e2037c59b00a33f8c22d8297147500e6011809f001a01442cd803309ee117422d88030962131c2ea803917aa40d481c903d09f212d4522853d0aba1e9c16c84350f6607fc21b820b14961462028c8031f71008e04f803300de026c47080330136444401281290b3613dc22e845b0a22143c23b846f025a13e42fd802300a2364c5aa8d9e80a30574028820507d60b740b6899715de05f2011c023159a1d1a037c09f00de01742cd80ad0b3613dc22e845b0baa12c4263812d09f214f42ae85fb086a10dc08280911f1a20dc1e18e34820b307c7c290bf0d724662048c55d041e0084329874301224662056cfe9106e0f0c725406f813e02b41ad859b09ee117422d82390596175425884c7051a0f0434e816d02de23a427c91150c0201bc2ae8add02b502b67dc8f69207240f40678636813f027c056814d028200cc04d814d001a195c0a98649100604140108bdf0072415c23b83110832116422d8759082a14342c59059074602bc166415390063ef20a0c03302823f7a0a6c2a3184d0506019846a807b40cc7ef803d217603465398207143902b606880ac820b44440198835189636b2073cfff0182439a068c03301362384019809b222203441ad82390596081c4748f5b04aa36b2068c033106a413c7de847701820fb2056c033216a00f462d90bb06be00cc3f790b8813f027c05680330136309c888800d016611d4068897913861d642c084b1082a10dc21a88030c92416482982610e1a1982068cffb1ffe36b45b28fbc81673ff48768b5520a102b604f8033216a3f7c5aa9033184e0084541409f8066027c04d9111015a43a47cf8ffb21ca37dc4cb897902c624fa056c033013602b423a89790eb223840ae80b3018230a487b823320b102ce7ad88ff1f7902b60198fa11ffa43bc119824320a1027e7ef90b9007a0c4450090ba811314f4111407b80fa0f0a01fc6cb1d0900f67ef80cf1f0500de06880b8806700cc2aa8037037600f426087c70112106c21a403d8066155401b81bb007e00f401980370aaa06ec14f807b020900f601980370aaa0a7c0dd85df00f600f44c181d306d100de01980e70aaa027c01b84c10f8e10d420d8506806f02b401b80b30c4502b604f80ac81670f8404f803701660562064c05d204d02ce01b809f016601ec06487a1132e11441ad835f00ba4132064c033006e01ec7ee8fef19e23fdc7f98ff9087a0d7c20b88270fdd02ce04f803701661a4c01b80c900f605047cd90df10ca438a0a0c997003e0d7c6a040b3813e032401b8cf11fde3f342ec8f58811300cc2aa84c10382068c3e3403780f600cc2aa8455006e0a7c0dd80890166041622180f5130502ce0198555006e00fc0dd4089811200cc2aa8037053e06ec2ef8455007a) (ReplayFast.packedGroup 6 0xb0401b8141190a11dc42a88a3129633dc286851319fe02e467d41418066026c223406f80f61154160803702b205040b1817300de36bc4ff802b170501be10b843d0aee2db449d865313fe36d4085824b0d1621bc03741739f7e140c6d241639f7215fc4ff8da8828305640ad80330281056e00e85691c95056603d8455058200dc0ac8ceb19ea33bc642847710aa228c4ff894b19ee143428986a9017233fa0acc455058200dc0198cef0283026c8a3407b806611541608037007a337400f80331eb600f603d803d003e00cc22a82c1006e350c1218d4a81970184059c0dd229901ee01980b300f63fec10b80330582115401b8577200203c429c87c5086e240a03dc03d0462115416080331fbe026c03d40b388aa0b0401b803319e500f601980cb0282056401e8455058200dc0ad801f0165056e0198455058200dc679801d0a66393a0a0c159007a056c0b1801f006605047ef4163930e00f20adc455058200dc0198cf30406261c647415980663ef4019815388aa0b0401b9126807b00cc01e80cb9eb600cc22a82c1006e153201ec03308aa0b0401b82a70f9a00f40658c4b00663fec10b89ff003a0eec47e8e4e819711541608037016700cc67980cf01a2353201ec455054e00cc16080370f9a02cc065803d04520d6c22a82c10ebe007c8008ffb1252085c08f8be9071a25ca065c35b08aa0b0401b803319e644146a340b3806611541608037054e1f3447f8033016501ee0198003019601ec2238cf3028336b4086c47716da3fea065c0331fbd000e001810d01223f340ac80cb01220502065c10d0122000c065815302b3008455f40cb821a3f34048c10d00060244073803301963c1a048c14d021a000c048873501f64422048c15b001a0434001800702c602440ac805b021a000c0128f091106000c086814d08ee252c78980331e1a228c1499105123a144c1a58f0b09ae3c3a0acc00d000e016c7814091800604340ad800d000e056402d810d000602447774163801a001c019805b1e0d056e0a6810d0006054c0ad80fb0e69056e001810d02a644240a64153800604340fa804d1e1905360868033029a032c7e7414d821a05340aa8153001a0434001800700b63b6a0accf0300c240920aac0fb1f95054e00182810109053608680331f9d05060068003237e188a09dcc150c45043600180370502188a01cc0331fd900de01b8625006e032c01b80390006039c019881e820b05fc0034039806e00e4082844d0fa211b44fd40cb889a003c214895b0a1a032a082c003010a00dc073c00f1829032e23689f6810b01347734039800600dc01c800f00b62794003407b80663ef201cc0331dc100de001803900f6041404280e7006e0432053c303036100de23b80330136003400380d11146116c22c80210a1a144c2c084b1170610dc21a803700b63d2c0658f4e806f019c019809b04c21c34336805b076e029c71480371c490436019807b0136039c0068007020a00e4001810d01a2016c17c410d80f6039c0868033013604ea086c085020a01ec01c80e7000604340a084190a26362c0658d88828300cc03d809b000600e404280e7004a043401088a108ea361c019809b001a001c00182231b1a14f44cb88ef0696135c6c540c78066026c8874085820a00cc03d809b0072000c0a0800d000e05340a980c708ee00cc042802108b20d7453984b1220a0a3475182c51e6d031e02d8f32810b11dc012803308b611642fa8415083210e421d85cd0b421f543e987ad010a1ed425c82932282092c1279151018e082c0398a41189213620a9c05b1b050536019809b004a019c036835082830414019807b013600e40a0812d029a00cc0a98fa906ba44147d1415380660954068914121e5053601980d11c010506001806d04b1045e29e8116827700348df412d8066008a082c03300f6026c073800d000e016c001803900f6039c019810501360034010812d029e20b429e88ef09ea143408a82d9060629147a6412d984e3862086c0330136003488741058066026c6138ef481cf00e4001828104b1034e2ff8e8e80f70a0401c80031e420c44056800d00420b1c70e82d900f60802060c47d129502b60268f1c80730a0401c406f9b6e46d46dc403980de00e40018eeb00663b840568b611dca03046bc8477083214342898696818300cc04d9110815b3b845f4856705ca3bb2037c28100dd022623b894a80df00cc01c809b00063b8476c81ed1af211dc4a58eed012202a201cc00305023b72001c0030072113400784290a1a13d429e8435066a131405240038112000c01c906f00de000c0449089204e3f340448003004a00e483780fb210200cc41c80211ce602b4845875706c22efc0b6850d018102b65fd8bff02ba1bb405690870a261b648a188ef185a29bc48b86af0b22161c29f8439073a0f6a056c033210a0a4c88283970696135c841408981a60224019809b11c1022600180d3011242b407380ad1f01039e01980cf18b642bc1af87ef2151022604480e701a6000c0488f5881cf0224001803901ce0414001815d00663fcc7fb8be918f23fe2082c0d3011200e40018ff50066026c0f681291fde39346d588551fe202e438d850d0b662122069c0d3021a04b462580390252000c73090431ed6041442c88ee820b00340ae9049020a412c82380330136))))) (q (q (q (ReplayFast.packedGroup 6 0x1344ca904303c236fa142d045132a3be2141cd0920b618246e1427f84c203ac13f82252282439c49c8dfa84ff0984075826d01be006440082770b6e01348a089950a7509de13b89391be226546c442779e7a265486a426d81d6006460a840d03a626548cb426181be445a127d047132a3bea108c18307bd074e0268f44836f074c052408f8032080406d913b0bfe01f41084079891e190411940058316093c0478019036e001413689ea800b05ac00181b7109a006460a800316460a14141800505b2080489180a104ee01e41f9829d128d06de00c816b182a1ffc00181b6811f093c00c808f04c2305413f876484c3008475c424f8032036c312824f164609842ff8b2304220bdc16c8285224e2b3c143d0910dbe3c1a142c21105ee0b6400c8283050a163c44f42859dde26548134283959e211c4cf86df2109098600c862501b617fc10882f7036e4164130909484230064108424f8032023c12785ff0506414484788031e690a0e2ff827f84fe1334822427f899a0994841424fa1e243744cf85ff1e8d06460c58019032203ae0c5801901d609fc60a8517049e096213fc0eb003217fc12c824f1f461b7c7b6424f849e13347b5424f86c2133410ed1051f2d03ae7d48f9d0032264c60a8c28819303ac023818b019108461419122828b0d748854047808e0752064c0c9043a09fc127801911a601740018007019605140108ea51c420d7c436859f1d21051684690931a322f9c3878211028a1982141c2e9014109fe00c88d304c50876064821d0032234c02e80070196201c311859d09ee14344d987a508da10dc7d5802122ce28ca10ec01911a6087400c88d30042032c4ca8e2c84e70d140ef426b804239ba130c8031e71032632b801901920984047826304d630544f58803103d09ae60a824484c7008475442618192195c00c808f04c23054131826b04db00842668e6084d71334132c8030c45098e13184cd204d098e26690870c461c3c3ab83610df5098600c8c15004238b44cf8e9c8193195c00c8625011e03242ff85690f7e09141308ef51b82410423e875884c30d74401910b1b050916814909320fe3c1c1b0881710d9032647e86570032023c31285ff0ad2091406484cd0c461fc440190488193133406486231ba2096c2a242458bfe06de0db88af1006265482641b7a116267c78940eb8032062c075819180ba001c89d80df000606fa075c0eb03170064077823d048a0642075c019182a0964614818b222e037c00181b7081e03aa0c5c26104c63dac1b0818a84c7116c23e890b1b2509867d489951f39064600c8c1500be44ec0c8418b8cae062c11b424f8032037c1e282f72246020c174863f03870dcc16a408f8032037c17b81c30402448c4ad808f0bc20b520eaca1f0c72093c15a86308387006406f82f70402448c05082b506720d141f983fb050e0b440ef838a81eb00cc07a41bb806606ea0dcc033038506a601981d4832304740d4410b8822042a04fc0ef013d038e0718190833700cc0cd41b7806606da054c0a90371050631d8140805707a4015403d83d200f20a6c4550299093e1818366848f00cc3fe40e181c2251204dc03301350916261837884871664252424181be0a9211dc49d0a6a28aa119c0ab0552124403583fd0bd108be76081291c5d089e0198e388397182c2e0406ba27201ac0e542258fea124c8284223a052144c816407f819601fa03ac25d090601d2110c063025d056e1af859d0512056c165420d842e10f432e41f588da2db20ccc5bf1322018c4f8819883db1f9c24341e78ba2000a064c05f0191077623b85fc832307240c841d5a14601ec83841cf8b362b5c05c41cb88ca1a8489c41c7894219020dac34b0369070e814807b208106ee868807b212906e60268f4a836f066c7bd41b5a0a61fbc82b40818c0e02020d9c257126906c62ce8ad28353130402f80ef047a12320d3c34b0fdd068e0778002833701ec7c840f580ba13040e087c710662e7421a841b01ea44fc20e837883173dac6cc825b1f2905fe386856081231154048417d8622339a077c44d13a604740774175800603aa01bc037058905ce1f98403063605620b1c513122d056e175816e82b30bd4169414189ce071c31e403788f218f2015c141003e01ec0a0802b08aa0b0401b80cf003230540a4c4cd132a33420a0c02b00f6115400c8995182a0212062c995010901be4ca8987010900ae015807b00de031400f80330136033c22a82c1006e356c2cc919f0e59031600f807b062211541608037018a166450e894b132e25e423b834b06be0c8c0a0830b048e353c1398c908283321c4c38cbc818b115416080370042033c6aa8cb70ad2326c10182431a2501be015806f08aa0b0401b873e80df00ac1888455058200dc03d857f00de017400f80cf1a6634b42cc8241051a0822037c311019e007c6998a1d1a0500d628988a2805701bc0a081590066026c03d8455006a111c6d784771706252c4b7802b201e21dc0424035846200d422385031b6500d621e87dd042e105c2878b6d170624ec38a865308de0e6416d869104c61e2c0d48769018a00d400e814882b305040378fe91fc2115416080370afe00cc7f285771fce24ec02e824b02b636a46028fe316be09141a5829910e23fac14d87ee82831154160803700de33d4677807b08aa) (ReplayFast.packedGroup 6 0xc0e840818882016c0e480e3035e170430283690101064647a858482f3166c8944059806619e402c4103a20a40ca02cc10300b2005c0bc81838042255c6124179820601640b8c003144d040e33c810300b205c407d8017184a000c60a884701f6005c61280030046007c0bc899d1a4105e60018d1682e303ec00b8171184a3054001884682e303ec00b8c250006007c68b897b1a3905a61108002820719e4081845500b2054e0028003096d040e02c8017000a19e48378c2500422c7a02cc15300b2005c081800502d205c20a9c1530206026c89841538206016400b800521460084541879482070b04081809100b2005c60a81531006231a0a9c05902a6040a0b8c2c1012211c2082c7890005040e02c82c1002e040c04d8c25000613ea081c0052066428c85c89f914063c5a02cc0590206005c0828169813644aa082c2c10122005c002801f11a61b32081c103020a051e04d81f6820b040c16080590122005c60a8105028e008c00f8c4b190200d4666414780b20b04048801f189633240b38cce820b005c60a82c10122041432b801f197a166c8a184df09ed04161608091003e32f44bd8d0a8207005c60a82c100b2024400280f3003e200c66040f3800a0742046c0170136309202cc1050206005c079805904e218ac3e38a0309820f1c372808d13b903ce08281030bc61f1c02f8a03038213042da80f2820b040c00b80050e76026c1608003000e016c31181290845040e00b88d301b6005c61282c10006005c2ff8623020627e43d04103858203b6001868481af036c064c017184902a6001875c814b0ba411640418996035c4158176804718e4181871b01721af42988325068d00161f0800500820064011805d0209008e0528041000a02a40118005009e006460a8259132a02a600280cf009e3de47b585011f2e0a4c11c801f0696336c16a82ed0f85029600c80050082033c0278c1504b202944ca819a814b013c160800301d901060c5816b00060294020816b003230544238995144d0296020816b00ff000c3494041800a010404782f300fd023e00c852f182d01fe00c804100ba234c065816b0006001c1a78021003e1a8c4ca8c9c8083006460a800502d602fc00180a5011e15a403f80a90082059c06440a9900621aa047c0a501520c4400c8c15000a05ac05f800310060084163801f05b2023c64e40c99006225a054c019182a00140b580bf0006200c46140a5800a05ac05f800303a602941888005017e05ac0018021058e0b6400f808f1945029600280bf0032305482b904b132a3bfa049c11d0156123c05285b508c501fe250827d01f22dcc33a80930459010600c8264800b0f840208005003201740c988d303d2032403f801f104501fe0208005184e037404f40418316010408180050d5601ac1a740418206022c0028041015201fc881864108da051c0dd40a9800a040c320846d0082262c0548263028f1d640a340418d560104320846d12de051e065804c808320140204103820602a40c88005003203ac0108e9d1ce63a64895911f06be271a081c1910152051c081800300423a9465581711ce9051e08180050152000c00c814700ba001c06e840f0099051e010838282070014075c0df110902a600c88d3000901e60268cca80d70064469403d8f260aec09f4005807a195c002803d00f201ac05480eb037219042368003044903ae03580a901d6006408180030dc6115c0f081f1028e0b842669048828f201c8134103815201ac0dc40a9807a01e403580eb007a02a40a381c70205051e08184a10ad206ec0a3835d0596447c1878ea4828f0a1c40a8a268207040c06881691ba5040e87589391c0102a603580eb007a02a40a386c302f20d740814147900e051a054c019122a071c2b4850d015206dc5df81830c4506de870908b0c323a72054cb8d003202a40c1c0dd221d040e4cb810282f337d449c90da828f00644c9859b040630546c7406b807a05e4119803d02f201ac06f80eb0032060c82c904f20aa414c10790570db21ca4525802114ea1e0c21b8e630a7a0c1c2138429028e12640db4183807a05e403580df01d600640c1820f042246fc0c280f10b3a14344c98429209220648254211a09a09ac2ff80a9932a02a20c2c04d1df5060e00c9063099a410a035c03d02f208ec00c8183091e06145158ae500d62d9c1fe87208307037c0758261042204e40c18025100224e41a88e010dbe37ea108c0df0032084449c81d704ee013436f89951be9084610885b713fe1dc487d846106c2200479e42119bda381c00f894b147e32420c1d0eb1bee09544ff854503062004799413986fe351c09c8dfa807b00f40f480c900090786817906b0aee344a078ca9d177e413201ec18b01d60784001803d04221b8c141824f0a7203c4320832b086e12ac32a85ed0dae239c362424f849e30141ff81f0849f321c6dd85771b9108460f0803d042108960a4894b0d09084600181d38ad20d8a0a4c01f1a2500f60f0800301d600f40a48225030607ba0a4c1e1000609b201ec1e101d6052401e8003042100f6865803d211d05260a4853912ca1cac1a1414983c203ac00c8149182a204488281d321321d7c87e41498006006412b87ab182a05241b241e181d6022c130827f03c2414482c904120aa370411285dc83c3006460a8285049e)) (q (ReplayFast.packedGroup 6 0x10642368136806f00dc06c863c81771674311406d81d201b2054c47d0916116a052c20b0d3d025e02d83710766038a046c141006d020e385841f032901060318467091200da01fc033010600fc020808d05ee037c0e1408d807e020c265882b03f601740f3800309821a1c05d4083802e00fc02e8083227602a2041c08301be023401f82f703860102046c03f0106037c02c4083802e00fc02e819300ff091c8954059802e0bdc04183c5099601641d4819118b9016600b82fd05d207fa02ac1f905a900fe33c8055000a01fc0469033000a41c402c90bb06ba005c02f913b007d023603f8055002e060c046805480ff01540028097143e0c0c03f80cd014a117c50f8303019a029402c8017000a309406e87e5132e2092066c017000a017c89d86da814b0f0c031807c812f01fc0028097014a117a04bc07f012e01540528017000a309401088030e91029606b8054812f015402c8017000a025c812902f044603ec5df91e91ddd025e02a807f01e60164002903f0e02036c1e1806302b63bc203fc05500d303ec0644055802e01fc34d80a5012e016403f8a1f00d209f4125800500aa41fc8389095211e11d4242897880ab029404b805900fe287c03480cd04960c0c00b8803046e0d2c02a82ce814b025c8208005206601fc50f806904fa414423a80590356416204bc05900fe287c034827d019a092c1818005012e02940698237069601543f2881108ea25ec4a58f1280ab0374542805503b614dc0e540d3802e0014841866b20dd029602c8a1f0496005c00280a501f614544018105060618e402c801701420d140ef88ae814b287c1258303002e14544018f23046e0d2c2ad409780b201fc50f806904fa001404b9025204e40bc2a3902a812f016403f8a1f00d218e415a8303002e008404b80a501f6034c1a281050459034e0ef81150a1a2a745c68f00814b016403f8005207e06ec2cc83d8812f016400b8613146a007c682814f03be0454311850d01e101a60348097002e001405280d31ba641c423b8759182a3c1a069c07f143e092c06985150149034e034809700fe287c1258303002e00146e0903308ee008454585fc814b0164034809700fe287c1258303002e001485d8e0108ee008475480db0bf901a604b80d300fe287c12580690b32029407d8515000618e4181801701420d1408a850d233e37545e78c88814b01a403f80d3143e092c28a815280d3000c00b807f00d203ec31c8a1f056a0c0c02c80a1014a0fcc1fd8021070e007c0408cb681a7025c03f80d30b3218e450f82b50606005c0d780fb171a143408a8345045a053c8cf87fa81a7000c0a4409781da01fc50f824b002e025c2a2813a812f01fc50f83030c7203b402c80172116008474e809700b602040e481f9074e0e1c1e6813f08fd025e00b826480ff034c03f801705ee080412580df026608da03fc1d3012e06dc07c810300fe033402c805303c2423c13e84a30e42084407081cd1e0d0846465875883c325e4122858101ba01520e9c0d302060d7400b8910839b01544c2839e836f03e406981d320fd040e06980f900b2425400b8803044903e604b807f01f607da069c67900fe034c07c9029036e2f2c16c80211cc6163c08141b7812e03e482080d300fe414423a9041035700843ac8e6302071f8c77a40f981a6025c03f80f9020616640d59143205906ae5e582d90b3200848a18e6b058e0c1c50d858f0a7a1ef477e41038b32450c37740f9812e034c03f80cd2092409c28980f917960b642c7862300fe09f41cf846d0832025a07cd0270a2603ec02c90450fe213dc311858100a9034e03f809700b2416402c80fb003e04146894055835601541e787ec819b005c180827b0401025e0db81e1000a01fc00b80d3039a09f45e580f905ee025c838835d020642d204bcb73129611b40298445019a025a0e6c005002e073485b90b3043e014c58b8006839b001402c80170b32252c5c984b1039a037c17b81ff0402092c11b823506960a341688339222a02820e6c46d0422005c0b881cd20ea0bf443681ff04e61f9210fc005002e014c1ae8021100621b45418e851e2e16048e44211a0f2185486141cd82e241d4436834b0fca076c1cf81cd043d034e0f0800500b201fc10880d320f9084600b821081a701640028017100600840698f228423037c88741e1836e00148198059207e166481d807f037621b425290370d6e40920ddc005002e0d2c0dd80df05ee07fc10082d104ea09ec19c802102ee0c7472f41bb8696001402c87e5004206ac02a80e31cbd06de03f80052062001402c90af037606dc5e541bb800a016485790ab002e429c0db81ff0402092c3b6854508da188c0ef8275102a18c20dbc2d905ee1aea0b8c35d0949052602c81488153001436d407f8cf206dc03f80030ee501fe0db80a902e201fc01a80030f2d06de0548059037607840db80d121e906de02c8211036e11dc4a580590006007c6ac421180061d2a0f0c0a90376078402c8210844b305479c421181a2000c3df41e180b2144c0e98035171a007c0018c9a83a7005c401813a837706ec0018780837706ec0019126837703b402c8017228616642cd8c151e0106de0688e128153054c00280a900061e12054c1af000a02a40018470815301a41ae8243000a02a2034c00500b2000c03441af800a) (q (ReplayFast.packedGroup 6 0x534650813f1cb602e42868bcf1ca104fe0198e4f129611dc09cc1471ac104de7268e4b0066393c72984750272391c09b894b1cb504e608d8e4b058201fe00b807e826f00cc7278b611cb1046e7258e2f026e046c72d41379caa00cc7278e4b01f60b040358e4706ba04b47268599233e451c6b0412d838216041c2411b8582046c00180330bc6393a08dc11b0056393208dc0331c9e0b040358e47194203ec728821713fe046a08ec12d1c8e39440998e2f0036047428689b30f4a11b421b91671ca904ce160806a825b0d74096879f1c5d04b600d80f0823b00cc727811d171a393208ece5103ca078c5a58e54823715646b041198066393c00680ef1c9603ec8f48795004e385c72388031c9103e607c91951c9503e637680f907c2393a07cc8071cb503ce0198e4f0032265460a8e16819b007472b4099806601ec7f640878786393a035c0870132000c676806b003a3922035c099010e3f34001806b19da3f2c0c68da708ee02ae5b68fd08133021c0158ff701323fcc0198fed0032234c726861b0626174c2a1834b0eb63fe204cc02b1fba017460d82e10056000c6788ff50aca3fba043c087013208f46d381e90e0e3f4c60280ef081233b204cc0871f96021c0198fcf01f6079c67687c703ea3f42043c0870132062c7f24099810e026c04c901103ce33e41069008810f062c04c80ab1fd2026c80a81e719fa03346db818d010d033659d900c815700cc0558fdf1ffa026c0f38cf3041a3fea055c74f05c202ac8098fe70136079c67d80cd031a0462055c2d901f202ac03280f3031a0f0c08cc4c10f8e07045da85810af903ce06680f281f301943588543106e186c1898a790a1a16041a586d50dae068439386c50e162bc2079ce4b1942026c0f340cd8382160441b8e4b041a3942055cfe30136079c67b8565200d026603280ab0066033404c8fde819b00cc032809b18360b8480081e719e600cc2b28ffa815707a4530806501e62d3c05584a70c7618cc38883b500ca13040e0858109ee14342f184f9091a14f406d8151019a17c2079ca6100ca026426087c7038211b42c084f90a7a10d421b84151fd63f947f487290dfa174c1af8e4b01e6010476e40f383ce04bc04d8edc819b0c140a140ab8e2207b2026c11d04660f8c12f80aa806b03e407980cd01f6013401a801f00be15642bc4035840600d207cc03501e6033402680cf003e000c07d8d231a2e252c23b8880819b013401a80f30066033483f9091003e16dc68c8dd30f12298412340cd809a00cc07c404d8a1200d407980cd0236055c10180cd01f60094067812d009a381c08c8e0e825b22346f88119841e0cfa026c0cd01f600840d9803f171a144c08c813b0099046e01a8033023624e42db90e6823700d406780331c0237ec6fb82930dbe08e45fc89430f9d03360198203003e323c07d811b191a13046128c95019a0a4c64b87bb10c5046e101801f1532033c64d8a9b0066323c50d8b8d0236252c5c98021081615742fd851108de094c126827913960ccc64a40f3826600d4067812d01e641f409b800314c241dc83d907505261e648394137825a03cc25b4133825a03cc01a8dcf127241ca079c133002a03cc01a80cf047a000c00f8d23099a345a099c1a3006a007c64489391a3503ce019801f01e63464077907e825b00d40968133001200140678a4f0042444447d8e8f0dbe2842099c005007e007c36d80e50afe07c416c82d506964414696412d806a04b41018133026e379c14987b11bc6083c11c87cf03e104de00780ef03ae033c09b8255127216dc11b8f3d06c243ea09bc00f007e01344ca8df10dbe37d2026c04d1b1104ce2fb801f041e008449c8c9518fe07c4149823901ca1f3a096c035025a04cc03680cf0066001485d90b50dbe3c5a099c033000a42d42db8de0825b00cc2388033006a04b40198138825b0054527884c806b00fc01980351ef600147bb80fb025a017c2ba412d807e00d40018572806b00d4096813701f6309402f84c10242033409988630696441409b803f00be04b407d812113e904de01f805f000a037c09089d8825b00fc02f803301be08aa01ac12d027e03ec8a3803f006a218c1a5821d006a218c1a59105027e00d401f8d9f0112050201ac03f027e03ec01a8f971f3204dc149910506960b5c16a8f93060e0b64104864d0d8d00d601f813f006a052414980fb007e44141a582d7060e082400f80210416054c8cf88a30a2613cc3ad8fb282a736846418d5f105229ba0a4c03f01f644141a582d505b2052423b88a31296144c7da41499b42368c6168d9c806b367c01a8fae828300fc6cf8fb104ce25447d6817904b104fe01f813f000a218c7c4834b220904fe01f813f000a037c7c48f8d1f0a441400f834b19b20b5c16a813b0f0e3b1c36f8f8e827f00fc0028f8a826f29bc7cc412d807e00cc7d18293006600fc7c880051f06037c8a38d9b08ee08e422d812d069630a40408136825b00fc096411986c2167c198816d0dfa05bc37d82910c06046209dc05b05bd02ee2cc80ba826f00fc0108226826700fc00f8ce4811b13040e087c7011a03d2081c26f178a29f414c81c10dea2c6a07cc01f01e7024468c40f186ba2442076c05f09820aba070c59b02dd035e1bb80d681b30df45c840d781ca0c7416b40d388320d4c27b40cd8a26) (ReplayFast.packedGroup 6 0x28401281890e16165c041841f0c1e0c9c07e86f28143112424c8a7680d301ac1868ee100ba037c0908241228e401407a8dad092e009a02cc4db02ed014e0138fbf08ee014c4a5845b16da3f242cd8ceb1db22544001405381ee001a012d1ad0301001e80c805319f6001c6da801d0ad2395a003c053000e1aa40128fc513fe3d8a029c0332002014c0348fe7001e0164038c995004d016602c806980d2009c01980b1200101a6019900101f6014c2cd919f222236d202cc0ef1fcd014e0298e571dd2016c00e812f19f5014e77489871b6a016c029828d12fa02f40128fc5000e3d8c12a8237069601c40ce80e280a700947e280070cb63d8a01dc02b004d001e01d8007004e3f9c01980692001001e01d8fe700b233ec0038b6d2015001e01d8fe708da11d423b90131b6a004c029836b000d016633c8090807700ec0b580a1000633ec7eb8059003617fc06640a1817e00ea02cc033200200947e28ee906b6267c013823d1b6a442c0499012808702fc013403b8146407c81080251f8a005c0d88c151dd100960218e57004a009c01d80912351010e01d806b1ec60174535403b80760c34774403b81d63f9c0128027006640042cd803b1cae467c0c68db48077007402e82df19f50096019900100763f9c07d80248077406401990010086195c0508f6303c608f401d846d0dfe402a021d01300b2010a051c03320010286035806500db0efc06f830d024203d202cd01309e201643348233202613c402c8fe7004b0194090802519f5016680080fb031e3f9a021c10300d63d8a012c0fb00ca0094035914b1ec5009601283bf01f100ee6da90130496047412d8f6303ca3f1201cc91304ae0fda013c0391fde00ec0138fdd00863fd40a48f5900d6031a021cfef00763f340218f590aee050c67840439fde00ec7e680431c9a2d447fb404380763f340138fdd0036036c2ff8623100644ac7dd403b804e00ec7ee402780863d6407d801700da144c7fa802700b101b60218f59002e3fbc07d8bcf19e2000c01381351fe901660018fef19e22f3c0218f5901f6143400b8303022a04dc050404380b2010c71d80c31c99010e021862300da028a061c10f19e2010c31180c3014736ac07d80a306b23eea087cfef087a043c10b8bcf0e2a19546348ff480b33fbc0018cf1087a085c02c851310363fd2063c0c71b563eec0958cf104aa24ea0a4c12b03a9031e0a48fcd038e3fc40958cf102a23eec06381331eb1031e0a480c71f9905467f78963018e3d620a4d117058225fc4df812b801e04ac18c8fed089a14b2095c03300063fb4160812b12fd050e1608002825711340b0812b1fed04d606f81350d6a3d6209ac03b1fba050c60a8623008604d20a1c03b1fba002c09accf1021f144c0a440a38146010e7fb810f026a000c07d8e4d0d62143443181d905fe010a087c13502ba03ec0018173021d04d600181e901f63fd42898fef026a39347fb8981082e0b6421b88bb05a504d67fa88ef0a863fda087c0030016053c17d886303b2043c08a86450a1a26e406a861f026900ee01d83e11fd900ee0458ff51fee037c7f7803b024211344e9850d13021ac40b582d90e32393201dc08b1fea00647f78cf11c76393401d8f590286085c6d589ff11a63eea053c017014d0166001814919e100ee01d862500b100ee072803b1fea005c013403b80723f740728fef0a2605445e78cf1001a00ea0a8c2d913023fda02cc2c10036016417b8fbb101e02841258bed09b501667e6912f00b105265e78fee82873fcc7ac8fef042e050c7f88ae9094210dc329868b087e24ea0a1c68d1eb2085c3478ff6818f004c02380c71fb905067f684751ff901fe03f8cf2827f0d6c524413d8002392209cc4bf0a4d024e3178092826f0d041a281fe825b0174120402f80ba057c124802f05a90476809825d1b69021e0438cf2823700fc02740d781ae11ca089c50d0a2602e47e240b181f6153a04bc097016200fc22a80cf0582000c00289d9007e033c8a3807b08aa0b04001801f037e320c23b811312de0962089c03f019e04f42c091430936339204bc03f019e0b0422a807b0006025c12c859b007e0014089801f12f23382089c03f13b102c601f80cf0136008400280db1c69025e06e803f019e285414c823f0162261c1458097084102c606784550582000c058803f003e032c66c40b1807e11d450a8299047e105420c84370a1a261c14583fb012e06b41b683ad0162044c406843482330b0401a905881f30c3407a40f3803e00146994055807e3e3481e80cf00aa431a068cbf9041e240a051c30d0c4501fe8888dac80ab034401a403b80aa052a000c03b1c9a03cc000403b80761c1c000403b8002394c08e80bf1cb50006725811b0002391c03f82c1007501fe03f8e5b0002391c08d80331c9e393409b80f904de028a03fc0011c8e046c72580331c9e01fc726813704de08fc70b859b2286028e50f8e5680ff392c0198e4f01f606f201dc01706de01fa000c11b1c9604e472680011cae04646508e51179e143405140019c9a3954725800106ba04b2000ce4d0066393c07d80011ca6058c2e58d60800339340198e4f0a262bec57f86e91ac239648a188ef083216042e7853f0be611b424084690076000440141398236392c0198e4f08aa04dc09f8e570a26228c09c413f8582)))) (q (q (ReplayFast.packedGroup 6 0xfc0a6859b00e200b40a98bd501c640d4107896f09ee11742ea84b1096612d43e4853d0aba10d48cc8021086e292c13c4153807e166c8a1896f09ee11dc209850d01a2030c6c940d18186370c0688dc882a301c47dc805301863692038c14d02a2001400c807082a300cc0028fbc829b3b6401f818482930d741b08eda828f204c37d412b8e1a1bea088c20b1495042e01a8fca81d700d47aa40e39eae03747b440db896e0142065c25d0906245c0f986ad0ccd028e00f8050813702ec37d406d930e042a035c9871b6501a64c38da880a30404051806900da026c065808500d608c406d8051004e166c09680c7232a001c0368027005e042c22d40db80da009c04d80cb010a2074034402f805e0fcc20182ef02560cf456b86c0814708c404780a2819708c406d80cb014502ae0558cec81b70c34035406980d2023e02e811080d301b404d80331eb608c4034805080db00cc06d8065011e01b47e7408f81b603ac071404f809e023a053c04f014d00be027802e80ff013c03f4105809e041209fc04f02b504f60278198826f013c0f34135809e1562099c04f06b104ae02781588243013c0d9411d809e135208ac04f08550446027914c821f013c0fb4107809e443a081c04f02410406027844681ff013c8a540fd809e22da07dc04f225503ae02781bc81c704cc7ad40db816608c406d8061009e019415280ef01f1036e03582310316028a064c9871b59031e0198057818e401402b80e2818f3fac80280c9018e3d9a064c0c91fb6015c01d40c98192030c6dc4057818636e402b8feb01d2005c06d40e9809e309206dc0db1ecd015e02b804f018636e461287070036405c7b3900f01cb085c60240098012013c50940db81923f6c01d80c91fb6019c0358fc904aa036c776813f046d036e027816923d233fc00e84c1006e396a064c04f0066401406d800705f60b54064834b1dda0df43b88fc881c700640138c15132a3bb2063c0c70b5a3bb206dc033200a030c28980da8193030c6dc80b310ea009a063c04f018e03240134081930e0202020ca070081037e01f802681bb0b0401a40dba00a36e48118bc7179223bc2a0853f02c6450c20b80f7099e173c3ef900f10120fa2066c04f222d031e06188751b71030e0279146816713040e08c630f8d028e027912b002e018405980a3004d02ce027912b0016334c3e3846d013d028e027912b0016334c0088d9108ee027e5b68f5c8137013c89840619f720144080804f1fd201847ab806b0cd2028c7f54061809e019432c8cef003a29ac72540519f7200cc7ef80271fca3fa40288edd00c20c34035892d1ead013e04d80fb013e02cc7f4809f009e0f4406f81a2813f02cc063809f0136013c5a880c3000d031e02780b301be031c0018850818f02cc04d804f01f63f8407788508187013c04d8543013e13d4286849e8143009476e409f81be026c278809f0166028204fc0b3013e009c06f804f01de1bda04fc0b301be05340618cec813700cc4a980b3013e07a404d809903163f7a04fc0b31eb6254c04f80b31f7a243c4f2409f92a60374027809b018e03347ad8fdf003a027c67940cd807e00147c140c7809e037c010806a8187007402740b38042013a058c03f04b1013e06d80b3009e037c0588003194e007c09e40b1813602cc06f8e7101f602c2059c0df000a04f2027c0b30002001402740b381be013c724801f01de3292027c0b3009e1d22059c04f01f6026c4a7404f81be013c07d809b0161013e06f8e711c9600fc0278e8f06be265c74640b1806639d202bc0ef19fd01462cd805700d63d5c058805080af02cc7f1896f1476015c54440b396a6392c072859b02f63fac3f7834b05aa0b5c19b802e81633f2c058834b06b61c8c7dc40b19fd23f2c2cd88371c9613e429e82cb060e036c886816e8107020c7f140a38cbe0d2c3f78fe48107028c0418e4a8147028c07281b2814723fc7e5408392023fac0f480a3004e00742f18cee80471154160800319a6008c677899f010632ea011c14708aa0b040018cf9190a11dc67a873119ee116c2cc859b19fe008c65d40a39fd202747f5408f84aa03fc0ee4025816202cc50180cf01460094001808f0186336466d8021193e339c4cb834b088216048cf89871905030e00f80b0816702c406780251406000c05185728163009450180030066023c0118fcf1f963f446768bcf0a1a144c05c8fd6814700fc01180250066023c050805b229502860aa8fce8047023c01281691406009c01580a10172008c2868f5719a62f3c7ae40a1800e16b4013802b01323d5c6698f5d0a262f3a047c05b0165020e00d8c14804b00942d1810707020b044c3890d077a020c01a80cf1b2613747b588a31ed1020e1c0890d130e22b416c85a30142020c1de838112a2001c08380270146261c45691d105b2168c23b8dad011e1c34523408f8e121c14047867107ae0ae40cb4083877a0e04486898712a2001c2d188ad05b2020a051c3bd070224344a88987115a0b642d182c108da028c0038083810602867ab8fb9038a36a2041c5a3020e009c45682d9070203a422d85810e161c242cb80830e1a06745238f5b014236b2051c035019e137420c8f688143291c7de825500ed023e33b867309ca2d32041c381032a185c39c4025803222b48e8838102221c7419b80e9011e) (q (ReplayFast.packedGroup 6 0x34402d801f02063412016c41100790056010800080130f740e0883311f21712000c00900a200547e080311f6e0004012802b004e018c0268fb9044204f46758c7316d900560188015004e00240298031000200b401d89871b4d00ee00a803a805b000401280c704aa145400a8031000607a4676840913fd005601880010012018c00a8fd3004a01347e587c708da05a40554015800200541ae8a03018d0056000877100d6280c063806114c207042e48db6800300cc018800900a207a40008fbd1ffa3f3c770835b013208dc12a8a611b59000600481e9002a00b40218001010a1c1c7724043805a00543768031001201440f48fd31f6e3b6c0a4859d00861dc46d34043806601441c68105033e33b408f8229081225ca016c01500620024028802d1f963edc76d81490b3a08dc8a18255007305b415086fa805b00b400a803100a207a401c80851db205243b88a611af100e600a800186be16740b78289024a0002016c015006200247f18fd31dca04a4000c13f00010056018800900a2031c00a8027005a3f047e98ee506b608dc09a8038805b031c0218015004e00c40168fcb009203b400340498172143427b84f51806105a016c0c700860054013805100ce01a45cd802d1f720124089812901a6105c20c85810b22161c27a8da50abe11b4240846304f2048c03e800680d30d6c88f800701721c6c2868237049609540b2867712be36a2033c0c70086005476e8b33165e16e4025c50d0a2602e4003404380860056018805103d21154042804b00563edc0488ced081226544ff80151b4d014e0158fd2809700c42cd8049009600ac085404b806202444ce800700563f442b28cec809300240288fc11f72044c27b40318062012c0298049000e0184034813501da36a2024c03100a601841338049018d018600481351b61012637681d910c60f2c17d80510ada045438f838b00d6261c3948db68063012c013803100e20124063859900ce001c43182fb03b201842b64067806201c40138049018e019c8ca804a8063014c0288411006203346d24031804e014c025800903d200640188a9d010a261c6d8807f132500c60138053009600240f4850d00ea031c018808b0032020c0378db0810724540fe4075804e019c28686eb0095019e029806680e301440a84061869604ac063405380a6001c03880c7009604cc028813d00123f040308027100e0542030c05100d201842898bcf177e33ac1108ed880a701c4099805100123f04431808b05f607641e5806102b6014c110838b0e3e15b2038c13300a200247e08075009604cc02880091f8200947e3807d1f72024c038407d80a204f436c80091f82014c28985d701ee30b43588ac70d5e33ac23682d91c8e01f48ce407f804e07a42cd859902b20212034c093011608ca027c7c703ea3fea025c03300a23ef40998033018636b2024c069006200cc0048ffd1ff6099c003807f1c9e035c80185d719e6021c005814f009e36b406a804b009210dc088407f80660074679800b009e01fa034c03103d211540348025010a267403ac267000d01a622a800903d204bc8cf80c31b6100c6018825500cf030c6d44031806600247f18fdf004a3b747f0859b174e2e8c22e845b098e030c6d484f913fe11ec27b823703e617ec10982150aba0e441ab400980ce01d401886570012020c0858069130e1dc40a2834b018e038c01d407580ea062c013407580ce00c412b81e900563f6404e80c7046e02a40a480fd1b4d019e090803180a200c46d2813d00ce0394675406780a200c46d2813d1f86195c01c80091f721bc407780268063014400480cd1f7100260198009004e00c402880671b4a3ef44bd89871db10026033805100623694004816280cf04840338031130e05a4642820d1b5d019e03388ff006207a46bc81350109019e0188da7020a195c0af405380660144029403183d2014405a8067090607cc20a866503de0cbc04a803102623f0a033c033090607a402880b500ce195c03a8027139a1d44029c0531f7901d6028803900ea2cec09e407580be130411a828d016e02f403a41639f8604f45a28cea82c3017c081408380663f7c0418edc82bf01447db8fd31fa2258c676415b80a23ee409e856519d5056601280c6814f14340534155807e335c0678d2282a700cc02f814b8206349a09ec0511f7d04ee2cc8170825f00cc013859b0b32021402b8951004a001c03680f6823335e45e58ee481c7009409e4055982a3b8a01ec03d02a204644a88055003e0a04689405582a204644c3811d0b32467c00f8281190d00f60a8811d023200fc02a803d1ede417c06791430b32418a01ec987007e00f47ba8dc9019e11dc09d403d930e00fc28980f714de00845e78477086e358c643803d025d015601f80e3207640d410781f105b2007c6818055001600fc0719035041e00845258e5f086e053c0a5831b183226f20a8cfb9023a04644c3814d80a6369209dc94b01ee41aa08ec0332066410408c8033130e370423b84150276341c21e904e823300cc0a6807101a240cc8208fbd007e3db40678119092e030c6e040d180e20534068802701be3dac81880cf209a02ec27c84f72286412417d8863003e0d2c682800b023903460a6807102a200fc0a990391ee6033c83491950b3613dc22d84970a1a104c068415382a2) (ReplayFast.packedGroup 6 0x2a001c0ef02d6000a005c00f001600340088009007e004c33c810a802700241ae835b01423faa008c009007e005c33c89111f950036007800d001e002c004803f1fc63f947f08731021e36a2005c00f0016003600b801e801700cc007803f0022015c005800d007e012c54e841908ee094407f400b8016003c006803f0026261c03680f70832029c0034013801e19e4006803f0026001c50f824b0012005c01f80151dca200c7e94015801208d44bd8475139a3b9a009c00f007e26744cd8ee4801b00340098033007e009c00a810f1b590056019803f0219004e019803f19e619e4001400d806600fc0068cf3006600fc027400d801a03a2008c00f002a00cc01f801101be00840068cf30026007472786ed0066070409c802d07ba1712010c011003f03a406f4015801e004405980de80230024019803f00222ecc5d78017002a032423b919f1706106422c85890b26158c26486270eea007c1ae81271f9e282403b401f801200cc01f8017046e092c10082f701e23f3a00ac0090066004422a86ed007e3b845f4875906c21514236814702810046004803f0b32252c4bc84770b5a004408c830305ee001c09d8eda802300242cc8361133a00e2007c00f1eae007c00a8027002200947b380331eb616644c3919f1b2100460048033001e0054013801f002203ac7ab8f5b1ebe11d44cd894b000e254402b40158066003c00a8f56803f00440078f571d82007c01080091d8203ac0198f5b0b36450c00380c304ce36440448f66803f00cc0078f5b1eae3d7c00f897b004d0046019800f1eae3d6c00880230166009a011c0331eb608bc760859b12f6450c7af8007039e04fc7b34011806600240078f5b1eae00447af801f004e11d404f80228023003c7ab80110043009c00fc033002b02cc7ad40118066003c0128f671eb6252c0078f5708ee261c6c8400f801e002401a819b0066017c081854c801f002401a800f00223e0408d8f8f06ba44147c440118166002400780dd02e9003e004845501ba000c4fa800908aa00d4007835b01620d7406e8003003e00244c38c8319d213b40128ce0801f002422a80dd0006002401a82cb003e05f2005c231001300240288005001e0044005800900a200fc00a8f80801f0024028800f02ba046c01b401580160024028803f00222ddc5ba8031002a003c04b859b12de11743e48a9d1f1e131c2ea85fb0aba0d7c31382cb0dfa05bc3aa830f079100460048051005e002c008802100061d74015803080430024028800f019e057401b401580120144002800b0012014401f802f003e054c0d4400f80160024028803f000a003c76389870012014401f800b005e3e3400a8f811eee025c7c783111f1200843bc81171c690056005800900a200fc00a802d13e5003e0078031805e00240288005001604dc06d400f8012014406780050062003c01bc01501e900c64c3800900a2002c0178005026e00ac018802d0db500be019800900ba004401780510016007c0a5402f801204b4017801501f100be017803180120174005801100a2007c0818d24805f00cc004805d02060044028812d001600fc2bf802f006200dc1be80810db500de0048051001600fc008857f015a1f243ed853d0962007c69884351a5e206469440318022002c0048051007e218c0ec834b06fa0c1c04d8571015a082401087c90eb21f6c54e80e10bb615740c3402f80120144096800b01e500460478008801f002c0048051007e02b2005c0090016003c008805d020500560328102802300cc0288011002a00840c68caa802b00cc0088015198a04b46a68c8f092e03d469a40158066014401f801119ba0df44c38863191e35240658d4511e60364125826903e6008416c8cab0c860162008c12d01f2014401f812d002234ec6a0830d00f202ec5df85131a7a218c0d38d3e8023014401f80c300220c3403c40118b3625ec4ce919f192600bc64b400f8066002c0048051001e04dc0aa8d190022345c044810119110046019813701663462007c00900ba040c019800900a200fc005800f01f633740088c83002a00c466d8097129633a2018c051007e046c0468108802b0024028803f001611b423b87c719b5003e080800f026e00cc028803f00f634d40108cab019e0232007c02b026e02cc02880cf1a7634fc0198d41132e174c1a5835f19520204311400b81460026005810701d2002401f8015029a003a004c00b001e10440048f5301d23dac00f8cd5007a0242005c009002e002c3be401580660052007c033001e00560048f6d007e3ef2007c00f00123da401f8fb8801f003c00d803f01d2305401389951db1003e00480051ea500260078009000200540e840098002007c0048031002a030c00080cf190e34140448d12806300240598015001e00c2016c4c1006e03a200ac161002a00240168002802b00540078001019e40fc00490310b32030c6de90351296083c060846d07ce07bc1258677207205fc81e4015801e00540ab9024802b05840a1400f800a0002004c0150066000400480cf20b200ec683800f01ce03bc2268ef520821fdc3ac40098066000406790590012413c5fc82d9023a00cc0e0885f0b0206d2004c03303d20004067904f01863704819885520a2398c0dc805f09820f0c02080088077007c000403183a20002016c001005a))) (q (ReplayFast.packedGroup 3 0x1c00187d1136610dc286800f001a267c02a400d807e001c00d87d1086e26cc286800f01be00344ca8c151dd5003e019803f20063fec006c981008a292a001c46d01be1edc0198009001611b401f800701be003429e800320063fec22c86d90d9e3ffc340867b046a02943284003801200cc06f846d0a7a1f2401f801b000e252c02b8c151dc63bac0b580af02ce000c76d82b71dca10dc2ab849905610036005846d086a10dc00680038066002401f80070036305408381fd00063f3c4018ee08007002401f80df08b6000c00d89950b063bac5998ee31db632ec5258911043200a410d8355069a0694039400d82d6) (q (ReplayFast.packedGroup 2 0x2e0018001000a00241028207058608e2003c0010006102c0044005800200d400440018002000e00580050006062c00540038066000c00580071ece3d947ad8027125638bc00c85330189001e01980090016000c7b28f5b017e009c04e8f5f004a207404240038016006c074800b008e002c06f801b007e) (ReplayFast.packedGroup 0 0x3000a00040048007040a002c0f5887b0595)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38957 : (runProg 6 (evenMask 217) (s38957,get4 s38957 0) p38957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h71 h74 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s38957 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7615 u83 83),(R u65 Z20 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5671,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z6504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z7021,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z283,Z4912,(R Z7706 u116 116),Z283⟩,⟨Z1142,Z5866,Z1142,Z1142⟩,⟨Z1937,Z6716,Z1937,Z1937⟩,⟨Z2807,Z7352,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z499 74),Z5144,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u74 Z1350 74),(R Z6244 u83 83),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2122,Z6818,Z2122,Z2122⟩,⟨Z3141,Z7433,Z3141,Z3141⟩⟩,⟨⟨Z654,Z5410,Z654,Z654⟩,⟨Z1511,Z6375,Z1511,Z1511⟩,⟨Z2295,Z6938,Z2295,Z2295⟩,⟨Z3512,Z7523,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4738,(R Z7631 u83 83),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1027,Z5706,Z1027,Z1027⟩,⟨Z1756,(R Z6548 u116 116),Z1756,Z1756⟩,⟨(R u48 Z2464 48),Z7300,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u71 Z329 71),Z4932,(R Z7730 u123 123),(R u71 Z329 71)⟩,⟨(R u32 Z1210 32),Z5968,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1969,(R Z6766 u83 83),Z1969,Z1969⟩,⟨(R (R Z2891 u116 116) u119 119),Z7378,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z519,Z5198,Z519,Z519⟩,⟨(R (R Z1408 u83 83) u123 123),Z6282,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2167,Z6836,Z2167,Z2167⟩,⟨Z3207,(R Z7451 u123 123),Z3207,Z3207⟩⟩,⟨⟨Z680,Z5463,Z680,Z680⟩,⟨(R u32 Z1534 32),(R Z6408 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,Z6956,Z2318,Z2318⟩,⟨Z3594,Z7547,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z184,Z4773,Z7660,Z184⟩,⟨(R Z1089 u81 81),Z5752,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1839 u35 35),Z6628,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2484 112),Z7317,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z372,Z5056,(R Z7759 u119 119),Z372⟩,⟨Z1254,Z6044,Z1254,Z1254⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6783,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7398 u83 83),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z560 u67 67),Z5261,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1451 96),Z6307,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z6862,Z2201,Z2201⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7477 u116 116) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z746 u7 7),Z5537,(R Z746 u7 7),(R Z746 u7 7)⟩,⟨(R u32 Z1577 32),(R (R Z6436 u83 83) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,Z6975,Z2342,Z2342⟩,⟨Z3684,(R Z7573 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4858,(R (R Z7676 u116 116) u123 123),(R u65 Z237 65)⟩,⟨Z1117,Z5815,Z1117,Z1117⟩,⟨Z1906,Z6685,Z1906,Z1906⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7335,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5083,Z7816,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1316,Z6072,Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z6801,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3078,(R Z7416 u83 83),Z3078,Z3078⟩⟩,⟨⟨Z622,Z5328,Z622,Z622⟩,⟨Z1486,(R Z6342 u123 123),Z1486,Z1486⟩,⟨(R u48 Z2248 48),(R Z6919 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3397,(R (R Z7497 u83 83) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5586,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1630 32),Z6468,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2376 112),Z6994,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3763,(R (R Z7591 u83 83) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3878,(R (R (R Z7619 u83 83) u116 116) u119 119),(R u65 Z62 65)⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5682,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1655 96),(R Z6512 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R Z7027 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z287,Z4918,(R Z7710 u123 123),Z287⟩,⟨Z1146,Z5870,Z1146,Z1146⟩,⟨Z1953,Z6720,Z1953,Z1953⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7357,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z503 74),Z5160,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1364,Z6250,Z1364,Z1364⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6823 u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7438 u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z659,Z5416,Z659,Z659⟩,⟨Z1515,Z6384,Z1515,Z1515⟩,⟨Z2303,(R Z6942 u119 119),Z2303,Z2303⟩,⟨Z3531,(R Z7527 u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z4746,Z7636,(R u3 Z147 3)⟩,⟨(R (R Z1038 u83 83) u116 116),Z5723,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6560,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2472 112),Z7304,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u71 Z336 71),Z4936,(R Z7744 u119 119),(R u71 Z336 71)⟩,⟨(R u32 Z1219 32),Z5981,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1973,Z6771,Z1973,Z1973⟩,⟨Z2959,Z7382,Z2959,Z2959⟩⟩,⟨⟨(R u3 Z532 3),Z5213,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R (R Z1412 u83 83) u123 123),Z6292,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u74 Z2171 74),(R Z6842 u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3222,Z7463,Z3222,Z3222⟩⟩,⟨⟨(R Z697 u10 10),Z5480,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),(R Z6412 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R Z6961 u83 83),Z2328,Z2328⟩,⟨Z3616,Z7551,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4779,Z7664,(R Z188 u67 67)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5785,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u99 Z1845 99),(R Z6647 u123 123),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2646,(R Z7321 u83 83),Z2646,Z2646⟩⟩,⟨⟨Z379,Z5060,(R Z7797 u116 116),Z379⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6049 u83 83),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2035 48),Z6788,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,Z7403,Z3006,Z3006⟩⟩,⟨⟨(R Z588 u10 10),Z5266,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1458 96),Z6320,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2214 u35 35),Z6866,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7483 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u71 Z761 71),Z5555,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u32 Z1582 32),(R Z6447 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2346,Z6979,Z2346,Z2346⟩,⟨Z3710,(R Z7577 u83 83),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z261,Z4896,(R Z7684 u119 119),Z261⟩,⟨Z1125,Z5834,Z1125,Z1125⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6691 u119 119),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2774,(R Z7339 u119 119),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z449 65),Z5097,(R (R Z7821 u116 116) u123 123),(R u65 Z449 65)⟩,⟨(R Z1333 u10 10),Z6084,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2073 112),Z6805,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3101 u123 123),(R Z7420 u83 83),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5355,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1498,(R Z6349 u83 83),Z1498,Z1498⟩,⟨(R u48 Z2259 48),Z6924,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3437,Z7502,Z3437,Z3437⟩⟩,⟨⟨Z883,Z5644,Z883,Z883⟩,⟨(R u32 Z1636 32),(R Z6480 u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z6998,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3828,(R (R Z7595 u83 83) u123 123),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3882,(R (R Z7623 u83 83) u119 119),(R u74 (R u65 Z66 65) 74)⟩,⟨Z999,Z5694,Z999,Z999⟩,⟨Z1712,(R Z6519 u119 119),Z1712,Z1712⟩,⟨(R u112 Z2434 112),(R Z7034 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z293,Z4922,(R Z7714 u119 119),Z293⟩,⟨Z1159,Z5895,Z1159,Z1159⟩,⟨Z1957,(R Z6725 u116 116),Z1957,Z1957⟩,⟨Z2847,Z7370,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z507 74),Z5168,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1375,Z6261,Z1375,Z1375⟩,⟨Z2141,(R Z6827 u123 123),Z2141,Z2141⟩,⟨Z3175,(R Z7442 u123 123),Z3175,Z3175⟩⟩,⟨⟨Z665,Z5429,Z665,Z665⟩,⟨(R u32 Z1520 32),(R Z6396 u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2308,(R Z6946 u83 83),Z2308,Z2308⟩,⟨Z3542,Z7539,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z160,Z4751,Z7644,Z160⟩,⟨Z1042,Z5733,Z1042,Z1042⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z6608 u116 116),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u112 Z2476 112),Z7308,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u71 Z346 71),Z4978,(R Z7748 u116 116),(R u71 Z346 71)⟩,⟨(R u96 Z1235 96),Z6012,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,(R Z6775 u119 119),Z1977,Z1977⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7386 u116 116) u123 123),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z542,Z5226,Z542,Z542⟩,⟨(R u32 Z1426 32),(R Z6298 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),(R Z6846 u123 123),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3235,Z7467,Z3235,Z3235⟩⟩,⟨⟨(R u74 Z714 74),Z5505,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1558 96),(R Z6422 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R Z6966 u83 83),Z2333,Z2333⟩,⟨Z3620,(R Z7563 u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4825,Z7668,(R Z192 u67 67)⟩,⟨Z1099,Z5792,Z1099,Z1099⟩,⟨(R u99 Z1853 99),(R (R Z6660 u116 116) u119 119),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7326 u83 83) u116 116),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u71 Z385 71),Z5064,Z7802,(R u71 Z385 71)⟩,⟨(R Z1301 u81 81),Z6053,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2044 48),Z6792,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7407 u119 119),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z595 74),Z5284,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1474,(R Z6326 u116 116),Z1474,Z1474⟩,⟨(R u99 Z2226 99),(R (R Z6870 u116 116) u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3335,(R Z7488 u123 123),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z767 71),Z5576,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨(R u96 Z1602 96),Z6452,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z6984,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3735,(R (R Z7582 u83 83) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4903,Z7690,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1130,Z5849,Z1130,Z1130⟩,⟨Z1927,(R Z6698 u119 119),Z1927,Z1927⟩,⟨(R (R Z2781 u114 114) u117 117),Z7343,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z488 74),Z5114,Z7826,(R u74 Z488 74)⟩,⟨Z1338,Z6100,Z1338,Z1338⟩,⟨Z2083,(R Z6810 u83 83),Z2083,Z2083⟩,⟨Z3109,Z7424,Z3109,Z3109⟩⟩,⟨⟨Z645,Z5362,Z645,Z645⟩,⟨Z1502,Z6353,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z6928 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3454,Z7507,Z3454,Z3454⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5658,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),(R Z6488 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R Z7012 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3832,(R Z7607 u83 83),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4734,(R (R Z7627 u83 83) u119 119),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1008,Z5700,Z1008,Z1008⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6532,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2456 48),Z7295,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z297,Z4927,(R Z7723 u119 119),Z297⟩,⟨(R u71 Z1177 71),Z5953,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1962,(R Z6729 u123 123),Z1962,Z1962⟩,⟨Z2865,Z7374,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z511 74),Z5186,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1385,Z6274,Z1385,Z1385⟩,⟨(R Z2162 u10 10),Z6832,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3184,(R Z7447 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z669,Z5453,Z669,Z669⟩,⟨(R u32 Z1530 32),(R Z6402 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,Z6951,Z2312,Z2312⟩,⟨Z3569,Z7543,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z179,Z4768,(R Z7648 u119 119),Z179⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5746,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1830,Z6617,Z1830,Z1830⟩,⟨(R u112 Z2480 112),Z7313,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z5039,(R Z7752 u123 123),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u96 Z1242 96),Z6038,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2002 u7 7) u35 35),Z6779,(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨Z2991,Z7391,Z2991,Z2991⟩⟩,⟨⟨Z550,Z5247,Z550,Z550⟩,⟨(R u96 Z1444 96),Z6302,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),Z6858,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3262 u119 119) u123 123),Z7473,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z736,Z5521,Z736,Z736⟩,⟨(R u32 Z1573 32),(R (R Z6426 u83 83) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,(R Z6970 u83 83),Z2338,Z2338⟩,⟨Z3656,(R Z7568 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4852,Z7672,(R u65 Z227 65)⟩,⟨Z1104,Z5809,Z1104,Z1104⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6672 u116 116),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2748,(R (R Z7330 u83 83) u123 123),Z2748,Z2748⟩⟩,⟨⟨Z405,Z5069,(R (R Z7806 u116 116) u123 123),Z405⟩,⟨Z1307,Z6061,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z6796,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R Z7411 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z606 74),Z5306,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1481,(R Z6334 u119 119),Z1481,Z1481⟩,⟨(R Z2238 u123 123),Z6882,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3341,(R Z7493 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5582,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z6461,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z6989,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3759,(R (R Z7586 u83 83) u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z275,Z4907,Z7694,Z275⟩,⟨Z1137,Z5862,Z1137,Z1137⟩,⟨Z1932,Z6708,Z1932,Z1932⟩,⟨(R Z2786 u114 114),Z7348,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 Z495 74),Z5137,(R (R Z7833 u116 116) u119 119),(R u74 Z495 74)⟩,⟨Z1342,Z6240,Z1342,Z1342⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6814 u83 83) u119 119),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7429,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z650,Z5386,Z650,Z650⟩,⟨Z1507,Z6364,Z1507,Z1507⟩,⟨(R u112 Z2281 112),(R Z6933 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3462,Z7514,Z3462,Z3462⟩⟩,⟨⟨Z926,Z5662,Z926,Z926⟩,⟨(R u96 Z1647 96),Z6496,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z7017,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3862,(R Z7611 u83 83),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R (R Z7616 u83 83) u123 123),(R u65 Z21 65)⟩,⟨(R u3 Z942 3),Z5676,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1652 96),Z6505,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R (R Z7023 u116 116) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z284,Z4913,Z7707,Z284⟩,⟨Z1143,Z5867,Z1143,Z1143⟩,⟨Z1943,Z6717,Z1943,Z1943⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7354,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z500 74),Z5145,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1353 74),Z6245,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6819,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7434,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z656,Z5411,Z656,Z656⟩,⟨Z1512,(R Z6377 u116 116),Z1512,Z1512⟩,⟨Z2300,Z6939,Z2300,Z2300⟩,⟨Z3515,Z7524,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u7 7) u35 35),Z4740,(R (R Z7632 u83 83) u123 123),(R (R (R u3 Z113 3) u7 7) u35 35)⟩,⟨Z1029,Z5707,Z1029,Z1029⟩,⟨(R (R Z1759 u97 97) u114 114),Z6549,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2467 48),(R Z7301 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u71 Z330 71),Z4933,Z7741,(R u71 Z330 71)⟩,⟨(R u32 Z1215 32),Z5973,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1970,Z6767,Z1970,Z1970⟩,⟨(R Z2892 u116 116),(R Z7379 u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u3 Z529 3),Z5204,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R Z1409 u123 123),Z6284,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2168,Z6838,Z2168,Z2168⟩,⟨Z3208,Z7452,Z3208,Z3208⟩⟩,⟨⟨(R Z693 u10 10),Z5473,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1535 32),(R Z6409 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,(R Z6957 u123 123),Z2319,Z2319⟩,⟨Z3595,(R Z7548 u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z185,Z4774,(R Z7661 u116 116),Z185⟩,⟨(R (R Z1090 u81 81) u117 117),Z5760,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z1840 u35 35),(R Z6632 u116 116),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2485 112),(R Z7318 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z374 u7 7),Z5057,Z7760,(R Z374 u7 7)⟩,⟨Z1255,Z6045,Z1255,Z1255⟩,⟨(R u71 Z2018 71),Z6785,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7399,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z562 u67 67),Z5263,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1452 96),Z6308,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,(R Z6863 u116 116),Z2205,Z2205⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7478 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z5538,Z747,Z747⟩,⟨(R u32 Z1578 32),(R Z6440 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,(R Z6976 u116 116),Z2343,Z2343⟩,⟨Z3686,(R (R Z7574 u83 83) u119 119),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4871,(R Z7677 u116 116),(R u65 Z238 65)⟩,⟨Z1119,Z5816,Z1119,Z1119⟩,⟨(R (R Z1918 u97 97) u117 117),Z6686,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7336,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z443 65),Z5087,(R Z7817 u123 123),(R u65 Z443 65)⟩,⟨Z1325,Z6076,Z1325,Z1325⟩,⟨(R u112 Z2067 112),(R Z6802 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3094,(R (R Z7417 u83 83) u116 116),Z3094,Z3094⟩⟩,⟨⟨Z628,Z5339,Z628,Z628⟩,⟨Z1489,(R Z6344 u123 123),Z1489,Z1489⟩,⟨(R u48 Z2253 48),Z6920,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3399,(R Z7498 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5597,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1632 32),(R Z6469 u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R Z6995 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3764,(R Z7592 u83 83),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3879,(R (R Z7620 u83 83) u116 116),(R u74 (R u65 Z63 65) 74)⟩,⟨Z989,Z5684,Z989,Z989⟩,⟨(R u96 Z1656 96),Z6514,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R Z7031 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z288,Z4919,Z7711,Z288⟩,⟨Z1147,Z5871,Z1147,Z1147⟩,⟨Z1954,Z6721,Z1954,Z1954⟩,⟨Z2840,(R Z7358 u119 119),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z5163,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1369,Z6252,Z1369,Z1369⟩,⟨(R (R Z2135 u97 97) u121 121),Z6824,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7439,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z660,Z5417,Z660,Z660⟩,⟨Z1516,(R Z6386 u119 119),Z1516,Z1516⟩,⟨Z2304,Z6943,Z2304,Z2304⟩,⟨Z3533,Z7528,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4747,Z7638,(R u3 Z151 3)⟩,⟨(R (R Z1039 u83 83) u116 116),Z5724,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6563 u123 123),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R Z7305 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u71 Z340 71),Z4940,Z7745,(R u71 Z340 71)⟩,⟨(R u32 Z1221 32),Z5998,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1974,Z6772,Z1974,Z1974⟩,⟨Z2962,(R Z7383 u116 116),Z2962,Z2962⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5217,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u32 Z1414 32),Z6293,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2172 74),Z6843,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3228,(R Z7464 u119 119),Z3228,Z3228⟩⟩,⟨⟨(R u74 Z702 74),Z5493,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1549 96),(R Z6418 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R Z6963 u83 83),Z2329,Z2329⟩,⟨Z3617,(R (R Z7553 u116 116) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4782,(R Z7665 u123 123),(R Z189 u67 67)⟩,⟨Z1095,Z5787,Z1095,Z1095⟩,⟨(R u99 Z1846 99),(R Z6648 u123 123),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2647,(R Z7322 u83 83),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z380 71),Z5061,Z7798,(R u71 Z380 71)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6050 u83 83),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2038 48),(R Z6789 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,Z7404,Z3009,Z3009⟩⟩,⟨⟨Z590,Z5267,Z590,Z590⟩,⟨Z1466,Z6321,Z1466,Z1466⟩,⟨(R u99 Z2217 99),(R Z6867 u123 123),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7485 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z763,Z5557,Z763,Z763⟩,⟨(R u96 Z1599 96),(R Z6448 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2347,(R Z6980 u123 123),Z2347,Z2347⟩,⟨Z3712,(R Z7578 u83 83),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z262,Z4897,Z7686,Z262⟩,⟨Z1126,Z5835,Z1126,Z1126⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6692 u119 119),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2775,Z7340,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z450 65),Z5100,(R Z7822 u116 116),(R u65 Z450 65)⟩,⟨Z1335,(R Z6088 u119 119),Z1335,Z1335⟩,⟨(R u112 Z2074 112),(R Z6806 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3103 u116 116) u123 123),(R (R Z7421 u83 83) u123 123),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z5358,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1499,(R Z6350 u83 83),Z1499,Z1499⟩,⟨(R u48 Z2261 48),Z6925,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,Z7504,Z3439,Z3439⟩⟩,⟨⟨Z894,Z5646,Z894,Z894⟩,⟨(R u32 Z1637 32),Z6481,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2387 112),(R Z6999 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3829,(R Z7596 u83 83),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7624 u83 83),(R u65 Z67 65)⟩,⟨Z1002,Z5697,Z1002,Z1002⟩,⟨Z1723,(R Z6520 u119 119),Z1723,Z1723⟩,⟨(R u112 Z2435 112),Z7035,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z294,Z4923,Z7715,Z294⟩,⟨Z1161,(R Z5930 u116 116),Z1161,Z1161⟩,⟨Z1958,Z6726,Z1958,Z1958⟩,⟨Z2852,(R Z7371 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z508 74),Z5183,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1376,Z6262,Z1376,Z1376⟩,⟨Z2144,Z6828,Z2144,Z2144⟩,⟨Z3180,Z7443,Z3180,Z3180⟩⟩,⟨⟨Z666,Z5434,Z666,Z666⟩,⟨(R u32 Z1521 32),Z6398,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2309,Z6947,Z2309,Z2309⟩,⟨Z3563,(R Z7540 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z161,Z4757,Z7645,Z161⟩,⟨Z1044,Z5743,Z1044,Z1044⟩,⟨(R u115 (R u99 Z1808 99) 115),Z6609,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u112 Z2477 112),Z7309,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z5001,Z7749,(R u71 (R Z347 u67 67) 71)⟩,⟨(R u96 Z1236 96),Z6020,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1980,Z6776,Z1980,Z1980⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7387 u116 116),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z544,Z5228,Z544,Z544⟩,⟨(R u32 Z1431 32),(R Z6299 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z6847,Z2179,Z2179⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7468 u116 116),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R u74 Z715 74),Z5506,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1559 96),(R Z6423 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,(R (R Z6967 u83 83) u119 119),Z2334,Z2334⟩,⟨Z3652,(R Z7564 u123 123),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4827,(R Z7669 u119 119),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,Z5794,Z1100,Z1100⟩,⟨(R Z1870 u116 116),(R Z6664 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7327 u83 83),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u71 Z386 71),Z5065,(R Z7803 u116 116),(R u71 Z386 71)⟩,⟨(R (R Z1304 u81 81) u121 121),Z6056,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2045 48),(R Z6793 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7408,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z599,Z5303,Z599,Z599⟩,⟨Z1475,(R Z6328 u116 116),Z1475,Z1475⟩,⟨Z2228,(R Z6871 u116 116),Z2228,Z2228⟩,⟨Z3337,(R Z7489 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z768 71),Z5577,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u96 Z1603 96),Z6453,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z6985,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3738,(R Z7583 u83 83),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4904,(R Z7691 u116 116),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1131,Z5852,Z1131,Z1131⟩,⟨Z1929,(R Z6700 u119 119),Z1929,Z1929⟩,⟨(R (R Z2782 u114 114) u117 117),Z7345,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z489 74),Z5116,(R Z7829 u119 119),(R u74 Z489 74)⟩,⟨(R u74 Z1339 74),Z6234,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2084,(R Z6811 u83 83),Z2084,Z2084⟩,⟨Z3115,Z7426,Z3115,Z3115⟩⟩,⟨⟨Z646,Z5368,Z646,Z646⟩,⟨Z1503,Z6356,Z1503,Z1503⟩,⟨(R u112 Z2275 112),Z6929,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3456,(R Z7508 u119 119),Z3456,Z3456⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5659,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),Z6489,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R Z7014 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3859,(R (R Z7608 u83 83) u119 119),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4735,(R (R (R Z7628 u83 83) u119 119) u123 123),(R u65 Z71 65)⟩,⟨Z1009,Z5701,Z1009,Z1009⟩,⟨Z1749,Z6541,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z7296,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z298,Z4928,(R Z7725 u123 123),Z298⟩,⟨(R u71 Z1188 71),Z5955,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z1963,Z6730,Z1963,Z1963⟩,⟨Z2866,(R Z7375 u123 123),Z2866,Z2866⟩⟩,⟨⟨Z512,Z5189,Z512,Z512⟩,⟨Z1389,Z6276,Z1389,Z1389⟩,⟨Z2164,(R Z6833 u116 116),Z2164,Z2164⟩,⟨Z3189,Z7448,Z3189,Z3189⟩⟩,⟨⟨Z670,Z5455,Z670,Z670⟩,⟨(R u32 Z1531 32),(R Z6403 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,Z6952,Z2313,Z2313⟩,⟨Z3579,(R Z7544 u123 123),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z180,Z4769,Z7649,Z180⟩,⟨Z1070,Z5748,Z1070,Z1070⟩,⟨Z1832,Z6620,Z1832,Z1832⟩,⟨(R u112 Z2481 112),(R Z7314 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z5044,Z7753,(R u71 (R Z352 u67 67) 71)⟩,⟨(R u96 Z1244 96),Z6040,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u99 Z2004 99),(R Z6780 u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7392 u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z551,Z5257,Z551,Z551⟩,⟨(R u96 Z1445 96),Z6304,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R Z6859 u119 119),Z2183,Z2183⟩,⟨Z3264,(R Z7474 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z737,Z5526,Z737,Z737⟩,⟨(R u32 Z1574 32),(R (R Z6428 u83 83) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,Z6971,Z2339,Z2339⟩,⟨Z3660,(R Z7570 u83 83),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4854,(R Z7673 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5810,Z1105,Z1105⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6676 u119 119),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2749,(R Z7331 u83 83),Z2749,Z2749⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5070,(R Z7807 u116 116),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1309,Z6062,Z1309,Z1309⟩,⟨(R u112 Z2058 112),Z6798,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3060,(R Z7412 u83 83),Z3060,Z3060⟩⟩,⟨⟨Z616,Z5309,Z616,Z616⟩,⟨Z1483,(R Z6336 u119 119),Z1483,Z1483⟩,⟨Z2242,(R Z6883 u123 123),Z2242,Z2242⟩,⟨Z3393,(R Z7494 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5583,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z6464,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R Z6990 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3760,(R Z7587 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z277,Z4908,(R Z7695 u123 123),Z277⟩,⟨Z1138,Z5863,Z1138,Z1138⟩,⟨Z1933,(R Z6709 u123 123),Z1933,Z1933⟩,⟨Z2795,(R Z7349 u119 119),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z496 74),Z5139,(R (R Z7839 u116 116) u119 119),(R u74 Z496 74)⟩,⟨(R u74 Z1343 74),(R Z6241 u83 83),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2110,(R Z6815 u83 83),Z2110,Z2110⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7430 u119 119),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z651,Z5389,Z651,Z651⟩,⟨Z1508,Z6369,Z1508,Z1508⟩,⟨(R u112 Z2285 112),Z6934,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3465,Z7515,Z3465,Z3465⟩⟩,⟨⟨(R Z930 u81 81),Z5667,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1648 96),Z6501,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R Z7018 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3863,(R (R Z7612 u83 83) u116 116),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7617 u83 83),(R u65 Z28 65)⟩,⟨(R u3 Z944 3),Z5679,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1653 96),Z6507,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R Z7024 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z285,Z4916,(R Z7708 u119 119),Z285⟩,⟨Z1144,Z5868,Z1144,Z1144⟩,⟨Z1948,(R Z6718 u83 83),Z1948,Z1948⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7355,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z501 74),Z5146,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1355,Z6246,Z1355,Z1355⟩,⟨(R Z2131 u97 97),Z6821,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7436,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z657,Z5413,Z657,Z657⟩,⟨Z1513,(R Z6380 u116 116),Z1513,Z1513⟩,⟨Z2301,(R Z6940 u116 116),Z2301,Z2301⟩,⟨Z3528,(R Z7525 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z4742,Z7633,Z141⟩,⟨(R Z1036 u83 83),Z5720,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1760 u97 97),Z6552,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2469 48),Z7302,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u71 Z334 71),Z4934,(R Z7742 u116 116),(R u71 Z334 71)⟩,⟨(R u32 Z1216 32),(R Z5977 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1971,Z6768,Z1971,Z1971⟩,⟨Z2946,Z7380,Z2946,Z2946⟩⟩,⟨⟨(R u3 Z530 3),Z5211,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z6286 u123 123),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u74 Z2169 74),Z6840,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3210,Z7461,Z3210,Z3210⟩⟩,⟨⟨(R Z694 u10 10),Z5476,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1546 96),(R Z6410 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,(R Z6959 u83 83),Z2326,Z2326⟩,⟨Z3614,Z7549,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z186,Z4775,Z7662,Z186⟩,⟨(R (R Z1091 u81 81) u117 117),Z5779,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1843 u35 35),(R Z6640 u119 119),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2487 112),Z7319,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z377 u7 7),Z5058,(R Z7763 u119 119),(R Z377 u7 7)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z6046,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6786,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2998 u114 114),Z7400,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z5264,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1456 96),Z6310,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2208,Z6864,Z2208,Z2208⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7479 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z748 u7 7),Z5540,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1580 32),(R (R Z6444 u83 83) u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,Z6977,Z2344,Z2344⟩,⟨Z3707,(R Z7575 u83 83),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4874,Z7679,(R u65 Z239 65)⟩,⟨Z1121,Z5831,Z1121,Z1121⟩,⟨(R Z1919 u97 97),Z6688,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7337 u116 116),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z446 65),Z5091,(R Z7818 u116 116),(R u65 Z446 65)⟩,⟨Z1329,(R Z6080 u116 116),Z1329,Z1329⟩,⟨(R u112 Z2070 112),Z6803,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7418 u83 83),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z634,Z5352,Z634,Z634⟩,⟨Z1490,Z6346,Z1490,Z1490⟩,⟨(R u48 Z2254 48),Z6921,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,(R (R Z7499 u83 83) u123 123),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5603,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1633 32),(R Z6472 u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),Z6996,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3826,(R (R Z7593 u83 83) u119 119),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3880,(R (R (R Z7621 u83 83) u116 116) u123 123),(R u65 Z64 65)⟩,⟨Z992,Z5686,Z992,Z992⟩,⟨(R u96 Z1657 96),Z6516,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R (R Z7032 u119 119) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z289,Z4920,(R Z7712 u116 116),Z289⟩,⟨Z1148,Z5872,Z1148,Z1148⟩,⟨Z1955,Z6723,Z1955,Z1955⟩,⟨Z2841,(R Z7360 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z505 74),Z5164,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1370,Z6253,Z1370,Z1370⟩,⟨Z2136,(R Z6825 u119 119),Z2136,Z2136⟩,⟨Z3158,(R Z7440 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z663,Z5422,Z663,Z663⟩,⟨Z1517,(R Z6388 u119 119),Z1517,Z1517⟩,⟨Z2306,(R Z6944 u123 123),Z2306,Z2306⟩,⟨Z3536,(R Z7529 u123 123),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z4748,Z7640,Z158⟩,⟨(R (R Z1040 u83 83) u116 116),Z5727,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u99 Z1796 99),Z6604,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2474 112),Z7306,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u71 Z341 71),Z4948,(R Z7746 u123 123),(R u71 Z341 71)⟩,⟨(R u96 Z1229 96),Z6004,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1975,(R Z6773 u116 116),Z1975,Z1975⟩,⟨Z2965,(R (R Z7384 u116 116) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z539,Z5221,Z539,Z539⟩,⟨(R u32 Z1420 32),Z6294,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,(R Z6844 u119 119),Z2176,Z2176⟩,⟨Z3229,Z7465,Z3229,Z3229⟩⟩,⟨⟨(R u74 Z703 74),Z5501,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1556 96),(R Z6420 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2331,(R Z6964 u83 83),Z2331,Z2331⟩,⟨Z3618,(R Z7557 u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4802,Z7666,(R Z190 u67 67)⟩,⟨Z1096,Z5788,Z1096,Z1096⟩,⟨(R u99 Z1848 99),Z6652,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2648,(R Z7324 u83 83),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z382 71),Z5062,(R Z7799 u119 119),(R u71 Z382 71)⟩,⟨Z1281,(R Z6051 u83 83),Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z6790,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,(R Z7405 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z591 u10 10),Z5272,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1471,Z6322,Z1471,Z1471⟩,⟨Z2219,Z6868,Z2219,Z2219⟩,⟨Z3331,(R Z7486 u123 123),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z764 71),Z5573,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u96 Z1600 96),Z6449,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z6981,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3716,(R Z7580 u83 83),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z263,Z4900,(R Z7687 u123 123),Z263⟩,⟨Z1127,Z5837,Z1127,Z1127⟩,⟨Z1924,(R (R Z6696 u119 119) u123 123),Z1924,Z1924⟩,⟨Z2776,(R Z7341 u123 123),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z452 65),Z5101,(R Z7823 u119 119),(R u65 Z452 65)⟩,⟨(R u74 Z1336 74),Z6092,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2076 112),(R Z6807 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R Z7422 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5359,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1500,(R Z6351 u83 83),Z1500,Z1500⟩,⟨(R u112 Z2269 112),(R Z6926 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3451,Z7505,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5649,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1639 32),Z6484,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),(R Z7010 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3830,(R Z7605 u83 83),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3886,(R (R Z7625 u83 83) u123 123),(R u65 Z68 65)⟩,⟨Z1004,Z5698,Z1004,Z1004⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6524,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2436 112),Z7293,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z295,Z4924,Z7717,Z295⟩,⟨Z1163,Z5934,Z1163,Z1163⟩,⟨Z1959,(R Z6727 u119 119),Z1959,Z1959⟩,⟨Z2853,Z7372,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z509 74),Z5184,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1378,Z6266,Z1378,Z1378⟩,⟨(R Z2158 u10 10),Z6829,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3181,Z7445,Z3181,Z3181⟩⟩,⟨⟨Z667,Z5439,Z667,Z667⟩,⟨(R u32 Z1522 32),Z6400,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,Z6948,Z2310,Z2310⟩,⟨Z3564,Z7541,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z4763,(R Z7646 u116 116),(R (R Z167 u2 2) u132 132)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5744,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z6612,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R u112 Z2478 112),Z7310,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z5007,(R Z7750 u119 119),(R u71 (R Z348 u67 67) 71)⟩,⟨(R u96 Z1238 96),(R Z6024 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1991,(R Z6777 u123 123),Z1991,Z1991⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7388 u119 119),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z545,Z5231,Z545,Z545⟩,⟨(R u32 Z1432 32),(R Z6300 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2180 74),Z6856,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3259 u119 119) u123 123),Z7469,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z721,Z5507,Z721,Z721⟩,⟨(R u96 Z1560 96),(R Z6424 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,(R Z6968 u83 83),Z2335,Z2335⟩,⟨Z3653,Z7565,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4848,Z7670,(R u65 Z225 65)⟩,⟨Z1101,Z5801,Z1101,Z1101⟩,⟨Z1871,(R (R Z6668 u116 116) u123 123),Z1871,Z1871⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7328 u83 83) u119 119),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z391,Z5067,(R (R Z7804 u116 116) u119 119),Z391⟩,⟨(R (R Z1305 u81 81) u121 121),Z6058,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2047 48),Z6794,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7409 u123 123),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z600,Z5304,Z600,Z600⟩,⟨Z1477,Z6330,Z1477,Z1477⟩,⟨(R u99 Z2230 99),(R Z6873 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3339,(R Z7490 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z773,Z5580,Z773,Z773⟩,⟨(R u96 Z1604 96),Z6455,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),(R Z6986 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3741,(R (R Z7584 u83 83) u119 119),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4905,Z7692,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1133,Z5854,Z1133,Z1133⟩,⟨Z1930,(R Z6704 u123 123),Z1930,Z1930⟩,⟨(R (R Z2783 u114 114) u117 117),Z7346,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z491 74),Z5127,Z7831,(R u74 Z491 74)⟩,⟨Z1340,Z6237,Z1340,Z1340⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6812 u83 83) u116 116),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3121,Z7427,Z3121,Z3121⟩⟩,⟨⟨Z647,Z5372,Z647,Z647⟩,⟨Z1504,Z6361,Z1504,Z1504⟩,⟨(R u112 Z2279 112),(R Z6930 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3458,Z7509,Z3458,Z3458⟩⟩,⟨⟨Z920,Z5660,Z920,Z920⟩,⟨(R u96 Z1645 96),Z6492,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z7015,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3860,(R Z7609 u83 83),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4736,(R (R Z7629 u83 83) u119 119),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1014,Z5702,Z1014,Z1014⟩,⟨Z1751,Z6543,Z1751,Z1751⟩,⟨(R u48 Z2460 48),Z7297,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z299,Z4929,Z7726,Z299⟩,⟨(R (R Z1196 u83 83) u119 119),Z5956,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1967,Z6764,Z1967,Z1967⟩,⟨(R (R Z2887 u116 116) u119 119),Z7376,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R u3 Z517 3),Z5191,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1398,(R Z6278 u119 119),Z1398,Z1398⟩,⟨Z2165,Z6834,Z2165,Z2165⟩,⟨Z3192,(R Z7449 u119 119),Z3192,Z3192⟩⟩,⟨⟨Z671,Z5459,Z671,Z671⟩,⟨(R u32 Z1532 32),(R Z6404 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,(R Z6953 u116 116),Z2314,Z2314⟩,⟨Z3589,Z7545,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z182,Z4770,(R Z7650 u123 123),Z182⟩,⟨Z1076,Z5749,Z1076,Z1076⟩,⟨Z1834,(R Z6624 u123 123),Z1834,Z1834⟩,⟨(R u112 Z2482 112),Z7315,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z353,Z5048,(R (R Z7755 u116 116) u119 119),Z353⟩,⟨(R u96 Z1245 96),Z6041,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6781,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7393 u119 119) u123 123),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z557,Z5259,Z557,Z557⟩,⟨(R u96 Z1446 96),Z6305,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z6860,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7475 u116 116) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z740,Z5528,Z740,Z740⟩,⟨(R u32 Z1575 32),(R Z6430 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,Z6972,Z2340,Z2340⟩,⟨Z3672,(R Z7571 u83 83),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4855,(R (R Z7674 u116 116) u119 119),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5813,Z1114,Z1114⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6680,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2750,Z7332,Z2750,Z2750⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5071,Z7811,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1312,Z6063,Z1312,Z1312⟩,⟨(R u112 Z2061 112),Z6799,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3061,(R Z7413 u83 83),Z3061,Z3061⟩⟩,⟨⟨Z618,Z5312,Z618,Z618⟩,⟨Z1484,Z6338,Z1484,Z1484⟩,⟨(R u48 Z2243 48),Z6917,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3394,(R (R Z7495 u83 83) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5584,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z6465,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z6991,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3761,(R Z7589 u83 83),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z281,Z4910,Z7696,Z281⟩,⟨Z1140,Z5864,Z1140,Z1140⟩,⟨Z1934,(R Z6712 u123 123),Z1934,Z1934⟩,⟨Z2796,Z7350,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z497 74),Z5141,(R Z7843 u119 119),(R u74 Z497 74)⟩,⟨(R u74 Z1347 74),(R Z6242 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2113,(R (R Z6816 u83 83) u123 123),Z2113,Z2113⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7431,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z652,Z5408,Z652,Z652⟩,⟨Z1509,Z6372,Z1509,Z1509⟩,⟨(R u112 Z2286 112),Z6935,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3467,(R Z7516 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5668,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z6502,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z7019,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3864,(R Z7613 u83 83),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3877,(R (R Z7618 u83 83) u116 116),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u3 Z953 3),Z5681,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1654 96),Z6508,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),(R Z7026 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z286,Z4917,Z7709,Z286⟩,⟨Z1145,Z5869,Z1145,Z1145⟩,⟨Z1951,Z6719,Z1951,Z1951⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7356 u116 116),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z502 74),Z5147,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1360,Z6248,Z1360,Z1360⟩,⟨(R (R Z2133 u97 97) u121 121),Z6822,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R Z3155 u117 117),Z7437,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z658,Z5414,Z658,Z658⟩,⟨Z1514,Z6381,Z1514,Z1514⟩,⟨Z2302,Z6941,Z2302,Z2302⟩,⟨Z3530,Z7526,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4744,Z7635,(R u3 Z146 3)⟩,⟨(R (R Z1037 u83 83) u116 116),Z5721,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6556 u119 119),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R Z7303 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u71 Z335 71),Z4935,Z7743,(R u71 Z335 71)⟩,⟨(R u32 Z1218 32),(R Z5978 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6769,Z1972,Z1972⟩,⟨Z2958,(R Z7381 u123 123),Z2958,Z2958⟩⟩,⟨⟨Z531,Z5212,Z531,Z531⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6288 u123 123),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2170,Z6841,Z2170,Z2170⟩,⟨Z3211,(R Z7462 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z695,Z5477,Z695,Z695⟩,⟨(R u96 Z1547 96),(R Z6411 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R Z6960 u83 83),Z2327,Z2327⟩,⟨Z3615,(R Z7550 u123 123),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z187,Z4777,(R Z7663 u119 119),Z187⟩,⟨(R (R Z1093 u81 81) u117 117),Z5780,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1844,Z6644,Z1844,Z1844⟩,⟨Z2645,(R Z7320 u83 83),Z2645,Z2645⟩⟩,⟨⟨(R Z378 u7 7),Z5059,(R Z7768 u123 123),(R Z378 u7 7)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6048,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2032 48),(R Z6787 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,Z7401,Z3005,Z3005⟩⟩,⟨⟨(R Z564 u67 67),Z5265,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1457 96),Z6318,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2211 u35 35),(R Z6865 u119 119),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7482,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z749 u7 7),Z5541,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u32 Z1581 32),(R Z6445 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,(R Z6978 u119 119),Z2345,Z2345⟩,⟨Z3708,(R (R Z7576 u83 83) u123 123),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z247,Z4875,Z7681,Z247⟩,⟨Z1122,Z5833,Z1122,Z1122⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6689 u119 119),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7338,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z447 65),Z5093,(R (R Z7819 u116 116) u119 119),(R u65 Z447 65)⟩,⟨(R Z1330 u10 10),Z6081,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2071 112),(R Z6804 u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7419 u83 83) u119 119),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5353,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1497,Z6348,Z1497,Z1497⟩,⟨(R u48 Z2255 48),Z6922,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,(R Z7500 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5624,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1634 32),Z6476,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2385 112),(R Z6997 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3827,(R Z7594 u83 83),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3881,(R (R Z7622 u83 83) u116 116),(R u65 Z65 65)⟩,⟨Z993,Z5692,Z993,Z993⟩,⟨(R u96 Z1658 96),(R Z6517 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),(R Z7033 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z292,Z4921,Z7713,Z292⟩,⟨Z1152,Z5879,Z1152,Z1152⟩,⟨Z1956,Z6724,Z1956,Z1956⟩,⟨Z2843,Z7361,Z2843,Z2843⟩⟩,⟨⟨(R u74 Z506 74),Z5167,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1374,Z6254,Z1374,Z1374⟩,⟨Z2138,Z6826,Z2138,Z2138⟩,⟨Z3163,Z7441,Z3163,Z3163⟩⟩,⟨⟨Z664,Z5427,Z664,Z664⟩,⟨Z1518,Z6392,Z1518,Z1518⟩,⟨Z2307,Z6945,Z2307,Z2307⟩,⟨Z3540,Z7530,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z4749,Z7642,Z159⟩,⟨(R Z1041 u116 116),Z5731,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u115 (R u99 Z1797 99) 115),(R Z6606 u116 116),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u112 Z2475 112),(R Z7307 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u71 Z342 71),Z4957,Z7747,(R u71 Z342 71)⟩,⟨(R u96 Z1232 96),(R Z6008 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1976,Z6774,Z1976,Z1976⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7385 u116 116),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z541,Z5224,Z541,Z541⟩,⟨(R u32 Z1424 32),(R Z6297 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2177 74),Z6845,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3234,(R Z7466 u123 123),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z704 74),Z5502,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1557 96),(R Z6421 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,(R (R Z6965 u83 83) u116 116),Z2332,Z2332⟩,⟨Z3619,(R Z7561 u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4812,(R Z7667 u116 116),(R Z191 u67 67)⟩,⟨Z1098,Z5791,Z1098,Z1098⟩,⟨(R u99 Z1851 99),(R Z6656 u116 116),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7325 u83 83),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u71 Z383 71),Z5063,(R Z7801 u123 123),(R u71 Z383 71)⟩,⟨Z1292,(R Z6052 u83 83),Z1292,Z1292⟩,⟨(R u48 Z2041 48),(R Z6791 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7406,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z593 74),Z5280,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1472,Z6324,Z1472,Z1472⟩,⟨(R u99 Z2224 99),(R Z6869 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3333,Z7487,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z765 71),Z5574,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u96 Z1601 96),Z6450,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z6982,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3733,(R Z7581 u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z267,Z4901,Z7689,Z267⟩,⟨Z1128,Z5844,Z1128,Z1128⟩,⟨Z1925,(R Z6697 u119 119),Z1925,Z1925⟩,⟨Z2780,Z7342,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z486 74),Z5111,(R Z7825 u123 123),(R u74 Z486 74)⟩,⟨Z1337,(R Z6095 u123 123),Z1337,Z1337⟩,⟨Z2079,(R Z6808 u83 83),Z2079,Z2079⟩,⟨Z3108,Z7423,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5360,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1501,(R Z6352 u83 83),Z1501,Z1501⟩,⟨(R u112 Z2273 112),Z6927,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3452,(R Z7506 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5652,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1642 32),(R Z6485 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z7011,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3831,(R (R Z7606 u83 83) u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4733,(R Z7626 u83 83),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1005,Z5699,Z1005,Z1005⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6528 u123 123),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2437 112),(R Z7294 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z296,Z4926,(R (R Z7719 u116 116) u119 119),Z296⟩,⟨(R Z1172 u7 7),Z5942,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1960,Z6728,Z1960,Z1960⟩,⟨Z2864,(R Z7373 u119 119),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z510 74),Z5185,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1380,(R Z6272 u116 116),Z1380,Z1380⟩,⟨(R Z2159 u10 10),Z6831,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3182,Z7446,Z3182,Z3182⟩⟩,⟨⟨Z668,Z5441,Z668,Z668⟩,⟨(R u32 Z1523 32),(R Z6401 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,Z6949,Z2311,Z2311⟩,⟨Z3566,(R Z7542 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z178,Z4767,Z7647,Z178⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5745,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,(R Z6616 u119 119),Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z7312,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z5028,Z7751,(R u71 (R Z349 u67 67) 71)⟩,⟨(R u96 Z1241 96),Z6037,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2001 u7 7),Z6778,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2988,(R Z7390 u123 123),Z2988,Z2988⟩⟩,⟨⟨Z548,Z5237,Z548,Z548⟩,⟨(R u96 Z1440 96),Z6301,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2181 74),(R Z6857 u116 116),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3260 u123 123),(R Z7470 u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z724,Z5508,Z724,Z724⟩,⟨(R u96 Z1561 96),(R (R Z6425 u83 83) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2337,(R (R Z6969 u83 83) u123 123),Z2337,Z2337⟩,⟨Z3654,(R Z7567 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4850,(R Z7671 u123 123),(R u65 Z226 65)⟩,⟨Z1102,Z5807,Z1102,Z1102⟩,⟨Z1873,(R Z6670 u116 116),Z1873,Z1873⟩,⟨Z2734,(R Z7329 u83 83),Z2734,Z2734⟩⟩,⟨⟨Z398,Z5068,(R Z7805 u116 116),Z398⟩,⟨(R (R Z1306 u81 81) u121 121),Z6060,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2048 48),Z6795,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,Z7410,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z605 74),Z5305,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1480,Z6332,Z1480,Z1480⟩,⟨(R u99 Z2233 99),(R Z6880 u119 119),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3340,(R Z7491 u83 83),Z3340,Z3340⟩⟩,⟨⟨Z777,Z5581,Z777,Z777⟩,⟨(R u96 Z1605 96),Z6456,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),(R Z6988 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3758,(R Z7585 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4906,(R Z7693 u119 119),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1134,Z5859,Z1134,Z1134⟩,⟨Z1931,Z6705,Z1931,Z1931⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7347 u116 116),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z492 74),Z5133,(R Z7832 u123 123),(R u74 Z492 74)⟩,⟨(R u74 Z1341 74),Z6238,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6813 u83 83),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7428 u116 116),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z648,Z5381,Z648,Z648⟩,⟨Z1505,Z6363,Z1505,Z1505⟩,⟨(R u112 Z2280 112),Z6932,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3460,Z7512,Z3460,Z3460⟩⟩,⟨⟨Z923,Z5661,Z923,Z923⟩,⟨(R u96 Z1646 96),Z6494,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R Z7016 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3861,(R (R Z7610 u83 83) u123 123),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4737,(R (R Z7630 u83 83) u123 123),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1015,Z5704,Z1015,Z1015⟩,⟨Z1753,(R Z6547 u116 116),Z1753,Z1753⟩,⟨(R u48 Z2462 48),Z7299,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u71 Z328 71),Z4930,(R Z7727 u119 119),(R u71 Z328 71)⟩,⟨(R u32 Z1209 32),Z5966,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1968,Z6765,Z1968,Z1968⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7377 u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z518,Z5192,Z518,Z518⟩,⟨(R Z1407 u83 83),(R Z6280 u119 119),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u74 Z2166 74),(R Z6835 u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3202,Z7450,Z3202,Z3202⟩⟩,⟨⟨Z679,Z5462,Z679,Z679⟩,⟨(R u32 Z1533 32),(R Z6405 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,(R Z6955 u119 119),Z2315,Z2315⟩,⟨Z3591,(R Z7546 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z183,Z4771,Z7651,Z183⟩,⟨Z1082,Z5751,Z1082,Z1082⟩,⟨Z1838,Z6625,Z1838,Z1838⟩,⟨(R u112 Z2483 112),(R Z7316 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z366,Z5053,(R (R Z7757 u116 116) u123 123),Z366⟩,⟨(R u96 Z1247 96),Z6042,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u99 Z2014 99),Z6782,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R Z2995 u121 121),(R Z7395 u123 123),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z559 u67 67),Z5260,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1450 96),Z6306,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2192,(R Z6861 u123 123),Z2192,Z2192⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7476 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z743,Z5529,Z743,Z743⟩,⟨(R u32 Z1576 32),(R Z6432 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,Z6974,Z2341,Z2341⟩,⟨Z3680,(R (R Z7572 u83 83) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4857,(R Z7675 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,Z5814,Z1115,Z1115⟩,⟨Z1899,(R Z6684 u123 123),Z1899,Z1899⟩,⟨Z2754,Z7333,Z2754,Z2754⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5072,(R Z7815 u123 123),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1314,Z6064,Z1314,Z1314⟩,⟨(R u112 Z2064 112),(R Z6800 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R Z7415 u83 83),Z3075,Z3075⟩⟩,⟨⟨Z621,Z5323,Z621,Z621⟩,⟨Z1485,Z6340,Z1485,Z1485⟩,⟨(R u48 Z2247 48),Z6918,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3395,(R Z7496 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5585,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z6467,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z6993,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3762,(R Z7590 u83 83),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z282,Z4911,Z7705,Z282⟩,⟨Z1141,Z5865,Z1141,Z1141⟩,⟨Z1936,Z6715,Z1936,Z1936⟩,⟨Z2797,(R Z7351 u123 123),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z498 74),Z5143,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1349 74),(R Z6243 u83 83),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2116,(R Z6817 u83 83),Z2116,Z2116⟩,⟨Z3134,(R Z7432 u123 123),Z3134,Z3134⟩⟩,⟨⟨Z653,Z5409,Z653,Z653⟩,⟨Z1510,Z6373,Z1510,Z1510⟩,⟨(R u112 Z2287 112),Z6936,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3510,(R Z7518 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5669,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z6503,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R Z7020 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3873,(R (R Z7614 u83 83) u119 119),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38957 ok38957)
