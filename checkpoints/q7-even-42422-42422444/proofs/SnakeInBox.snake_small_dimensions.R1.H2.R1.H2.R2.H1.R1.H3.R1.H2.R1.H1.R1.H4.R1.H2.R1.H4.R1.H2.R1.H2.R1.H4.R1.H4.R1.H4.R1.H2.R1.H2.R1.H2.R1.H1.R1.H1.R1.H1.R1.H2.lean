import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25093 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9371756724247253647390) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 270358) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629901) (lf 8707745999584586399782) (lf 130306960629901) (lf 130306960629901)) (lf 136905641074869)) (node (node (lf 113810124955787) (lf 1144026463994478636) (lf 113810124955787) (lf 113810124955787)) (node (lf 65425170161703) (lf 1157554858015686698) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330671253) (lf 137452510462026) (lf 121510330671253) (lf 121510330671253)) (lf 69826975227967)) (node (node (lf 6107160603) (lf 8855364999165921312826) (lf 6107160603) (lf 6107160603)) (node (lf 4094074909) (lf 1157562559026380908) (lf 4094074909) (lf 4094074909)) (lf 14832853197) (lf 3473729)) (node (node (lf 30239724216359) (lf 9298276037806919712880) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 84672327663636) (lf 118211393167559) (lf 118211393167559)) (lf 136355079848104) (lf 9371729694952907980816))) (node (node (node (lf 13490266257) (lf 8043708244528061857822) (lf 13490266257) (lf 13490266257)) (node (lf 7583703087) (lf 10335035418) (lf 7583703087) (lf 7583703087)) (node (lf 61028197523471) (lf 107763548586026) (lf 61028197523471) (lf 61028197523471)) (lf 16577650871)) (node (node (lf 114908697059469) (lf 8043618181331607306286) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639541) (lf 13153894433) (lf 8120639541) (lf 8120639541)) (lf 135254830145734) (lf 1056893)) (node (node (lf 51131384569877) (lf 9372080998813587701818) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341871) (lf 90169349013516) (lf 8523341871) (lf 8523341871)) (lf 8523603999) (lf 3440993)) (node (node (lf 10920940896786848227364) (lf 765700456734605324) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 114912455614661) (lf 11006148630) (lf 114912455614661) (lf 114912455614661)) (lf 138554573168844) (lf 8043492068447412797464))) (node (node (node (lf 13624500363) (lf 8043618178033072422952) (lf 13624500363) (lf 13624500363)) (node (lf 3959857203) (lf 17248321572) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491791) (lf 108863597101106) (lf 131406606491791) (lf 131406606491791)) (lf 2056315)) (node (node (lf 117108525703317) (lf 9372026949020989390894) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624059232299) (lf 1157559257941311558) (lf 67624059232299) (lf 67624059232299)) (lf 14564368537) (lf 3457297)) (node (node (lf 34636696870927) (lf 9298276018015710412876) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 81373390077966) (lf 1564861) (lf 1564861)) (lf 106390194915959185433296928) (lf 3473785)) (node (node (lf 32438747504683) (lf 1157509776159227918) (lf 32438747504683) (lf 32438747504683)) (node (lf 6040420427) (lf 90170288537626) (lf 6040420427) (lf 6040420427)) (lf 131957436039342) (lf 1080949679992438812))) (node (node (node (lf 112160656195725) (lf 927837185984806956) (lf 112160656195725) (lf 112160656195725)) (node (lf 103915996995749) (lf 17248337958) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432137) (lf 130855037943876) (lf 14027432137) (lf 14027432137)) (lf 68727732084797)) (node (node (lf 5838921751) (lf 9150548930943806783542) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276699) (lf 15972810785) (lf 105015911276699) (lf 105015911276699)) (lf 1126021967399051466) (lf 3359007)) (node (node (lf 1319071) (lf 9372081009808703979598) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 8707664921597154050062) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 5829873768000938803216)) (node (node (lf 59926403915789) (lf 1157562552718147598) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 93469494558756) (lf 59928551710733) (lf 59928551710733)) (lf 2007219) (lf 8043708243428550230044)))) (node (node (node (node (lf 1630343) (lf 9150404802561591132190) (lf 1630343) (lf 1630343)) (node (lf 131404458746027) (lf 141302814277654) (lf 131404458746027) (lf 131404458746027)) (node (lf 8707854109071898132620) (lf 8781541983078813581350) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69827109511255)) (node (node (lf 113811198828687) (lf 1144030862041055276) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107957927) (lf 1157562554597195818) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854716052) (lf 134155988795496) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 115457138711701987074490430)) (node (node (lf 102815008792731) (lf 8043744288718243676218) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 1157562559563251828) (lf 8389107741) (lf 8389107741)) (lf 16980353237) (lf 3424585)) (node (node (lf 100617059377319) (lf 88520082333708) (lf 100617059377319) (lf 100617059377319)) (node (lf 113263121064070) (lf 97866467393556) (lf 113263121064070) (lf 113263121064070)) (lf 68727060930605) (lf 8043618164838932889616))) (node (node (node (lf 109962438246534) (lf 9298122870339612098590) (lf 109962438246534) (lf 109962438246534)) (node (lf 3288670225) (lf 1157552657918656538) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 127554758180906) (lf 114912858300559) (lf 114912858300559)) (lf 66528440393833)) (node (node (lf 417813) (lf 7600977388355065577518) (lf 417813) (lf 417813)) (node (lf 12416639157) (lf 1157554859760517188) (lf 12416639157) (lf 12416639157)) (lf 5973385289) (lf 2105597)) (node (node (lf 86322065875085) (lf 8855401035659521736776) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 97865930522636) (lf 12819325087) (lf 12819325087)) (lf 14967070879) (lf 3539297)) (node (node (lf 128104447402149) (lf 882794047046451212) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 1125993373518610454) (lf 128107132035271) (lf 128107132035271)) (lf 62129856700463) (lf 7896125281440327368728))) (node (node (node (lf 42334217707533) (lf 9371846801737359360040) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550840499) (lf 1125990077601628196) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125265038) (lf 9224281861844227407922) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827243499579)) (node (node (lf 116558702772373) (lf 9371864822732938641460) (lf 116558702772373) (lf 116558702772373)) (node (lf 67624193450011) (lf 13557047370) (lf 67624193450011) (lf 67624193450011)) (lf 67626206978123) (lf 3424531)) (node (node (lf 52228882882575) (lf 8855401038958056620110) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105535) (lf 9529638926) (lf 2105535) (lf 2105535)) (lf 2105567) (lf 3391869)) (node (node (lf 102816082649227) (lf 1157518572252381198) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410282221707) (lf 8707664928194223816730) (lf 120410282221707) (lf 120410282221707)) (lf 62129856946281) (lf 7527055294175667142684))) (node (node (node (lf 43433863553039) (lf 1116992771199516716) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025301) (lf 1157559255793827878) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027399313) (lf 111063962566726) (lf 14027399313) (lf 14027399313)) (lf 114852675792889672658288700)) (node (node (lf 10330573028833030774804) (lf 9298276005921082507318) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 138001260109979) (lf 17248977012) (lf 138001260109979) (lf 138001260109979)) (lf 1126020867820175514) (lf 3506473)) (node (node (lf 1351717) (lf 9298140915524447191126) (lf 1351717) (lf 1351717)) (node (lf 5637767237) (lf 107761669537806) (lf 5637767237) (lf 5637767237)) (lf 66527500509225) (lf 8043483056850111528976)) (node (node (lf 1433647) (lf 1157518572655034388) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 108862657576996) (lf 130306155323595) (lf 130306155323595)) (lf 137455464251570) (lf 9298140883638609985564)))) (node (node (node (node (lf 10268844167) (lf 9150422816960100646942) (lf 10268844167) (lf 10268844167)) (node (lf 7010555477762724118670) (lf 141303753916438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 129753513033766) (lf 44535523139655) (lf 44535523139655)) (lf 69277286588502)) (node (node (lf 7600842271574581174406) (lf 1135039055815114796) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9076653869361651925158) (lf 17248436274) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 135255768875116) (lf 65426780905495) (lf 65426780905495)) (lf 140204310388927)) (node (node (lf 837756402579759242) (lf 8855419042361449857082) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685058205) (lf 78074720927756) (lf 12685058205) (lf 12685058205)) (lf 1826911) (lf 3457357)) (node (node (lf 100066833784966) (lf 141303753916449) (lf 100066833784966) (lf 100066833784966)) (node (lf 44535120453701) (lf 127553281785876) (lf 44535120453701) (lf 44535120453701)) (lf 68177238007852) (lf 9372080975723843518480))) (node (node (node (lf 10403029131) (lf 9371927861033094037534) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 1157560354500165658) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717255) (lf 135251339690026) (lf 131405532717255) (lf 131405532717255)) (lf 66528306077753)) (node (node (lf 1234013787435221012) (lf 9150512897748741242926) (lf 1234013787435221012) (lf 1234013787435221012)) (node (lf 12416622761) (lf 1157562556342026308) (lf 12416622761) (lf 12416622761)) (lf 5973286937) (lf 3449251)) (node (node (lf 121506572181645) (lf 9372062992111659581512) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 127552744914956) (lf 17114325175) (lf 17114325175)) (lf 17114587343) (lf 3457393)) (node (node (lf 11879653541) (lf 9396297740) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 13288128534) (lf 14027399365) (lf 14027399365)) (lf 61580100878382) (lf 711654505984540700))) (node (node (node (lf 86321394720907) (lf 9298140890235679752232) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412517) (lf 1157522971909570598) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 134152364916786) (lf 7583965261) (lf 7583965261)) (lf 69277487677498)) (node (node (lf 2080579607) (lf 9297996782744185028662) (lf 2080579607) (lf 2080579607)) (node (lf 67623924883483) (lf 1157554860163170378) (lf 67623924883483) (lf 67623924883483)) (lf 67626072629275) (lf 3490073)) (node (node (lf 999903581619609754) (lf 8855419053356566134862) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105533) (lf 90169483231246) (lf 2105533) (lf 2105533)) (lf 2105565) (lf 3539325)) (node (node (lf 102266259726474) (lf 1157536164438687758) (lf 102266259726474) (lf 102266259726474)) (node (lf 119860593516682) (lf 127553684439066) (lf 119860593516682) (lf 119860593516682)) (lf 111225898279994892218925104) (lf 7600896313666168111132))) (node (node (node (lf 42884040736783) (lf 1080966172666970156) (lf 42884040736783) (lf 42884040736783)) (node (lf 9002857885867424759956) (lf 882798996258062378) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045589) (lf 134153707094086) (lf 64327672045589) (lf 64327672045589)) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 9298059835337991585850) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1157555961688080488) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8389369947) (lf 3359023)) (node (node (lf 3489988645) (lf 9372026971011221946454) (lf 3489988645) (lf 3489988645)) (node (lf 13691846853) (lf 8560199055398266290190) (lf 13691846853) (lf 13691846853)) (lf 65977744687144) (lf 7526983229984559317008)) (node (node (lf 25841409253391) (lf 1157552657516003348) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 129753378816036) (lf 112713566560397) (lf 112713566560397)) (lf 66528305913909) (lf 9372080982320913285148)))) (node (node (node (node (lf 13490135175) (lf 7600977379558972555294) (lf 13490135175) (lf 13490135175)) (node (lf 8781505959783715618958) (lf 1157522971104264218) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 137450094542886) (lf 43435743043599) (lf 43435743043599)) (lf 17114800375)) (node (node (lf 10035389090458612408334) (lf 1144052852273938476) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 3825655833) (lf 1157560356110778418) (lf 3825655833) (lf 3825655833)) (node (lf 122060287959238) (lf 137454926381166) (lf 122060287959238) (lf 122060287959238)) (lf 9445881521099197104318)) (node (node (lf 981886983952621706) (lf 9298239979323086733370) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341791) (lf 6567734521552385032204) (lf 4228341791) (lf 4228341791)) (lf 6376087583) (lf 3359067)) (node (node (lf 31338833174565) (lf 725164211797442572) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 135249863294996) (lf 57730333745221) (lf 57730333745221)) (lf 138554573168844) (lf 7895909108658213191704))) (node (node (node (lf 11476787339) (lf 9372080983420424912926) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 909817295487451172) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 8707746006181656166450) (lf 131405532717199) (lf 131405532717199)) (lf 136905775456441)) (node (node (lf 29139004497941) (lf 9371909855430677545006) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 17248600134) (lf 16711622825) (lf 16711622825)) (lf 16711885015) (lf 3383707)) (node (node (lf 1302559) (lf 9371900864724097204300) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 135249326424076) (lf 516153) (lf 516153)) (lf 778329) (lf 3375481)) (node (node (lf 15637749925) (lf 1157555955514064908) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 15972810774) (lf 15638077641) (lf 15638077641)) (lf 132507191861423) (lf 7895918118056491204636))) (node (node (node (lf 85771571798154) (lf 9298275998224501112872) (lf 85771571798154) (lf 85771571798154)) (node (lf 64324987297813) (lf 1157536166049300518) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 108864805060676) (lf 7583965201) (lf 7583965201)) (lf 1144052860663316666)) (node (node (lf 47830836387863) (lf 7896134305132256542774) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399648923) (lf 1157562556744679498) (lf 103916399648923) (lf 103916399648923)) (lf 138003676356811) (lf 3440925)) (node (node (lf 270367) (lf 9150666037728258162766) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 93468018163726) (lf 1450145) (lf 1450145)) (lf 1777825) (lf 3539327)) (node (node (lf 24741897609229) (lf 1157554856136638478) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688581) (lf 135250265948186) (lf 51132458688581) (lf 51132458688581)) (lf 9445818464106941382832) (lf 9297996768450533867548))) (node (node (node (lf 87420906365063) (lf 981896874993221676) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508503) (lf 11409825834) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 129755928952906) (lf 134704738771141) (lf 134704738771141)) (lf 2089087)) (node (node (lf 3959660571) (lf 9298077849736501100602) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 1157555961956515948) (lf 1548349) (lf 1548349)) (lf 8389369933) (lf 3522875)) (node (node (lf 1376421) (lf 9298239996915272777818) (lf 1376421) (lf 1376421)) (node (lf 47834058006599) (lf 134149948997646) (lf 47834058006599) (lf 47834058006599)) (lf 136904835670185) (lf 927820693310373904)) (node (node (lf 61026049777679) (lf 141298384551958) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 137449960325156) (lf 130306155323589) (lf 130306155323589)) (lf 68177573347380) (lf 981871586225520670))))) (node (node (node (node (node (lf 1130630) (lf 7527091324072197799966) (lf 1130630) (lf 1130630)) (node (lf 105015105904807) (lf 1318934) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132676) (lf 9224254833649393369126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664330421)) (node (node (lf 113811198697611) (lf 1080977167783411756) (lf 113811198697611) (lf 113811198697611)) (node (lf 65425170161687) (lf 1157555957527330858) (lf 65425170161687) (lf 65425170161687)) (node (lf 134704470204565) (lf 9224416983027188301898) (lf 134704470204565) (lf 134704470204565)) (lf 115457138711704186634747998)) (node (node (lf 50031738740763) (lf 9298086856935755857978) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 1157559260625666158) (lf 8389107765) (lf 8389107765)) (lf 16980353243) (lf 3506497)) (node (node (lf 3087335463) (lf 9372063014101892137072) (lf 3087335463) (lf 3087335463)) (node (lf 113812943986823) (lf 90169885884436) (lf 113812943986823) (lf 113812943986823)) (lf 1117024664621220008) (lf 7896026197850478526480))) (node (node (node (lf 13490266265) (lf 8043735266125826129950) (lf 13490266265) (lf 13490266265)) (node (lf 3288703017) (lf 10805788698) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330831) (lf 108863060230186) (lf 61029271330831) (lf 61029271330831)) (lf 140204310192311)) (node (node (lf 7674638256168252850316) (lf 8855274920576303972398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 13154656324) (lf 3825541145) (lf 3825541145)) (lf 5973401673) (lf 1056889)) (node (node (lf 85837127663781805736280084) (lf 8855355999663247949896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 91268860657676) (lf 8523341855) (lf 8523341855)) (lf 14967070935) (lf 3473761)) (node (node (lf 97318121824421) (lf 1157518572118163468) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125765) (lf 1125990074983677974) (lf 119310502125765) (lf 119310502125765)) (lf 1957999) (lf 918817891967926296))) (node (node (node (lf 1155085) (lf 9297996775047603634216) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1157552658589745188) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 8781541989675883348018) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827377979483)) (node (node (lf 117110136316053) (lf 9372062977818008420398) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624059232283) (lf 1157560357452955718) (lf 67624059232283) (lf 67624059232283)) (lf 16711885001) (lf 3490065)) (node (node (lf 52228882915343) (lf 9372062994310682837068) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 8559955861018387841038) (lf 1564857) (lf 1564857)) (lf 1827037) (lf 3506553)) (node (node (lf 3087368235) (lf 738678859104550926) (lf 3087368235) (lf 3087368235)) (node (lf 6040436811) (lf 91269800181786) (lf 6040436811) (lf 6040436811)) (lf 1144046262788145326) (lf 1144000075715149852))) (node (node (node (lf 1171471) (lf 1080959575597105196) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 1157552658723962918) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948557) (lf 134153572876356) (lf 16174948557) (lf 16174948557)) (lf 68727732019293)) (node (node (lf 47832447049751) (lf 9298140897932261146678) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 15973228654) (lf 105015911211163) (lf 105015911211163)) (lf 999920078253801626) (lf 3408169)) (node (node (lf 1319069) (lf 9372026969911710318676) (lf 1319069) (lf 1319069)) (node (lf 46184589230149) (lf 8781451897892126474254) (lf 46184589230149) (lf 46184589230149)) (lf 66528037642313) (lf 6420169578360718196752)) (node (node (lf 90671650296583557193433100) (lf 141297176461332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551661581) (lf 97867541135396) (lf 59928551661581) (lf 59928551661581)) (lf 2056439) (lf 8043744272225569259548)))) (node (node (node (node (lf 11208351879) (lf 7600896314765679738910) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 141303082745878) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 111061815083046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69827109511223)) (node (node (lf 6420178585566483398790) (lf 1080983764853276716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 1157533967831318578) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 135255500439656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204578824415)) (node (node (lf 102814874558603) (lf 9150548933142830039098) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107381) (lf 1126035157578367094) (lf 12685107381) (lf 12685107381)) (lf 14832803997) (lf 3457353)) (node (node (lf 96218610196615) (lf 141302814277665) (lf 96218610196615) (lf 96218610196615)) (node (lf 117661167575174) (lf 107762072190996) (lf 117661167575174) (lf 117661167575174)) (lf 62129722466349) (lf 7600977371862391160848))) (node (node (node (lf 109962438312070) (lf 8855419026968287068190) (lf 109962438312070) (lf 109962438312070)) (node (lf 7583703081) (lf 1157554856941944858) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967751) (lf 129753781469226) (lf 131405666967751) (lf 131405666967751)) (lf 66528440295513)) (node (node (lf 221207) (lf 9298077843139431333934) (lf 221207) (lf 221207)) (node (lf 12416639145) (lf 1157555959272161348) (lf 12416639145) (lf 12416639145)) (lf 8120901717) (lf 2105593)) (node (node (lf 103914386186389) (lf 9150548940839411433544) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325179) (lf 107761535320076) (lf 17114325179) (lf 17114325179)) (lf 14967038159) (lf 3375473)) (node (node (lf 11879653543) (lf 1157532865769537548) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 11945787414) (lf 14027399367) (lf 14027399367)) (lf 69826438094895) (lf 9371864807339775852568))) (node (node (node (lf 42334217805837) (lf 9371864816135868874792) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 1157562554194542628) (lf 12550856883) (lf 12550856883)) (node (lf 7583965263) (lf 127555295051826) (lf 7583965263) (lf 7583965263)) (lf 69277555056730)) (node (node (lf 954862087519273109) (lf 9372026952319524274228) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 32439015923739) (lf 17248632906) (lf 32439015923739) (lf 32439015923739)) (lf 67626206978075) (lf 3408153)) (node (node (lf 86441664369572614550798350) (lf 9150548944137946316878) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 1044913185855029262) (lf 1548473) (lf 1548473)) (lf 1826977) (lf 3416479)) (node (node (lf 12483674283) (lf 1157522970298957838) (lf 12483674283) (lf 12483674283)) (node (lf 119860593524939) (lf 107762474844186) (lf 119860593524939) (lf 119860593524939)) (lf 62129722695729) (lf 7600842270470639566876))) (node (node (node (lf 43433863667727) (lf 1144014369366392876) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996881045) (lf 1157560355305472038) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948497) (lf 127556637229126) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672121417788)) (node (node (lf 12416393365) (lf 9372062982216054931510) (lf 12416393365) (lf 12416393365)) (node (lf 138001260044443) (lf 17248993398) (lf 138001260044443) (lf 138001260044443)) (lf 1126021967331803290) (lf 3522857)) (node (node (lf 29140078370853) (lf 9371927891819419615318) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 9002893891570336563214) (lf 117111747322053) (lf 117111747322053)) (lf 65978214719560) (lf 9371648630159615164432)) (node (node (lf 26941189349415) (lf 1157522970701611028) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 111061680865316) (lf 114912724082829) (lf 114912724082829)) (lf 2007157) (lf 9371927859933582409756)))) (node (node (node (node (lf 11342585991) (lf 9297996769550045495326) (lf 11342585991) (lf 11342585991)) (node (lf 8781505959783715651750) (lf 141304022384662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 130853024677926) (lf 44535523106831) (lf 44535523106831)) (lf 69277286588470)) (node (node (lf 7600842271574514024582) (lf 1144046255204073516) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287311026) (lf 1157552659529269298) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804250415303) (lf 137454792163436) (lf 135804250415303) (lf 135804250415303)) (lf 140203773386943)) (node (node (lf 981871590655615114) (lf 9150566947541339553850) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091061) (lf 8707502790911056789516) (lf 16980091061) (lf 16980091061)) (lf 6376087639) (lf 3391829)) (node (node (lf 100067236438150) (lf 137449759055994) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166964805) (lf 129752305074196) (lf 48933166964805) (lf 48933166964805)) (lf 61579966644268) (lf 5829873772398985314328))) (node (node (node (lf 11476770955) (lf 9298239963929923944478) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 1157562553523453978) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 137450362978346) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955258445950812216)) (node (node (lf 1220629) (lf 9298086850338686091310) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1157536168196784198) (lf 12416622745) (lf 12416622745)) (lf 8120901657) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 9372081006510169096264) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 129751768203276) (lf 12819226783) (lf 12819226783)) (lf 14966972575) (lf 3482023)) (node (node (lf 128104984289445) (lf 17248124940) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 13556596758) (lf 128107668906181) (lf 128107668906181)) (lf 69276682272814) (lf 6862900449926877265948))) (node (node (node (lf 112709673787531) (lf 9371927866530652176424) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 1157532867514368038) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 135251876560946) (lf 5436448785) (lf 5436448785)) (lf 17114833147)) (node (node (lf 3691192343) (lf 8855337975369133785142) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 1157555959674814538) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 12765696389844770185242) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 9150566958536455831630) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 8707601871202370748430) (lf 1515697) (lf 1515697)) (lf 1810593) (lf 3359103)) (node (node (lf 26941055131685) (lf 10805690382) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 129752707727386) (lf 1679437) (lf 1679437)) (lf 132507192107241) (lf 8043618171436002656284))) (node (node (node (lf 87420906365067) (lf 1144016568389681196) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 1157532867782803498) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 135253218738246) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345000124)) (node (node (lf 2080612379) (lf 9371846811632964010042) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150619963546) (lf 1157559260223012968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6241869853) (lf 3391797)) (node (node (lf 3490021413) (lf 9298276023513268551766) (lf 3490021413) (lf 3490021413)) (node (lf 14228717765) (lf 127552879132686) (lf 14228717765) (lf 14228717765)) (lf 136905372803273) (lf 7895918111459421437968)) (node (node (lf 61026049810471) (lf 1157559254585868308) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629963) (lf 130852890460196) (lf 130306960629963) (lf 130306960629963)) (lf 68727329169461) (lf 8043537107742221467678)))) (node (node (node (node (lf 13490266247) (lf 7896125284738862252062) (lf 13490266247) (lf 13490266247)) (node (lf 8781505959233624260750) (lf 882794047985975322) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61029271330891) (lf 7453286339975785627690) (lf 61029271330891) (lf 61029271330891)) (lf 140204444672215)) (node (node (lf 10035389090458612408332) (lf 7896026214343152943150) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639543) (lf 1157562555134066738) (lf 8120639543) (lf 8120639543)) (node (lf 135254830153943) (lf 137455329034356) (lf 135254830153943) (lf 135254830153943)) (lf 9445881518900173848766)) (node (node (lf 1286173) (lf 9372026955618059157562) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 84671790792716) (lf 8523341883) (lf 8523341883)) (lf 8523604055) (lf 3539291)) (node (node (lf 57727112241189) (lf 1157509776025010188) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101460473106039095364) (lf 137448886583316) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16913400045) (lf 8043483061248158040088))) (node (node (node (lf 13624270987) (lf 7379517376979811090472) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 11006148641) (lf 1466419) (lf 1466419)) (node (lf 131406606491847) (lf 9002893911361545863218) (lf 131406606491847) (lf 131406606491847)) (lf 9445854497302812229816)) (node (node (lf 46731190542357) (lf 9371927869829187059758) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 1157552660871446598) (lf 16711622809) (lf 16711622809)) (lf 14564384921) (lf 3375377)) (node (node (lf 17044242358287) (lf 9371927886321861476428) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 137448349712396) (lf 516145) (lf 516145)) (lf 761945) (lf 3408249)) (node (node (lf 15637881001) (lf 1157559254048997388) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 16375513110) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203773255855) (lf 8043492070646436053020))) (node (node (node (lf 918820095555379338) (lf 9372062974519473537064) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93091568025198314593222676) (lf 11140382753) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 111063828348996) (lf 14027448525) (lf 14027448525)) (lf 2072701)) (node (node (lf 47832447000599) (lf 8855364996966898057270) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399583387) (lf 17248878696) (lf 103916399583387) (lf 103916399583387)) (lf 122610245001371) (lf 3473693)) (node (node (lf 270365) (lf 9298239990318203011150) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 7305712371992677990414) (lf 2105521) (lf 2105521)) (lf 2105553) (lf 5829855753602429288464)) (node (node (lf 59926403964965) (lf 1157555955648282638) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 137449289236506) (lf 59928551710789) (lf 59928551710789)) (lf 9445818463007429755056) (lf 9371783744745506291740))) (node (node (node (lf 96216999387271) (lf 1080976068271767596) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 17248370730) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 130855440597066) (lf 119311307415701) (lf 119311307415701)) (lf 69827243729007)) (node (node (lf 6107144219) (lf 9371864826031473524794) (lf 6107144219) (lf 6107144219)) (node (lf 4094124085) (lf 1099008062255956076) (lf 4094124085) (lf 4094124085)) (lf 6241755165) (lf 3375425)) (node (node (lf 12080971941) (lf 9372026973210245202010) (lf 12080971941) (lf 12080971941)) (node (lf 5235081287) (lf 135249460641806) (lf 5235081287) (lf 5235081287)) (lf 136355549880520) (lf 1080943082922672144)) (node (node (lf 91277957943850287122137102) (lf 141298653020182) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 93469628776486) (lf 130306960629957) (lf 130306960629957)) (lf 16443416757) (lf 1144001175226777630))))) (node (node (node (node (node (lf 1171591) (lf 7896026205547059920926) (lf 1171591) (lf 1171591)) (node (lf 96218744414351) (lf 1056790) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 7453376409769309945894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135043461982617780)) (node (node (lf 96217938911367) (lf 1135020364117164076) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 1157559256062263338) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716100) (lf 129757942218856) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 115457138711704186634616894)) (node (node (lf 6107389979) (lf 9371873833230728282170) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 1157560360137310318) (lf 4094009373) (lf 4094009373)) (lf 14832853149) (lf 3522881)) (node (node (lf 3624206375) (lf 9372081028500401651824) (lf 3624206375) (lf 3624206375)) (node (lf 118210990497927) (lf 91269397528596) (lf 118210990497927) (lf 118210990497927)) (lf 1941613) (lf 9150404794865009737744))) (node (node (node (lf 92369178460294) (lf 9371900839435329765406) (lf 92369178460294) (lf 92369178460294)) (node (lf 3288702993) (lf 10335821850) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 8781541985277836836906) (lf 114912858300615) (lf 114912858300615)) (lf 1144050661371592886)) (node (node (lf 188437) (lf 9297996778346138517550) (lf 188437) (lf 188437)) (node (lf 8120639529) (lf 17248583748) (lf 8120639529) (lf 8120639529)) (lf 8120901719) (lf 1056881)) (node (node (lf 85837127663781805736280076) (lf 9298077857433082495048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 93467883945996) (lf 12819325111) (lf 12819325111)) (lf 14967070927) (lf 3490145)) (node (node (lf 101716168335525) (lf 801717702841606156) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 11140382742) (lf 128106595147973) (lf 128106595147973)) (lf 69826572574799) (lf 7527091320773662916632))) (node (node (node (lf 24740957921293) (lf 9371783751342576058408) (lf 24740957921293) (lf 24740957921293)) (node (lf 31889461510195) (lf 1157554857613033508) (lf 31889461510195) (lf 31889461510195)) (node (lf 8191291231262545068174) (lf 111062620389426) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827377979451)) (node (node (lf 117110136348821) (lf 9372080992216517935150) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 1157562556476244038) (lf 34638576050203) (lf 34638576050203)) (lf 16711884953) (lf 3522833)) (node (node (lf 52231030431771) (lf 9372081008709192351820) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 8707529813608332689422) (lf 1564849) (lf 1564849)) (lf 1827033) (lf 3539321)) (node (node (lf 3892674603) (lf 1157515273717448718) (lf 3892674603) (lf 3892674603)) (node (lf 120410416455883) (lf 93468823470106) (lf 120410416455883) (lf 120410416455883)) (lf 139654017433774) (lf 6715398554930970476572))) (node (node (node (lf 25840603766799) (lf 1135002771930857516) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 1157554857747251238) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432081) (lf 135253084520516) (lf 14027432081) (lf 14027432081)) (lf 68727329366109)) (node (node (lf 84628054252200188107210772) (lf 9150666024534118629430) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001528610971) (lf 15972966510) (lf 138001528610971) (lf 138001528610971)) (lf 1126021967399051418) (lf 3424553)) (node (node (lf 1319065) (lf 9372081013107238862932) (lf 1319065) (lf 1319065)) (node (lf 5100863557) (lf 9076599803072016171022) (lf 5100863557) (lf 5100863557)) (lf 66528037642281) (lf 6862891436130552741904)) (node (node (lf 90673421238059478307651596) (lf 1157515274120101908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 8707664933691781955620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023603) (lf 8855419025868775440412)))) (node (node (node (node (lf 13355835527) (lf 8043618172535514284062) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 141303216979990) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 8781559997477323096102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528440148023)) (node (node (lf 7600770206283894702214) (lf 1135026961187029036) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642841255) (lf 1157536166854606898) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 137454523727976) (lf 1761367) (lf 1761367)) (lf 140204578824383)) (node (node (lf 120407060603019) (lf 9298122885732774887482) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107357) (lf 1157562559697469558) (lf 12685107357) (lf 12685107357)) (lf 16980353229) (lf 3490121)) (node (node (lf 100617059360903) (lf 141303082745889) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661570228358) (lf 108861583835156) (lf 117661570228358) (lf 117661570228358)) (lf 68726792233005) (lf 9371864802941729341456))) (node (node (node (lf 109962438312080) (lf 9150566932148176764958) (lf 109962438312080) (lf 109962438312080)) (node (lf 7583703057) (lf 1157555956453589018) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 130853293113386) (lf 114912858267791) (lf 114912858267791)) (lf 66528440295481)) (node (node (lf 417815) (lf 7896134300734210031662) (lf 417815) (lf 417815)) (node (lf 12416639129) (lf 1157559257807093828) (lf 12416639129) (lf 12416639129)) (lf 5973385241) (lf 2105585)) (node (node (lf 121506572230797) (lf 9298239987019668127816) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 108861046964236) (lf 12819292335) (lf 12819292335)) (lf 17114587351) (lf 3408241)) (node (node (lf 12416524455) (lf 1157533965281181708) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1062947375842476054) (lf 15638012103) (lf 15638012103)) (lf 69276749652046) (lf 9372026936926361485336))) (node (node (node (lf 41784394776589) (lf 8855401018067335692328) (lf 41784394776589) (lf 41784394776589)) (node (lf 102266796671155) (lf 765703206922960934) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465169) (lf 129754318340146) (lf 5436465169) (lf 5436465169)) (lf 69277555056698)) (node (node (lf 116560313385109) (lf 9372080995515052818484) (lf 116560313385109) (lf 116560313385109)) (node (lf 67623924949035) (lf 1157552661139882058) (lf 67623924949035) (lf 67623924949035)) (lf 67626341195851) (lf 3424537)) (node (node (lf 122606218076303) (lf 9298122896727891165262) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 6567734522651896659982) (lf 1548465) (lf 1548465)) (lf 1810649) (lf 3473789)) (node (node (lf 11678343306) (lf 1157533965415399438) (lf 11678343306) (lf 11678343306)) (node (lf 113263389532298) (lf 108861986488346) (lf 113263389532298) (lf 113263389532298)) (lf 111225898279995991998988336) (lf 9371729701549977747484))) (node (node (node (lf 25290780835855) (lf 918836583665713196) (lf 25290780835855) (lf 25290780835855)) (node (lf 134702322458773) (lf 1157562554328760358) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 129755660517446) (lf 1744981) (lf 1744981)) (lf 114852675792886373586534460)) (node (node (lf 14563877013) (lf 9372080996614564446262) (lf 14563877013) (lf 14563877013)) (node (lf 7010609527555859234970) (lf 17249026170) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6241869909) (lf 3391789)) (node (node (lf 28590255439909) (lf 9150666042126304673878) (lf 28590255439909) (lf 28590255439909)) (node (lf 116561924391109) (lf 108861181181966) (lf 116561924391109) (lf 116561924391109)) (lf 65978214719528) (lf 711647908914774032)) (node (node (lf 26941189349391) (lf 10805739540) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849541) (lf 8707773020082839044132) (lf 121509793849541) (lf 121509793849541)) (lf 68727597867093) (lf 9298239962830412316700)))) (node (node (node (node (lf 13490069639) (lf 9371783745845017919518) (lf 13490069639) (lf 13490069639)) (node (lf 8781442908838841073806) (lf 765700457674129434) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534087) (lf 134151559610406) (lf 52232104534087) (lf 52232104534087)) (lf 65978684325942)) (node (node (lf 1187857) (lf 1135043453861691436) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 1157554858552557618) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 134156391448686) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099734106334)) (node (node (lf 981886983952629915) (lf 9298140900131284402234) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341815) (lf 81373255860236) (lf 4228341815) (lf 4228341815)) (lf 6376087631) (lf 3424597)) (node (node (lf 1384489) (lf 1157503178955145228) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 130851816718356) (lf 57729259987013) (lf 57729259987013)) (lf 68177036410924) (lf 6862891440528599253016))) (node (node (node (lf 13624254603) (lf 9372026940224896368670) (lf 13624254603) (lf 13624254603)) (node (lf 11879653521) (lf 1157518573728776228) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491851) (lf 8781695107665167712298) (lf 131406606491851) (lf 131406606491851)) (lf 113643749955258445145505848)) (node (node (lf 3557007381) (lf 9371873826633658515502) (lf 3557007381) (lf 3557007381)) (node (lf 16711622837) (lf 13288128545) (lf 16711622837) (lf 16711622837)) (lf 14564384981) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 8855365009061525962828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 130851279847436) (lf 17114325167) (lf 17114325167)) (lf 17114587295) (lf 3506545)) (node (node (lf 12416524453) (lf 1157552656979132428) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 15570108438) (lf 14564270277) (lf 14564270277)) (lf 140203907735759) (lf 7526983236581629083676))) (node (node (node (lf 112710479093899) (lf 9298239969427482083368) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 1157533967026012198) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 137450899849266) (lf 7583965257) (lf 7583965257)) (lf 16980598971)) (node (node (lf 5838675991) (lf 9150485880549023481910) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 1157559258209747018) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 104576584825608357357895706) (lf 3375389)) (node (node (lf 999903581619609742) (lf 9298140911126400680014) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515681) (lf 91268994875406) (lf 1515681) (lf 1515681)) (lf 1777873) (lf 3383707)) (node (node (lf 59926672416811) (lf 17248141326) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921925) (lf 130852219371546) (lf 44535388921925) (lf 44535388921925)) (lf 132507192074449) (lf 8855274910680699322396))) (node (node (node (lf 96216999387275) (lf 918844280247222316) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 1157533967294447658) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230484) (lf 137452242026566) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9445872513899808129212)) (node (node (lf 32437673631771) (lf 8043699252721969889338) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224218816401005428890) (lf 1157560359734657128) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8389369941) (lf 3359031)) (node (node (lf 28590255439909) (lf 9372062999808240975958) (lf 28590255439909) (lf 28590255439909)) (node (lf 14228750533) (lf 129751902421006) (lf 14228750533) (lf 14228750533)) (lf 136905372803241) (lf 8043492064049366286352)) (node (node (lf 61027123585067) (lf 1157560354097512468) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793849485) (lf 134151425392676) (lf 121509793849485) (lf 121509793849485)) (lf 68177774944340) (lf 837756396002181150)))) (node (node (node (node (lf 11342651537) (lf 8043699237328807100446) (lf 11342651537) (lf 11342651537)) (node (lf 3288719401) (lf 1157532866709061658) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556239) (lf 97867943788586) (lf 61028197556239) (lf 61028197556239)) (lf 140204444672183)) (node (node (lf 9731956877) (lf 9150404811357684154414) (lf 9731956877) (lf 9731956877)) (node (lf 3825639465) (lf 1157533969039278148) (lf 3825639465) (lf 3825639465)) (node (lf 135254427492550) (lf 137455463252086) (lf 135254427492550) (lf 135254427492550)) (lf 2105473)) (node (node (lf 15944730714125) (lf 9298276008120105762874) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 6272631652368769122316) (lf 4228309023) (lf 4228309023)) (lf 6376054815) (lf 3375457)) (node (node (lf 10920724719606218145828) (lf 1157515273583230988) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12101532535098593321030) (lf 801725399422943254) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 16108069068) (lf 6862900447727854010392))) (node (node (node (lf 11476885643) (lf 8855256902879259574312) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 11007172644) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 9224254840246463135794) (lf 122609439662223) (lf 122609439662223)) (lf 9445854497302006923448)) (node (node (lf 46732801155093) (lf 9150666020136072118318) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1157554859894734918) (lf 1531963) (lf 1531963)) (lf 14564368585) (lf 3408145)) (node (node (lf 34636696870935) (lf 9298239989218691383372) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056831) (lf 9076842996352382992396) (lf 1056831) (lf 1056831)) (lf 761937) (lf 3424633)) (node (node (lf 8560118009301034123428) (lf 1157562552583929868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 16509747222) (lf 1663051) (lf 1663051)) (lf 139654084813006) (lf 9297870667660967264284))) (node (node (node (lf 112159850864778) (lf 9372080988917983051816) (lf 112159850864778) (lf 112159850864778)) (node (lf 101716973740197) (lf 11141390374) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 127556503011396) (lf 14027448521) (lf 14027448521)) (lf 68727732084845)) (node (node (lf 3691241495) (lf 9150512902146787754038) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393243) (lf 15838576673) (lf 138001394393243) (lf 138001394393243)) (lf 138003676356763) (lf 3490077)) (node (node (lf 270361) (lf 9372026966613175435342) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 7453286324582622838798) (lf 2105505) (lf 2105505)) (lf 1712289) (lf 7526956208386795044880)) (node (node (lf 59927477723179) (lf 1157559254183215118) (lf 59927477723179) (lf 59927477723179)) (node (lf 42336231399437) (lf 91270471270436) (lf 42336231399437) (lf 42336231399437)) (lf 2023669) (lf 8043699236229295472668))) (node (node (node (lf 96217938927759) (lf 1117004865827602476) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258023) (lf 1157552658992398378) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 134153975529546) (lf 134704738771093) (lf 134704738771093)) (lf 69827243728991)) (node (node (lf 50031738724379) (lf 7896134307331279798330) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 1157559260491448428) (lf 4094124061) (lf 4094124061)) (lf 8389369885) (lf 3408193)) (node (node (lf 1474725) (lf 9298276025712291807322) (lf 1474725) (lf 1474725)) (node (lf 5771952199) (lf 137448483930126) (lf 5771952199) (lf 5771952199)) (lf 136355549880488) (lf 1143993478645383184)) (node (node (lf 97318524510375) (lf 107762944606230) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 97867675353126) (lf 121509793800333) (lf 121509793800333)) (lf 139104933028053) (lf 8043564129339985739806))))) (node (node (node (node (node (lf 1368199) (lf 8043600158137004769310) (lf 1368199) (lf 1368199)) (node (lf 131403384971431) (lf 2105366) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 108862791794726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 113811198697607) (lf 1144027563506122796) (lf 113811198697607) (lf 113811198697607)) (node (lf 93696104730989123407855638) (lf 1157560355573907498) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573102740) (lf 130857453863016) (lf 990910679573102740) (lf 990910679573102740)) (lf 115457138711704186097745982)) (node (node (lf 87421711769739) (lf 8043735281518988918842) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107757) (lf 1157562559160598638) (lf 8389107757) (lf 8389107757)) (lf 14832804045) (lf 3547567)) (node (node (lf 3624255527) (lf 9372081032898448162936) (lf 3624255527) (lf 3624255527)) (node (lf 117661570236615) (lf 93468420816916) (lf 117661570236615) (lf 117661570236615)) (lf 68727060930637) (lf 7527109330774125920272))) (node (node (node (lf 109961364504710) (lf 8043744273325080887326) (lf 109961364504710) (lf 109961364504710)) (node (lf 7583703085) (lf 17248239642) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 111062083518506) (lf 131405666967755) (lf 131405666967755)) (lf 2039929)) (node (node (lf 221205) (lf 9371783754641110941742) (lf 221205) (lf 221205)) (node (lf 8120639513) (lf 1157552660737228868) (lf 8120639513) (lf 8120639513)) (lf 5973401625) (lf 2105599)) (node (node (lf 85837127663781805736230924) (lf 9371864833728054919240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 7453286323483111211020) (lf 12819325103) (lf 12819325103)) (lf 17114587355) (lf 3514795)) (node (node (lf 11342766245) (lf 801717708143345676) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 11408850966) (lf 13490512069) (lf 13490512069)) (lf 69826572574767) (lf 8043618169236979400728))) (node (node (node (lf 42333143965709) (lf 7896107275837910876200) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619602099) (lf 1157559255659610148) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 8781560004074392862770) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727731871803)) (node (node (lf 98966516727957) (lf 8043618184630142189620) (lf 98966516727957) (lf 98966516727957)) (node (lf 67624193450027) (lf 13556596769) (lf 67624193450027) (lf 67624193450027)) (lf 1794139) (lf 3358995)) (node (node (lf 34636696838159) (lf 8043744299713359953998) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564833) (lf 801718802353143822) (lf 1564833) (lf 1564833)) (lf 1827025) (lf 3375485)) (node (node (lf 3892690987) (lf 1157516373229092878) (lf 3892690987) (lf 3892690987)) (node (lf 113813212455051) (lf 97866870046746) (lf 113813212455051) (lf 113813212455051)) (lf 1974385) (lf 6862972507520915324956))) (node (node (node (lf 43432789811215) (lf 1144009971319816236) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973625493) (lf 1157555957258895398) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 137452107808836) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672658419772)) (node (node (lf 10330573028833030774806) (lf 9372026953419035902006) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 102816351084699) (lf 17248927854) (lf 102816351084699) (lf 102816351084699)) (lf 9224371956933029609626) (lf 3457321)) (node (node (lf 1319057) (lf 9150566962934502342742) (lf 1319057) (lf 1319057)) (node (lf 5637734469) (lf 9224173755661961019406) (lf 5637734469) (lf 5637734469)) (lf 62129453998121) (lf 7600761199080276983824)) (node (node (lf 90673421238059478307602444) (lf 765700457271476244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 107763145932836) (lf 114912724082885) (lf 114912724082885)) (lf 2056371) (lf 9150566931048665137180)))) (node (node (node (node (lf 13356032135) (lf 8855274911780210950174) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 141303619682326) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 127554489745446) (lf 1695823) (lf 1695823)) (lf 69826975031351)) (node (node (lf 7600842263877932630150) (lf 1144034160575987756) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855785096552530086) (lf 11946696754) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65427317907479) (lf 134156257230956) (lf 65427317907479) (lf 65427317907479)) (lf 140204310388959)) (node (node (lf 120409073901723) (lf 9371909862027747311674) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 6051171644292049518604) (lf 16980091067) (lf 16980091067)) (lf 14832738461) (lf 3539273)) (node (node (lf 95668787273862) (lf 141303216980001) (lf 95668787273862) (lf 95668787273862)) (node (lf 1646665) (lf 111060607123476) (lf 1646665) (lf 1646665)) (lf 68177238007884) (lf 9372026932528314974224))) (node (node (node (lf 9597722763) (lf 9298140884738121613342) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 1157559254988521498) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 134151828045866) (lf 122609439695047) (lf 122609439695047)) (lf 66528306077785)) (node (node (lf 417819) (lf 8855364992568851546158) (lf 417819) (lf 417819)) (node (lf 16711622839) (lf 1157560357318737988) (lf 16711622839) (lf 16711622839)) (lf 8120901705) (lf 3416479)) (node (node (lf 103914386137229) (lf 9372026963314640552008) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 111060070252556) (lf 12819292319) (lf 12819292319)) (lf 14967038111) (lf 3441009)) (node (node (lf 15637749927) (lf 10805673996) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035269) (lf 13153894422) (lf 128107132035269) (lf 128107132035269)) (lf 69276749652014) (lf 9372080980121890029592))) (node (node (node (lf 41784394874893) (lf 9150548923247225389096) (lf 41784394874893) (lf 41784394874893)) (node (lf 1482805) (lf 1157518573862993958) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 130853829984306) (lf 5436448841) (lf 5436448841)) (lf 68177976049722)) (node (node (lf 116560313417877) (lf 8043618185729653817398) (lf 116560313417877) (lf 116560313417877)) (node (lf 67623924949019) (lf 1062960573539254346) (lf 67623924949019) (lf 67623924949019)) (lf 67626341195803) (lf 3473689)) (node (node (lf 855771900802187406) (lf 9371909873022863589454) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548449) (lf 84671925010446) (lf 1548449) (lf 1548449)) (lf 1810641) (lf 3506557)) (node (node (lf 12483649674) (lf 909815644944941070) (lf 12483649674) (lf 12483649674)) (node (lf 119860459298954) (lf 111061009776666) (lf 119860459298954) (lf 119860459298954)) (lf 111225898279995991730552880) (lf 7527109337371195686940))) (node (node (node (lf 42884040622095) (lf 981886979388424236) (lf 42884040622095) (lf 42884040622095)) (node (lf 9002857885867424759972) (lf 1157522972178006058) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 130855172161606) (lf 51132995510293) (lf 51132995510293)) (lf 139105067245805)) (node (node (lf 972878685320454292) (lf 8043681238323460374586) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224227824150620029098) (lf 1157554862176436328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6241869901) (lf 3506477)) (node (node (lf 2953117733) (lf 9298239994716249522262) (lf 2953117733) (lf 2953117733)) (node (lf 116561924391109) (lf 111060204470286) (lf 116561924391109) (lf 116561924391109)) (lf 61579698176040) (lf 6862900443329807499280)) (node (node (lf 61026184060971) (lf 17248190484) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 127554355527716) (lf 130305886871749) (lf 130305886871749)) (lf 68727597867061) (lf 9372026939125384740892)))) (node (node (node (node (lf 11342651527) (lf 8043681222930297585694) (lf 11342651527) (lf 11342651527)) (node (lf 8781505959783715651726) (lf 1157518573057687578) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556295) (lf 135251071254566) (lf 61028197556295) (lf 61028197556295)) (lf 69277219209270)) (node (node (lf 82209907429036952849072140) (lf 1144050653250650156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 1157555958064201778) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568621101254) (lf 135255903092846) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445881521099733975230)) (node (node (lf 981886983818403978) (lf 9371927876426256826426) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341807) (lf 9395421196) (lf 4228341807) (lf 4228341807)) (lf 8523604059) (lf 3539285)) (node (node (lf 26940786663461) (lf 141296639590412) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874311) (lf 134150351650836) (lf 57729796874311) (lf 57729796874311)) (lf 139104396091597) (lf 7526974227183351070744))) (node (node (node (lf 10403045515) (lf 9372062969021915398174) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 1157522971775352868) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 107764085456946) (lf 122609439694991) (lf 122609439694991)) (lf 113643749955257345633878072)) (node (node (lf 5704687637) (lf 9150548926545760272430) (lf 5704687637) (lf 5704687637)) (node (lf 12416524441) (lf 13288611910) (lf 12416524441) (lf 12416524441)) (lf 14564384969) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 9298086866831360507980) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 134149814779916) (lf 17114325151) (lf 17114325151)) (lf 778333) (lf 3539313)) (node (node (lf 128105521160357) (lf 1157554856002420748) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012101) (lf 15838576662) (lf 15638012101) (lf 15638012101)) (lf 140203907735727) (lf 7600770212876601507868))) (node (node (node (lf 112710479126669) (lf 9372026945722454507560) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299813) (lf 909818394999078950) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 8707908135768241799218) (lf 5436416017) (lf 5436416017)) (lf 139105067032763)) (node (node (lf 30238650343447) (lf 7896125297933001785398) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399648939) (lf 1157560357721391178) (lf 103916399648939) (lf 103916399648939)) (lf 121510733373595) (lf 3391773)) (node (node (lf 1318945) (lf 9371927887421373104206) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 6567806580245934718990) (lf 2105529) (lf 2105529)) (lf 2105561) (lf 3506559)) (node (node (lf 33538124898341) (lf 1157552657113350158) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162635) (lf 134150754304026) (lf 59928820162635) (lf 59928820162635)) (lf 9445818464107209818288) (lf 9150422815860589019164))) (node (node (node (lf 113809185431691) (lf 927853678659469356) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424767508519) (lf 909820594022334506) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 127556905664586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445872510601273245884)) (node (node (lf 50029859676187) (lf 8855355991966666555450) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227823600260169882) (lf 1157562558757945448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6241820701) (lf 3359035)) (node (node (lf 12080971941) (lf 9372081014206750490710) (lf 12080971941) (lf 12080971941)) (node (lf 1630279) (lf 130851414065166) (lf 1630279) (lf 1630279)) (lf 132506789159081) (lf 783705503087034384)) (node (node (lf 61026049810447) (lf 141298250317846) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871693) (lf 135250937036836) (lf 130305886871693) (lf 130305886871693)) (lf 65978550091828) (lf 918821190502809630)))) (node (node (node (node (lf 13490135185) (lf 9371864810638310735902) (lf 13490135185) (lf 13490135185)) (node (lf 3288719377) (lf 1157536165243994138) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330887) (lf 9224173771055123808298) (lf 61029271330887) (lf 61029271330887)) (lf 136905775308983)) (node (node (lf 97316511015053) (lf 7600896323561772761134) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 1157536168062566468) (lf 3825639449) (lf 3825639449)) (lf 1108007568621101254) (lf 1056895)) (node (node (lf 51129237069845) (lf 9372062984415078187066) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 7453223273088327909388) (lf 4228243487) (lf 4228243487)) (lf 6375989279) (lf 3408225)) (node (node (lf 10920940896786848227366) (lf 1157516373094875148) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12101532535098593321028) (lf 10334978070) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 16913375436) (lf 7526983234382605828120))) (node (node (node (lf 13624369291) (lf 9150404808059149271080) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 11006910500) (lf 3691421747) (lf 3691421747)) (node (lf 131405532684431) (lf 7453376416366379712562) (lf 131405532684431) (lf 131405532684431)) (lf 9445854496202495295672)) (node (node (lf 99516339658901) (lf 9298239972726016966702) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064487979) (lf 1157555959406379078) (lf 33539064487979) (lf 33539064487979)) (lf 16711885013) (lf 3440913)) (node (node (lf 52228882915351) (lf 9372026965513663807564) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 666610811652964366) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 729169) (lf 3449251)) (node (node (lf 1400875) (lf 725160913396727822) (lf 1400875) (lf 1400875)) (node (lf 5235114059) (lf 16778215446) (lf 5235114059) (lf 5235114059)) (lf 139654084812974) (lf 9371657643955939688476))) (node (node (node (lf 112160656171146) (lf 918829986595848236) (lf 112160656171146) (lf 112160656171146)) (node (lf 101716973740181) (lf 11141128230) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948559) (lf 129755526299716) (lf 16174948559) (lf 16174948559)) (lf 68727732084829)) (node (node (lf 5838725143) (lf 8855401025763917086774) (lf 5838725143) (lf 5838725143)) (node (lf 105015911276715) (lf 17248911468) (lf 105015911276715) (lf 105015911276715)) (lf 138003407790235) (lf 3522845)) (node (node (lf 270353) (lf 9372062995410194464846) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 97866064740366) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9445732885817342951584) (lf 7895891089861657165840)) (node (node (lf 59926403964941) (lf 1157560353694859278) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625469003) (lf 7453250307880231714852) (lf 59929625469003) (lf 59929625469003)) (lf 2056437) (lf 9371864809538799108124))) (node (node (node (lf 113811198713999) (lf 1135019264605519916) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258007) (lf 1062942981353209898) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 135253487173706) (lf 134705007206597) (lf 134705007206597)) (lf 69826975227999)) (node (node (lf 3959676955) (lf 8043708259921224646714) (lf 3959676955) (lf 3959676955)) (node (lf 8389107771) (lf 1157560360003092588) (lf 8389107771) (lf 8389107771)) (lf 14832853205) (lf 3440961)) (node (node (lf 1368103) (lf 9372063002007264231514) (lf 1368103) (lf 1368103)) (node (lf 5772001351) (lf 9932292116) (lf 5772001351) (lf 5772001351)) (lf 131957033337000) (lf 7527055287578597376016)) (node (node (lf 131403519221931) (lf 141300532297750) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 107763280150566) (lf 130305886822541) (lf 130305886822541)) (lf 139104933028021) (lf 8043591150937750011934))))))
set_option maxRecDepth 524288 in
private def p25093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3226bec6cd0e7e1c826bdc6b30d8135e62a4835d069200140aa46e18eaa1b8203bc077000535de02080029aeb03a46b481269adf09d430b4d37903e1eaa67dc03102a5333601a8002955f34dc3d588fb95be207e35686a90d4e23ec40f898491f71aa4353858711f52a662b48856931b2abc1ed8ad69093159442449438d561aa406080bf0c0924fe306897092771aac35486a7130e18344bb48fb8b16226240fc6ad0d4e207a440ca99199a29aa40fc5870b1a224a3d5c6ad0d521a9c49f89450f56162444047df89060dd23d5cd3715bd1e361db83708e571ab435581af0af9079e3d5856103ce34dc35386a9128a1ab449f869d0aa215241ae8351069222041138589060e29144c681bf12761e3457a84590fbe174409a872b0e6a03c401e80030d721ad437b86c3000a250c04c8a0b02aa08ec173881f11f6051c1694943952a0d5c1a4800714ca0a3c505827b10d524ee0f38d370d5a1a9c49f86a9128a0d6c4408589148a156c1ae80a3124f00e465a46b78d6e1b12464c0070005212e09d89d68f57079c69b86a70d56250c35489450d5a24fc2a8835d06a222042c48aef0ac61594493884b003600843c68af50fbe1eac5228d4702691eae35686a7127e1e3422c8d370d5225144408589131a0c1c11381e70d3a010c02e87ab013600cc01a80310d7a24ec35787490ccd079e35586a712861ab449f81e71096159456d86ab0d5a15f40f3c8c9008605a435386ab12861aa44a286ad127e1a746b7892708aa158c44082270b120c1c0f385d119f61bb26b7c8c9008605a435386a9128a1ab449f80210f1a057c116845901361af435786ed1102162418381e6927312cc07448c991921a9c35589430d5a24fc6b78563124e159442580210f1a34dc35489450aa20d741a888810b1226dc57e80450fbe33dc09b48c98d4e1aac4a186ad127e35bc2b189270aca212c010878d1a6e1aa44a2855106ba0d442f785ed119224e44408af50fbe031409b4d738d5a1aac0d4857c9ae309f44354d6f8d562b6c35681b90af935b600580028f571aac35389430d5225141ab83510bd617bc2f688c9127209cc05980c501861f7c3d5815b09fa0c2409384b3054e35ae0748d698dae1d2c3654d658d661cc249dc6410d4e1aa44a285510a920d441a482f309ce23ec323893a95eb046c2c4804500c226da523c6ad0d5615f4011857a904b1ab43558af3148e06e42c14801900221ac06d8824952718dc1cf8741106f1ccc3854825871e21ac35686ab0d4e155c2a485dd0bc215ec24d897112ea158c549827f15e9200643580d7016615241ae83491aca20046b4815490030e3c05986ad0d561aa4353835706a220e441a8837104a158c2f680bd15e620042c181b904e535a61a4854906ba05446b3c037196935962ab85510911358e0dc81789ac31ab4355857a90d721ac473ccdb15bd21ae35386ad11ce1aa443588ec9abf04d46aec03f000521ae2c4886a9ab708b422c809a9ab313445654d57845a11642e84d55860619b26a9c74b0e91354635586ad0af91b4e35b86d29a9f006c00149f593ea18a44f84a45950226dc0ec8a449a9b155c1ae835701dd352e01c80029a930b9c1264d47807a000a6a2cac5082e2c1a6a1c2e90221350635686a70b7934fe01880029a7b0d6c1a4800f001a084269dc037000534e612c81729a6f1ab435485989a6b1a9c298855e9a3715243538d1a82a70d242a481529a67042c0014d318bca0a3a697c5410d0a1d4c38e4d1f88ba14946928d1f0abe0f144d5c4bd06e9176e35684670bb526a64d489ab06bd34b62a4854b06bd34ae2f182929a530dac28384049a4f1ab42ed4d2589fe14041ba4d238dfa0cfa690c5c90b61347e22e8d1f0abd3436686833e9a3f0e8c2224d1d8706000a68dc5bf0891346601880589a2f1adc3944d1583120a3a689c6b10e7934462a086d70e961c7a687c74b0dd91c9635a87250a81343637d87538eaa1d4a685c4ab08ed15e62bc863e94932924525835e949b2934527835e9a130c941764d0784ce06940bd49e984c6031a4f3c9e713d20d7a682c41918b1053e0b08329029d340e1848d028d131a7c3444d038d4213f419f81270dfa34063a586d699ff1a942e7833f0e621ccc3804cfd8d421a942c84cfb8e961cb267cc3a5070d33de136817c99eb1ab435486a712c2169c4ad4cf383e607e44e44cf183d2071a677c1f1038d339635686ab19c928c654c80af146133b620c83c299d71ab4355857b071e0dea674c38f072a0dc45574ce78d5a1aac2b3856911c933962b3856912d9338e51380af152133866538cdf8bce2a4266bc6ad0d52335a66ec3f106e9336e35686a90b35236e2d585a711b523ae35686ab0d4e23ac47285a511b933661d2857a99af0fbc2cc4cd5833605c2669c1f9030d334658284171585333e1f083c0999b09ec5084ccb945a02bc54b4cc9813a0014663c02f011d331630788c2998718344af48658d5a1aa445f8864998300bc65fc00d000532f6017809d011d32ee0ca8182917f1ab4354858b0b1a22fa432c8650b0e218a65cc285030932de0178cb5800a000a659c02f000532c61ed8368995f077c1f08878995b1ab435382070b7d32ae0f981c6995329f40f98af0994f02bc5134ca5815a281a651c4550456159c2e74ca186b60d5c0c481bc993f156c2ab83810775) (q (ReplayFast.packedGroup 6 0x154403989630bda19b42c28373081a34da12dc5850ab6154401f81e3881234da039c0730d5a1a9c35589831092160c504407380e602cc0b4819d0d5e1d2437686a90d4e1ab44c2830909fa031434e81a71126078c002841f0bd619b440f81e704b6000a20fc5570aa2122c1b8825b1969078e35486a70d5a261418480c50ab60d741ad80a30f1e0114112899f03c626540df841e84b71aa435680c50ab6154401d859b081101ce0b4819d0d5e1bcc36b86a90d4e1ab44c2830909fa056c06286ab1306156c1ae835b06a20d246bf812301e2096c465829b0f1e028c4f18263196a00e403982ed0dfa20d214dc6ad0d4e0a6a12dc5ef0542096a169c48315d10a6e0228892833b1a9c356815b0d56260c365819d0f5a12cc15380e6833b1a9c356819d11961cec35589830aae0d741ab834901de1bd40618a0f12c6099425582d30536363a169c35d06ae155c07786f506921a9c35586ad13061a743198607052624fc435419d8d961aa435386ad130a1aac4c185ef033a1eb416984ab095e258c49780c50aae0d741ab80ef141e2abc24180191382000a169c6a70d561ab44c182a10d5226142f7869d0e7618cc30386cb033a1eb41698d4c8c0b25c4306886a85a71aa435386ad130a1aac4c185ef049e03141ab8349141e18145578483138224fc001886b0bc2001c147419d8542056c25980b901c9031635486a70d5a26143558983008606743d6815d09660a9c06288cb0dee0b4c52946f78d521a9c35689850d56260c06288cb0bde33ec41a819d0f5a0a9c25980430d3a0d5c1a480d710d61bdc14986070c661cec35786d71ad20b4c3f74d6982ba13f405c8d7e85a70b4c0018055155d1bde35686a7033a1eb467d883501b225c42ab85490bca126a062c6f70bc2031237ec0f51235031616980c500061a9c3568cfb106a00bc01886fc818b031435386ad0d52261435589830aae15442f6848912c527d64fa89f2818b0b4c35386ab0d5a260c0ce87ad054e12cc0ae80430d52261405980c5000603a436586cd0d5e1ac436b86bf1afe1fbc028805511261e3c3d5822508a6026a68dc4e312f51bde68d835706a21bdc0bc826e8def0b4c37b8d1b03220d5c1a48d688dcf1b3c39986e689eb05746ba40c58d521a9c356898509fa13d43f780c512c5346e1ab8d1b0dee0d440d3826e9b1f21ac6b4c5dd0525346e35386ad19f620d40ce87ad06ae0d242ee829310d6035c49fc6a70d561ab44c185570a92284424d893e9a071cfc3664cfb85a61d2c0014a538fde13f405c8d7f1ad203924aec6ff067d1d2e1ae802f19f51bde16980030d5a1aa4353835d06b60d24019802f00621bdc1088153118220d4032878f00a61eac2d0881f1502107c53246f78d521a9c35689850aa215241a88349006600bc018803519c20bcc27389e11236191c4bd46bd8d5a1a9c2df441f8d5a1a9c1ad834900c607c410888c085a71a9c356841f033a1eb400286a70d561ab44c182a709661a742a4835d06b60d5c1a48009000e005400981551092160c41a8a0913ae298c68180d7028e04ec303886b145218d414787390d721bdc169821114fa07c446042d384761aa435386ad130a06fc173891b05fe0b4a20fc6ad0d56363c00d857b0d5a1a9c003835b069200143c78d8f003624bc22b8357037a1af410888c10012156c68d86b3083e294a35ec1690d4e1ab40ce87ad02ba010c3548985037e224c183822503c6026c376874b0d791ace35686a70ab6346c2e1441f9b1e1a9c356878f0d56260c0ce87ad0966057402186a9130a1a744ae8d931182170c034821f13b6273404b841f082e1b044e886b307e21c8c3d584f90a81364e35686a706b60d240c585bd0431363e35386ad0f1e215c114819d0f5a1aac4c182a70966057402185570a920d741a48005001200b40aa88351b26026c35f86b10d9a363c0734d938d4e1ab4355855b0aae1524229844d0f56257422283f10afa0eea6c8c15d01d2026c366873f0d7d363e06c849912e134264b180c51195340e35686a70aae15241ab8349093e0a544b880db10d51bf651789dd0276283a37ac6a90d4e1ab44c286ab130617b42f789630186232a371c1f714cd0c663aa86f4833b010c35686a70d52261435589830aae0d741ab80ef016606740018017003235e4008800510ae160c42488350f1e0a944c58a0913ae08a40a3813b1a0628a409487ee844713943208668833b0d741ab855701de02cc35486a70d5a261435589830a920d240178155106a06743f780c1128601544b187ab0b42224c2f6858d15f906760ac8031005e00cc02186a90d4e1ab44c286ab13061a741ad8351069213f41848d7f0dae1abc37186fd1126363c42b82a504460cfc18f831d06322304435891b042234240bf8247033a05ac4654d8f8d4e1ab4011801d125e1e3c112845702b6363635e809a9a23344409249c18d5a1a9c2ad855106ba0d6c1a88405079200ec01f83c712f6028c09a815312ba1e3c3f7883500ce03dc4e04d8b854e18cc074874319531c9c3684a5394a636241ca8ca914c5362652a8a7503e62afa529ca73155607cc5294d87807635b26c2c6ad0d4e08342df4d83810e000a6c0cabb159a105c5784d7f8612049a6aac5ef1aa92a662bd801b0af9212635686a71092158c54c48498d5a1a9c424892e9abf15441ae83511abe) (ReplayFast.packedGroup 6 0x12bc54941339a7e04ca071c48306e501560718054879313841e4800281c717842ee86a90d4e038c6bc883881b723b431280da860f1ab4355855b0a9211141c1857a844f019c41c4055955e03140218d3f000600cc01a805500a6089c183447783b6290a183c6a90d4e0d441a485e105da24842ef8152844f17ac03986a70bde1f0c3b58227060e16240af845908ee1d243578d8c8bdf2abc05985eb00e61aac353869d0ab615440ad84fd0612049c2f786d90b0a16243588403112e1c541b084831a162222071c6a90d4e1aac4c385570a920d5c1a4849b052625dc435860d01c628422f7c4fd1afe17bc336419d8d5a1aa40ce87aa8ccf01cc35486a70b1201143f84605874e0dc206dc6a90d4e24ec06d89768bdf1d3c39386dc81b7036c50840c5818a000a169c2d30fd61f6c08187be85a70b4c40a80f7122d09c64da8a29023a27c20a9c15304e20b3c1688a6e84e32a241658a9a82a7285c51982cd143103160a9803b0189054e2a8835106ba09c409a86ad0d52156c1ad834901460314020822307920f1c6a0821702a6166c2f741538aa20d441ae813500e61aa435381530fe216243e1415386ba054c2ad835b014601cc35486a70c0a16243c888c512c2011403489948c0b01cc353888710ce1fec44785a901ee28b22f7c35b0692085c2ad835d01461a9c54089b713b22be40fb87810f9a011443342238d5a1aa43d585a1103e088a23bc6a90d4e1fc434e85510a9219b433384f10c82139c3f5441f80e61aac353891f0aca2112169c0fd01ea20c214dc2d1038909c601f80c484471a9c4db82230ed6012c3be4223808e01243e141e789360e2a062c55b0aa2088c55740738d5a1a9c2ad855106ba0d6c1a880c500e61fbc09b813504e2250c55781e70012000c01b89c101460e9c01341e786a203142a8835d0d4e1ab403987ef155e04d42ad81e7000600fc11141e78d4e1aac356898306a203142a8835d00e61fbc09b80b303ce09c44a187ad02ba1a742598d8b0c0e155c2a483570692001c14a849f0c0909c60f38ae88447336c20441e786a203142a8835d0d4e1ab403987ef026e1aa44c286ab130617b42f78d0883c700dc65f419d8b42207c4db4073833a01cc35486a70d5a261418484fd018a1aac4c1869d0ab6155c2a8854906ae0d241698963044611dc3d684b3054e1b5413885eb03c6079c6948409125e1614400866d0e921abc39d86330c0e126c14a8971000e12441c58ab883c7056c35486a70d5a261427e83090446078c20f812484e3056c35486a70d5a261427e83090446078c09282710d961eaa138c6a90d4e1ab44c284fd06120b4c4b1822308ee1eb4355898309660a9c36a80b30aae154405c88cb06ae0d44138848b02b6078c0928073018a156c1ae835b06d624bc14d88010f1e091c051891b000a000c01b803900ea285c46081c11125078e35386ad05a6258c23b87ad0d52261427e830904461aac4c184b3054e1b5405985570aa2078c2f5848883c71b7435a874f0d4e1ab4354898509fa0c240ce80c50d3a156c2a881e2890f287c1f0899a88ef088c0ce86a90d4e1ab44c2830909fa056c062869d0ab6155c2a8835d06ae03bc37a80b302461b7435a874f03c719b42c281e285a7067435386ad0aa215241ae834905a603c40a8883501ee346a169c6a70d561ab44c184ab0d5226142f6819d061213f40ad80c50ab6155c2a8835d06ae1ae43d680ef0166048c36c86b10e2a11dc1b08405155d067635486a70d5a261418484fd0d56260c2ab835d06ae067407882d312c61ae43d6848701dd1ae6255815b054e02ec35c44878d4e1aac356898305a6258c25586a9130a17b40ce803f01e20c2427e815b02361a7405981230006032436b801700321abc42b88490e760a9431b42d3833a1ab4353803f01e201cc3548985061213f40ad80c50d3a156c2ab855105a6121c24280b30bd62abc091840d0dba161435a874f0cd90b4e35686a70aae15241ae83570692000c002800902aa126441a897101b21eb407786f505a513562ab8549071212620cec3bd00e61ab435486a70a920d741ab834902a220d40ce897b01ee13543d680d710d61bb405c88cb0dee28cc32c82471a551bde35486a70d5a26141a883490c82191c48d86f3848e0bc2376c6a70d561ab44c182a709661aa44c2830909fa1b560ad86b99ad6048a26ac6a70d5a0d242a4835d02a220d428c80f70d52261418484fd02b6155c1ab835101de02cc37a8123145e1b5435c871909aa1904323891b0bc20bc20cec6a90d4e1ab44c2830909fa056c2ab835d06ae088c37687ad01de02cc37a8123145e1b7435a874f03391bb603986a70d5a0d242a4835d02a2034441a4223815601ca0cec30909fa1a742a885490bd6088a039c6a90d4e1ab44c2830909fa056c35589830d3a155c2a8835706a2067435786d70e9201cc37685851aaa19b433588cb0bd617b413989630166048c3798cd709091bce07886410d5a1a9c2a8854909ce35644bd46ed818a265c50586a70d5a01cc44981e113ed01ce66d8073033a1abc38986a90d4e1ab44c284fd018a1aac4c1855b0aae15441ae83570dda10341b0836b12c617b42558477016602ec07787ac8ddb1eac06289970d971ab4353841f8096224a039c19d0d5e1d2435486a70d5a261418484fd018a1aac4c1869d0ab6))) (q (ReplayFast.packedGroup 6 0x1cc35386a90d56261c00b85631266159442e80210f22116401187af09660a9c0ae855b0aae15841dd822b002a0d742a8854906a202e407486cd0e7e1afc04c80c501b2000c0648d5f026a1114083822712c1036635486a706d625140248898818b015435486a70d56261c1ab835113ea27cc13989e50bca233412889ea8173015435486a706ba15441ab8351016604dc13987f10172233200bc6a90d4e1aac4c380c509f603141158017076e015c35386a909ea1e440af853d0e4e1b0c04c809b08e21cc439987410da21aac4c3869d0a7e217401181b90f5e12cc074863701660362238c04300e61aa4353869d0ab615442e785d108e2161435a8a9c8a7f06546a8453d8d4e1aa427a8791018a005c1db805704561aac4c380730d3a1ba439a85cf0b46006c0bf81af10ba0a940cf44f5802a1aa4353835d0ab60d6c05180d711321a9c354894500e61ab42c585a115bd015e02a86a90d4e1aac4c3807306ba156c2ab855106b614fc29e845908a21e444a280a30042007c02b804310ba1ebc44c87f1054a0c1427a80bb0dad19b64f8827304b22332115c0730d521a9c115822d10ba00843c844718d521a9c2ad85490b46108422489608897015435486a70aae15441b084730d75006e2ad854906b60d2400d40d980aa1aa435386ab130e155c2a8835706a209cc24588cd0be22592062c6a90d4e24cc02a835d0a920d240aa8839018a1ebc6b08af313ae28240a480d8818b1aa4353854906920d740aa883902b201cc4998455002a1ab4355869d002e160c0d781b9003a1e441168003018a026436187270e6a112c2c28d568897271400a86a90d4e000c44c89d903c2076c4ca80331391031635486a70ab615241ad834900ce01944b088c5088a010410840178d521a9c2a4834906ba055441c80150ab6275c55d8a09027628a4001803f0895005602a86a90d4e1aac4c380730d3a0d742ad85570a920d2400a893308aa158c257800902aa20e40628af313ae2aec504814901b21ebc00880170f2221741168067054a258422485a30b9e1cc439987410cda18d206cc1590d521a9c3558987095e01cc2b1845500aa1a742ab85510a920a9c06c8977093e181c31a873d0e821d0c39f87330e4e1c8438586d10a820e7c074847106c21b5e05986bb8916259200dc4490432006a336c607092219b22f7c2191189112e566844508322582062c0151ac1006e35486a712c201cc46285a90895005606286d70b460e0c03986a70d5200543c88459045a057c35589870d3a0d742ab85490692006c00c815510ba1ebc41c8565054a12cc2e787310e661d04367863501ce181c2f7444b8d521a9c4b086ad118a170c03489da818b1aa43538961018a01cc22586a70d5200543c8822d02be1aac4c3869d06ba15241a4801b02aa217441c856500ce173c04c86af8e6a07ee39386c2818b1aa4353807306b60d242d185a9118a001c10c40558d521a9c355898700e61a742f58055018a15840fd8d4d0f5e057415384b30c6e1cf439f86bf0d5e010c36a86ba8daf156c2a4838308911b5635686ab002a004c2c146b1845a116404b46af8d4e1aa40fd86af0d621e42365c155029220e2358c073045a1a7435486a70d56261c2f5805503f635343d782a7018a158425986370e7a1cfc39784590b9e168c35f815d06ba156c2a4835b0692002400380050132055422482191072258403588c48d5f0d742ad835b000a028a0fdc0c50ac201542f586a90d4e1aac4c386ad0d3a0d742a8835103f61ac409b87f10d961ebc15384b30c6e1cf439f86bf0d5e056c03986a90d4e1e441168459091e026a365ca4701891ac606281fb0e56158435486a70d56261c039869d06b60d2402186b10f5e007c011879110ba057c1168459054a026c36180030e4e00cc01786e90e6a08440cf85cf19e62312358c043018a15842f586a90d4e1aac4c380730d3a057415384b30c6e1cf439f86bf0d621aee6ad87908d631aac06281fb0d5a1abe010857c8bdf0364336448f808a22620fdc6ab018a1ab42bd40d780a6000a062c0d706a201542a8835d018a04cc09b40d78d521a9c355898700e607ec35486a70d56261c039801b0d5d031635486a70d56261c06287f100e6002406b81fb9266158c56d40d78ab6155c24783ba818b17bc35386a90fe2056c2f586ab130e01cc34e835706921ac415384b315b6158c2b2893310ba00840628791008608b422c809b0d761b0c36087550e4e1ccc37887430d9e18cc073860700061d2c41c80d901ae25dc4768c9f052a06244b0817f118a019c18f85a903f51ae635486a70e9600c40178839109628a235ac3e3081a2512358c6a90d4e01541ae855706ae1ad22f7c6a70d5201542f586ab130e01cc34e835d0aae0d5c1b086b1126617bc15386b581de1eba358c6a70d521fc4247c6a90d4e1aac4c3848f09f70a94153885d00461eba247c3a700aa17ac35486a70d56261c039869d0aae152435887af09662b6c2b2885d00421e4411684590d6a18cc303849712ee123c4a2836b12ca02ec4f7448f82b613ec023809b0d8a1b0438387330e521b3c2a0848f01cd1ad60398459045a1aa435386ab130e12cc0ad873d0e861cfc39386bf0da2026c0748047017625141b589648d631aa435386ab130e01cc01186af90ba159456d466d892e25da2f7c4550ac6) (q (ReplayFast.packedGroup 6 0x89c268822a85430ef42a8854909ce156c20482a104e511561de825b05a2089a225c39506c90e764dc81df15f10a964dc83e115f10a86436864910f109ce1de85510a92139c2ad8409137a28cc5808caf03be21b408187f684e324443e9891515ea1e2212dc487145508ae43786451119089e4de83e11601088e2d585a900e5068651684d1160d067651682d1160d05263bf878b00d61dc20a3c06700d21ff209dc7ab0d5a1aa449a85a510ee162449b413782b602ec15180e88267227466288b6824f16bc2b2861282431184280855e820f1a942e740e78c06142433940db8d520ad42ff863a81af058c09b40c5861219aa061c5430a8e102205ec15b060a0114093401f854e12cc2a08d7d01c9005600a8005003e32cc00a401f8aa2156c00f80bd080a005405fc03b196902f600a80050d521a9c1ae855106a2251444c819d00961fc469d813480472bc40f98a62803f1aac3568023003d02e62ad85510812088a011c3b70af5007e56d801f0d521a9c355898700e6158c2b289331a9e217200fc01500c61aa435386ab130e01cc1ae855106a200bc01b81350fe2056c56d85630aca24cc42e80210456008c3c887af08b20a9c25980990d821ccc367801f01d1015e10281d0803f02ec06b8964802f1ab43558cd8802b275400b8015075a007a02ac0330005007e00a80b9002e015435486a70d56261c03985570aa20d5c1a8801f04e6041c466856510ba0e9c01180c509161ebc05e8964803f005405c80170d521a9c355898700e60d742a48349003e159442e802100461e443d781551072019403388c512c232841c080da803f02cc00a86a90d4e015c00f87ae80af1aa435386ab130e12cc02b401f802a005c35486a70d5a0d742ad85510a920d241d3801f0f22055450488390276019c51489611a3a1ae401f825b080a16845774057802e0e9c02b86a90d4e1aac4c382a70172290c4c5838f002e01cc34e80e904560e9c3688aa70e4e1ba439a85d10b9e168c073817f033e0d942c5816e802b02e400b83770d521a9c355898700e624cc22a8563095e0e7438587330d9e35844c58107016600543d782a701d1005635386a9002a233405c80730d56261c49985631ac2041c4c58455095e005c1bb839d0e121cfc390869d06ba15241a480c3017e055450489650fe220e40a484f70a81005603986a90d4e1aac4c389330ac6358405c898b00aa2bcc5218455095e005c1bb839d0e1a1c9c38180150d3a0d742ad854906b60d2415082570006055450486b91072051c051833f045a1e42083c05515e6290c35486a706ae0d4433640d993ba275c31489de81af0dac11140b9817202cc0b486a90d4e1aac4c3807301ae08ac06c8021003e21743d78565054a04cc0ae84b30dce03a206cc0d7002e0e9c02b822b017202cc00a80550d521a9c355898700e61a741ad83490f22057c090856510ba008c0d387af034229a415384b301d236444ee86d101b21c9c39a81070b99068635386a901ae1aac4c380730242159442e80230f5e069c3c8815f002e0e9c02b822b017202cc00a869d06b60d24318862f01d2364436886cd0e4e1cfc39a86bf013203642e685a3043223140fc8cdb14c9036602186a90d4e156c2a8858501b210343f880471289048635386a90f22057c06b8017074e015c11580b9016605a4355898700e61a7409085a30b9e1cc439b87330e0e1b3c375813310ba008c3d782a7127104ce15281a08243005c06b83ad13ae005435486a706ba15241ad834901ce069c0c7821702aa282441c813b1a8e28a2073caf113ae1aa4353835b0692039c53140d7802e0ddc00a86a90d4e1aac4c380730d3a0d6c1a4893308aa158c257839d0e1a1c9c39a8d6113ae035c3c88029045a069c2e78a63020f168c073c1f90bdd035e1ae855b06b6028c6b080730d521a9c35589871266158c00a80030d72282205cc169002e005402a86a90d4e1aac4c3807306ba156c1ad80e70f22028c08389330ac6209405c80d706e1041e02a86a90d4e1aac4c38073074e0eb401080b910ba159457940e7802e015435486a706ba15441a880e7026e1fc408383a70172123c4dd41078d521a9c1a8855106ba039c09b87f100e6116404a801706ee005435589870d3a24cc0148563095e06e4138839d0e1a000c393825b0e6a355a073c07308b208b40af801706ee1aa435386ab130e010c04d86c50d821c1c39987290e1e1b3c07389330ac612bc1ce40e7802e015435486a70d56261c039869d06ba155c2a8854906920e9c1d6848b12ca12ac4f780b913ba2bcc556856508de21742a080230f5e0a9c36580e6817327bc2258aa4803700d402d4017802a1aa435386ab130e01cc1ae855b0aae15441a880170ac2158c2b2893310ba08ac1dd802300421ebc3c8815d054e12cc22c801b0136364436186c50d8202cc39387070e661c0c39486cf01ce02e409986a90d4e1fc405d896506d6018205cc6a90d4e15241a4835d02aa20e4059869d0aa20d444ca8137028e05243f8833f0242150200dc6a70d5201cc3558987002e158c499856510ba00843c88023045600541ae855106a2010c05c81a70036168c08380b3026e123c3f84107808601cc22c86a90d4e1aac4c387af09660a9c0ae869d01d21b4439387350b9a0364333889881b30d742a88351026a096c00140b98086) (ReplayFast.packedGroup 6 0x36606c8ab88f5b0b9c0a8409380720814005809280af00e402b41c9807a0b9c0e840d981b206362f28ca51521036635d818d0f5e01040e483d10f5a036457684df19961efc2108ca713951efe0c687af008207241e880d915da137c2a48557092e28c41ab83490526182a3d6c7150f7d072635d87af0a92156c22486c50f7d06363d787ad039203643a4855b0d76152422186a90d4e155c24b86c504962bb43e7803d05d619640e884c7031a182c1e18ad6831b063400147cf8f5e338a3e6c5490aae125c1ab83490526182c57547af81b2179c57647ad81b21aec58386bb0bce180a3a4c55b0d761524221855706ae0d245338a6b14b229b420b85e70522125c305c7490d561a9c3054715807235b2125c709082e274206cc6d701b2092c3df848b8aae152424b86bb0ab61b1422486c30d4e122c4a746c586ae0d2414987cc84971b1406cc7af0f7e1f0c02085570a92125c32086bb0ab6178412581d1040a112436b86410f5a036421087148497010435d855b0aa21524173824b09ca0f4422487cd840a002c0c947c38aae152424b86bb0ab6110c36b85510a92190427086a70dd213ec20b82e715ae1bdc33d896a8f7f072453047af8aae152424b86bb15e22c1438c87ad0c52178458147ad8c821aac35486a70aa215244b989750c8a190c48589670f230b9c272478f840a002c12581928f0b21ac58386ad0ab6152422188db030d1dae3c38ce08ba31aec573448b884227520e4c17f039217443b5446f88de123c24546c58d76180a2e8c5e50391142603986ad0d521422245c6a90d4e122a284c9010c8a256a255cabf15862aec562873d0cf601ca0e4c1c90ba212ac01e81d103d205fc3c244ab99c22bb42a4855119c213940bf834906ae0a44255850915d517462e8817f039200f40e886bb06920d6c65a82188ba3179c57681c90bce15242a884e50aae125c36b84fa8393072435d860302fe0d241ab82910aae152424b86ad04fe1b5c3c2886b0b4e237a0e4c5490aa2179c17384e50d76156c0e4804107a207346c184488393179c173824b0bc21aec0bf835b0692174410c81c9196917462a4855109ca155c24b86bb0d56156c2218aed0dee2bac09985d11b02088c3628b030c52259a35dccad0d761e2e2f2876b8d561a9c2ab854906ae0d24147876a8d7732b435d8a608f0f1aa435382eb0e5e196235dccad0d4e1ab42df81e90d761e1613f81868d771a9c35685bd081e1aec3c0cceb15711aee35386ad0b7e07a465685e10f022b0c55d8ac10c521aec3c1c275030d1aee56185570a92125c35586d70d7623823c0c6a70d5a16f43bfc40f0dae0dfa3bec25102d91dae24c86248e9732ec014463189220dfa29fc53f0c611d2635586a70e92330c43547498c12183c46e473d957e172455e473b9012019c3c246b58c52185229fc6b50a7d1cc61428a0c8d6b183c35a472f89be3382393c0090005182e305894e8e331b1458245d18a9215442728557092e1ab435586a703d2174457686f712a625444ab86090b4e2c122e8c5d10e2a2c1a387c3510692338417947098e1e1c2455f47158d521a9c2a88549129e2534374864509ca0b9c47e46fd8d5a1aa4457858911651b8e37181f103f22a0a371c6e3149d14fe355853f0df91c4e0ed81c48e1f10742108ab28d771aec52a470d8f060194402470b87b60f0236cc5490ab6018c2248b07157e2b4c36284190dd11b1636c8abe8a7f1aac3628ce50a7d1c2620c8ad28dfb1b144958565108d1bde6ac8a268deb1aac353807312fe159442946f1961a18a458444ab8956123c354886b0956191447146ed8d5a1aa403989790c8a2442375c65d0c9d1ba635486a7129a253c321894689f71aa435384fb091e243c321890c8dcf19ec32846dd89a20f0a27dc6a90d4e13ec4844175833605d236cc49114191b5e55c86cd8d9a2baa368c95f1162169c4ac45d18d5a1a9c2e888ac8c172364305894a8d9f1ab4355896d0c16237a366c491140d1b1635686c48d97103c35cc1e90b8509fe35c89f9110209fc52844f58d5a1aac35484f48d8b213467289288c631aac3538073109218c42b389308d8719ec57546c18cf635c235fc2230d5a1a9c48085a712091aee14289fe8d6b1ab435586b519ce234c2b288d48d73142444046b58d5a1aac41e883f0ac620ea336c6a90d4e22d445986678c860f0a31bc9ff015a2a2a318c6ab0d4e212442d4603941a02b454b45ef8cf616ca24fcac50aae152424f8a13092209fc46c41338d561a9c09945d1929e169c4a441338266174430586091135174635386ab026621ac30688b88b9f103c1e1453f8ac6213a29eca610a1309f454844fb92d219144b544f5930221542b4892c89571aa443588cf0c862342247c6490c8e0052245c46f12ae19144aa448787a60f02238caf9082e2af2139c67b04e511be35486a711fe2414321890288ab1aa43d588f90c8623d2150c3db143909ce35380151176191c453427190c61694430425b933e077c532422b8d4e221c2ad83bd0aa210243568877110621842d382a481730ef42a8835106ba04d405c855b08121ab4354854906920bcc273822b04e609c411387870f9e23dc57a88f8844f0ef412d84d1044d09c635686a904e109ce115855b077a154420486a903821154455864504e508ae1de85510a92139c35482a104b6)))) (q (q (ReplayFast.packedGroup 6 0x1be41db8b350ed61e1c65e48ab83b61b64402c3d30f191be60ed83e1009e01343d6816f077e164c0ad8309089a066c0cc8cfe85ab086c2c282d510ae2ffa16ac6f90b0a215c60381db0386161436c83d307c22c8c1b881e9071e0dec20784190b822d542ed809f198d086e16a821b100a318438dc3a50712103c38d480583b607140e182bd03d2173c33c86110c4e0eb41c485b50af51aee1d2837084371be435d8805071216142f3821b074e2ffa402c43f0702103c0ed81c309a61c6e3b583be8d770e2c1d6838b071a0b5435d86f98b0a215c60946bb881e0f0c26381db038607a40e282bd0d7619e4308843f115618a45b981f1181d134e5ff81f116d10b5624682d5100a0efa16ac3df03b612340e281c3062e19041c6840f0786144c082817309a60bec120871b0df20b52455c43f115607c42ef83a716d522ae2ef8c14913b027c02c489b871e0e2244cc417077d225e0ca889290130f040e181c50b2a131c0f482bd0cb6064c4048658897312e424d48938b9215ba096c11302c604b42af488f876e0dca446c00f10b916be2e485af0782071c2c78679098e0af432d86588d030e9c1b944f987420e221cdc3a507110bfe0fb81c283df17240f782ff03aa07741ef839a85ff07d434085ae83df17240e281c30b22164c18b81ef09f20bfc1cdc3d70dae1c7c3168837073615aa444c41706fd22061df85a90b2521e603c815490ef07c4436c285030d218e2e284b70d16126a41ac83506fd21860f8818690bb0e941c5472d86e60dc425a85070abd1c1638286691aa61cb242dc25102e5215e2f3821a90ab07c40e1485387120e3c12548499092213e0ca8178909b185441c884b84ea06540c8484987a6162c1b8838f0add1e461e9837506e211b41c78790908f18a42fb484588320efa41fc26b02f90a4e0d28292907b1064318483b83b61f0a41cc6110ada19e42e3858b0f0e16f2412c193031e09d430b86790b8a16fc22f8824906b103c30b86790b89209611b8d26903f07140e182bd03d2003c2e78193101319e46b746378c2615b433c8636900b103c1c6480183b61fee1f086d88fe308340c747ef87120e3c1b246d983860efc2c981e90db11fae0c981e903851f6e1c7840f07111f3e236836e8f9b0f6c1df47c382de070c0ca81e9031d172e2e581d50b251efe39287568f5f18442b586790b8e16f23d6c1df07c216523c8c6290bea161c2b54787881e0efa3c2c3bf0eff0e3c3b5c3d306e11d560188129022d1d261d38009004d1cfe1f083be8e6719e430845cf8d76171426385ce8e53093c0b9472388320dfa1e4c129019d02e60df80b882bb14041e4401f82ba007a390c09314f504de2568136818b1a8406247078126362234fc2ab1a2915e635585788c6b1a8c31a412582b60492091c15b02451a1634f86848d0f1a7c34346838d3e1a0a319c6a30c65026e0af809a812f057c04b40e982ba03a2072c15d01c919a635086688cd71a8433545cd8d4a173237cc7070df11b7e38386de8e231ccc38846c98e7e1b22058c7550161150639485408e3f1c8c2a0471d8e421502381c71f0a811c0638e8540867f1c0c19f46c78e020cfa058c6c701611b2636480b0829705640a5409982be0262073c6a901cd1ac60af86b08e5f088c67a40a382ce028a09ac163026905560b0815482a305840a845d98d5a17622ebc6ad0bad1c163528ca281df059407746778d5219da31fc6ab0c7d1a6e353869a8c7b1aac31e463b8d5618ea34cc6a70d311a5e35386968d2b1a9c34a46758d5219d2339c6a90ce519c635486708dff00cc0e746fb80820f42374c09314e91b962e083870b8e0e3c2b5419f833e0cfc37f873f0dc91b662e3840f0b811b5e19f85411a2e1c1210dc21b0dae315c5f2819b030a0a145d646d798962f8c0cd86cf83b605ba362c1db03850d7637d833e843709f41ae821b1909180e19f87070e090d761ae86028d8710fc006838c8d8300bc04e805c8d77196432d85910c6f171c2df460397de076c2e8c1c5093f09040b9448b833606121aec27d043702b40c2819b1741085610a83450435092e1ed8364848f182c111813281b3091c06340938126178c04985e70c6e092c04980410a92156c35d80d908921cbc1e840d98496010406c82050399092e35d80d90126179c36285d10496156c2a484430f9903662ab8549092e024c2f386bb0ab60d5c1a4829101b22afc5458ac314aa09f4670886b0f0e110c30588eb0b4a182436740d981b21dac049418d8d521a9c32c82eb19c1036604985e70c82036435686ab0e9215f40ca827f0309024e55c818d0d76156c2a483570692024c22486c106ba0a4c2458b0715362c344f08421093d122e35d86030dae122a1aec5490ab61aec04984490aa21b0c020835c8d871aec3d785510a9213842ab8497160a1b644ed46c18d761b0c30186c115d91b0e04986bb06920d6c10c85490ab611242a887bf00820f443c881d0812700e46b68aed01261aec30186c186920d5c148827f0d8621aa049c093007215242a8877f06bb0f4427282e7039d024e35d855b0a92110c360805701261b141ae854906921eb2360c5510a9213842ad86bb08860d5c1a487bf0c060a443608a6d15362c3413e87848d830d241ab829114c21ba420b8ad70d822a32374c5570a92125c36b86e88f7f17443d7c7c315d9) (q (ReplayFast.packedGroup 6 0x14543f785cb16be32cc59445cb84fa15be42781848a2b07ac15f851516aa1fbc40f451588321f342e78bfe8a23179c62087ef015e0d8c5e643df84c606e40bd43d7832a02863138580813f0a4c0f481eb07ae17b43f783df0ade14440f8862b081e14542e5840f0b0a092c5958cc70142027c69385c08c571f3442b45118c5614422b7cc5d0ade1f3420c8b7287bf07a45968c590f9a103c1ef862b834e063a2f6cc8718de200463045cb872a32f4595456f98ba2cc43e6840f197914565b9880116d114465ff8801181d0f7e60381f1197a2db21ebc3d707be2f5405785e7189d134e0538b9487bf0f5c14987ef07be173c26985e719662c6c276c0af1651134e5a780af085b179c5af43df8fde07a463583df180e07c442943df8c6e177c3148c7087af0a4c0f48585077a0f5c6378bb9092218c41be840f08320e3c5bb837306e200dc047850708ca32f420443d78fde07a41eb842d07be07c421ecd3b1a7e2c42216c6370bbe18a469f8b3687bf34fc59143d79a7e2cc21b1cd3f16590be6131817c852707a40f58293057e0d8c5718ae7182607c45bb82f9073621741d2842d087a1cb21b1c1eb0e3607a41b181f10df2181c41b8b6886c70afc5ff87cd081e17041c4857702f10afe0d4818e85270a4c15f82f98df2318215fc293057e304c0f88b770ed60f846598b34857f0a4c5728c8715c207a40f5818f032606540d181a505f20f6c15f8c6085f307a40c98275031e065432083c1077e172c28a840f07120e341c7848d0ae2202430b862d03ba0c846868686857f2b9c5728ae115c60f4c1ef83d70f2221241ba8371192a071425e847f071e0e8418b855f0ae215bc288862d0c56088436b82f9057e34b41468c4e852707a40f586070bbe0a4c0bf81f106c620dc2698b7316f21f34314840f0dca1714246873286c7161436c83d306e2176c2e0843f16e61e445bc42938bbe161414984ed07b61f342078389071a17042e2838f091a171c33c83630c2220942c785ed18290a4e0f585df0b0a181c36c83d30bce0dc42ed85bf0d1a224c0c782930325224e60a8791181d13b65ff8c5d09da318a431c23702f120de21f838910c60e323b5c3bf081e0e9c1c446d98b0a0efc20783890b82176e0bc82370bb516ae659840883df11cc65841eb83de20dc0f586d917ba07cc455818688370efc2c585b083df20dc0f581ef17d2105c3e686bb17cd07be41b88ad03d620dc1bb8a3b147e0d842d5871b17de17242d785b1081e106c1c481ef071e18ac2b545ab86c207ac41b876b17ba0ddc51d8a3f03d2063c0c9819504ea224c24686150c2e16ac33f83bf0e362fbc31581ee912721741c58bef071e224a456c6f917cd1dae41b81eb03e6070c0ef8b210ed6334c455c27d109b179c5f1483783d6076c0e181f303ee20dc455884d00162db44408b48909b2134455c00f001a2d52440c4170c61215e3188bae90a72db46598b2c909b301c20b8631174920de0f581db038622041f081f703e61f0c41acb55103f32cc59144ed8c5218da24fc42b09f10abe157863a875310ac1d4838883d707ac24f8bf309da2f9c3e6840f0fde1b64590885317d210645a8820d197920061ca824a8f0b2f04382c0ab174113b62ef8bf50fde2c8436c84ed17de1c6c5f486bb08321daa276c6d90c5213b236cc00b001e2d445f4883d174113b631b81e9041a071c0e18b51109a12342768be9083233b40388d3f02062f02276c38d0716103c1c783bf0b1615aa24fc64103b6127c36c84ed18c11b6624f81db0f86002c0078b7718de173e20c86ba893f076c320849f0b9e13b40b982510bce30da2e7c49f03b6190427685df18c5127e0ed85cf03861b640f483d3093e34e442d88010f0a179c5488a8f17120dd41b8847b09021aec1d7855f081e1c12400c629000e18de0c78193032a09d431b47858bce312a24fc1db038a177c2f3849f18a1173e2f387850b9e1fee62087af815a2ec22e7c00f0b9e1c6c3d745cf801e076c31481c503860af40f487fb0b9d1ebe625800f0f5d1fee0c9867904ea184a3e7cbd101562ed23d7c801166234fc0578bd08f0b177c0ed8c71001e207c24683a707151c1634585c48d771e141bd41eb8f5e1c1435d81eb17e62fa43e687cf0fb70a145d047cf8f9e0de412547cf8f9e061a3d7c7050d7607ac5f98be717d21f6c3d747ef83be1fea3edc38f0bce0dc45f183d304fa0efc0c383790f9f07a441a47af86fa12445d046bb83d61c1435d83db0f9a103c3d787ee8df30f6c37c46bb83d61c145f386bb0f5f00345a8887717411aee5f986bb077e103c1c4838d071e0e942468bef0f5e18a42ef8bf48d770f4c35d83e116420f4c5f785df17ea18a43ed858b0b1a15ac2fa838f0f9d1f6e0e181f10ed732cc5a8470583d62f7237cc7cd081e1fba0f5c64103b607ac276c3db078216542c9836506d205cc0b784ed060617cc38244a386ca1f6c1df42d5969602945a141eb83d6076c00481c305aa128c0f886f91156001426946f9800a2dda251cc1311562ffa16ac58510ae301c0028b55107a2e9210dc0ad17f907ae10d81eb05a90e7e15c863a83d715840ed81c5038633f40f483170ed631842698bff154231640f586d90df20f7c1eb8b2b197a103c1e1837f06f6128c289839f106e1c7a3b5c1db038a070c18b81e91156304c0f881eb16ee) (ReplayFast.packedGroup 6 0x22ac1e1401d8212336c27a801d064204241c7815f01e233842ad8549021601dc0048d3b088d057e0de84c7031a0424190838f01e32b64085840f077e0f4c302830480ef1ab4353835b069210fc10885be803b0c841c7801d0ab6003c1c48549195a229a00ec01d071e0c8400783890d5a1a9c2ad854901e2009c03b809d0b7e111a03bc35b0ab601dc05140f1803a0e3c2b18321001e15bc1c481bd098e04242ad802700fe057c41a86bc803b0e3c190800f0ade0e2408486210322202400e81e9040a03c40afc5e50bce178437840f199b606f42638563095e04242ad85510d7a03c43658d331a3210240af84f1948a13c451a81df133913c60ed81e11345057e03985170d5a1aa434e88910ef61f0443d84f102be115c18480471a211b2e1a8835b19b61aa43538357069219645808a490d8a2a2235ec35106b6336c35686a90d4e0d5c1a482ed0cb22c045248a8902a6076c43842058ab615246568205088d18861c78321001e1882190c3210bc6199a35cc1f7115d1a7e65b89da8ccf0424576432182122bb435686a70bbe16443338ad7064233a42de868987a61e1a333c62915d116464498ac0872f0e3c1b888668643156c2a484430ac601cc0de8517095e042435686a90d3a264456b8ac3160a33441cb895b09e216c439283210eae1a120dec10919b606f427acb0119b6177c2f184d595fa18a457f41bd871e0a841e983710379113e1ed81c307861b2c1118aaa837b04240de830595b20f6c55841bd860a0f6c2ef85e3037a2ab2182c5df0bc62b540dec6291319042e0048388821306f403981090c86042c150c3c11595056e006838882970a8450f410b91ce04242c681bd00e6190c32085510a921384356888a8213239c0de80730c820e3c35686ab0d521a9c34e85510a920d441a484f5130212bc2708979091e145c37b891901e2163c2c883d3089e13bc1b886670c0e056c3f6810b021220cc0a586250bca0bbc34f81cc82b7056c182804b1a21052e34e855b0aae15240ac83230e4a1c043ab86e10d12052c2d18063088e126426a872f11aa22fa333c6ad0d52152403986ab1302155c4c68609093625ba2b3c6430c8a336c35686a70cce103c46281c70d722be20decacb071e159c2b181bd0d7a239c2b185c90b12197444a86430e6219041a8834911fa19042a8854909c223aa44ac6410aa215241a883490e62178417784e111c51cc654288c116051af647385c90cba161c04986bd112a2c14479890314ce1cc40c24903801e064c1c58275091a1852479c0930ab615240f488d50712111c0c1820514cd22563c38d408d7b225435e8cad03d2177448148958bba2c0a308c67b0c21221e47986d090b3103c4798886837b2b2c2b1838f0ac2336c35586a90ab615441ad835710b2225447385c90b162504201837308da2b9c48085f514f62ba465681bd0bf605f2481c18314d1240635686a7077e0f04207848f19e2170a44ac6a90d562252460c8c10d971ab435381c30d960f0a47ec5e105dd23e616681c691ef066c0c14859871e1aac35484f50ace158c42c48f391aa0e22478c55b0a92110c6c2844491db09640b8485183b234e2421ca6f015a27ea37ac19b02dd159617586fe883f159420f848f0de9159635686ab0d5221442478643123224742b2884290a31aa437688eb0aca2144322884091d71aac354897d0c8a244a471c6ab0d4e25fc247891e91c3123c35486a711e6190c47848df95e20e5455f48dd8d5a1a9c1ad83490426084421c85bc91b718a430848d98d5a1a9c21885bc91ab0d6c1a4800d001e0862469c3d306c923460fc8182919b00241c548cb80660732462c1c704460f0a381cd530e051b4644386ad0d561a9c36848c1891e0712453c927088d228e01e82eb03a1227e44f86ad0d4e228c45346218716188446048c395d619ec57648a38b4a228a460c5570a92126a45ec03702a122ee3848cea9173107420b89cc8e0f33ac38348b783ee07cc4e347078e0e19b456248b5801632ca138c6ad0d4e09c2458c1f3038522b616881c68f8707643e148ab898e0af432c489b87a60efa449c6291585221e11186ad0d561a9c45e85a51185219e5668ab3072a2a7a138c88704e2219a443c2230d5a1a9c44185a7110d215e01a83f70799214e003818e907307640b74837872a0dea41ac2311a7e028a412c001014608d4015481f8466175a404c00f032520062e485928f2318a42b6476b871e15fa396c1f30bd91c6e44d856a8c6f07cc0c1462d83e217b20d4c37508da17e204fc1a9013e07ac31685ed182518b60f5856f834e05e20d4c09f035217b40f541a983d6358c0d44363962a11cc59b41a98352027c0f58363032a070c0d38c0f17fe0f6c3e6840f0ade112c603456f8bbe0e3460a848d0add0d8e0bc81ea835307ac04f862d0e36071c3f7836302f2173c0d488348c5b027c31681df038e18dc1b181eb02f2177c0d38179032a303c60a88930c520efc41c83790ae10d8e1b18bcd0596179c620463783d605e42ef81a70c6d1b964d989af06bd1b665138a2306bd18de449876a8c5b027c0e1462b8c5215c22f6ccbb02f115be31488388a23118c69342bf87a61812149c1650aa6058c2ac8485019103be26080ee813f07ac149809f0a2207a415f8c1317720a142b74515815a2ee2288c1e90a2214540f885e703d6))) (q (q (ReplayFast.packedGroup 6 0x20c2a4809f0102139c049870f0d5a2b2c66d86a90d4e062c20785c303422be45838a83033a1bb448a85870781062e5658083013e020402e8cdb077e0f0c6598226804716fc01140f18d5a1a9c05cc40f0b79020e041809f80fe024c565855b0a9211146a0809f017203c437488bb139103c6049817f06b60d241088cdb0d5a1aa40788ceb116609c455e40b9959622e438489da813f024c2ad8549088a01dc5658d810315020e6708081806e0174001407f8126156c2a4835b06ae0d441a4807f088611140408d85013e2932040c08104561aac35682050afa06545368d7302de292a040c55b0a9201fc22284430c82361435686ab040a15ec2be855b0a9201fc222809300ba2b2c66d835b06ae0d441a48a4d004232cc0018081010600dc05c409f9596336c53285a300ba178c04f8a6a845708142ad854900fe1114049805d19b60d6c1ab8351069208ac5268cb304b508ae0498cdb1ae632cc278420580fe01dc4788a628267336c577805d15960f841cb407f80ee01fc0998a6283172bc466d8aef14fa0d6c1a489d7042e07dc2554133831604cc66d807715de2b2c35686a9110a220c2c383be831701dc55d8acb0d5a1a9c6c084190b8608344eb413380ee024c53e856f040901fe3958a5519b629941a4835b01262b2c03f8211138e1acc20c86e3095501fe3958acb19b6299403f83e1133e0174659407f8e56295456583bf082e091a02ecacb19b61ab4355835b06ae0d441a48001045604cc004809300ee1ba45408a4d14fa002c2be83070daa27240c584190d66017403f42479a82299a099cacb19b61ab435586a70ab615440bf84f50afa15ec27d800d002e0e0c1c286d51b26100c23b85c30266277c57f8b05131a07e420e88a882670d5c1a4817f08ee0a5435686a70b8615240aa860b0266091c50689db050a12bc38644fb8d5a1aac27a857d032a05fc115809313f632e43c58a8689eb08ac004809300ee29f2257c86b0d56107439d86091a822c12255c6ad0d5222cc138c3bf0b0e22ba115ccdb0ab61524115800504e2003c03b8445095605e46b9818b13ae2bbc359870915e207dc37e427184e212ae11586ad0d56002403b8a99040903c60df88b701e109c60048179037e00141ad834904222b2c66d80770d6606e44eb8aef1576008c43288448457001400481bf0ab615242228d410ab61524222807700022b2c66d835b069209c410b89db15e21c2436a822b00bb226c02e44778d561a9c1ab83491a621892238c91501ea1fa2227c03d0231107e1ad835706a20d2420f83e113520f6c20fccdb15520f744db42718ab615241ad8349088e085c13844158d561aa44a0858910f90eee1ee83be872f32cc4da43219a261c72182c00f03210a96018827f8252017a102ccdb08ee2bba0f3c1e910a506f63218814831b01040e7413b80820742084c6bf113d021e01a83f1079901fe66d855b0aa2102411586fd00fe26e40fb89a280ff0f840ef813b150501de03b80870ab6152403f83d31a821b04222407f810e1ab435385bd0f0e01fa03bc0870212239c03f80931a82103c1df86ad0d4e0f844d1818d137a16fc0f48076831b0f844d18cdb118221242784087810e239c03f8cdb0ab615442a48443031a10240de81e707c226b20dec093037a105c102813a837b336c35586a90d3a26e41528a83131e0efc0ef87ab0822105443f81bd10f906362ad8549088601fc473801d031906f632e86650c5218bc3df8682831b024c66d86ad06b60d240de818d0dd21cf455f8cb7139a085c20e86b8831b08140c6837a840b1ab435485c9082e256c2c6888283cf336c35686a90dd21cf455f893d126a197411185af1a8906f60de8abf077e107465b89cc837b22641df818d88321a7a043c07f010e063403f80870212239c1e983e113762b042e786c113b9063656086ad0d4e0efc20784170b7a2c0a084c07f11ce00742ad855119b6100c2ab85610776024c08483db031a29cc35486a7089e131c0e282bd091e1964182418d8d5a1aa40c64109821221d2043ccdb15be021c390418d8b16163449641098d5a1aa449185891249021e03f80930d5a1a9c1a883490bba177c2f082ef010e16f42df840f03d20f0c0e3848f15d9021e2a8854909c2158466d855b088612ac04385c9082e142457640878a92155c24b871909f62c1a03fc01d00fe103c0438ad719b62b4435686a70b7a2b4c2e4856b00e618a433d8ad50bbe2b62043c07f081e024c66d8ad1003a1ab435385510a920d441a485e30bca16f456c82ef09c22b4c44b841e80ff00741bd8ab2803b1ab4353855b0a920e3c0848667003a16fc2de81e9081e11146c2807f010e06343a58a58831b01dc390401d8212024c1ad8349003a156c2a48443031a1b4410982170016336c33385610aa206f42d58396837b1b440f4809319b61ab435586a9037a11c420b85c90dd226042d7858d038506f636881e919b61ab435589590b9201dc540418d8212199c049838f0ac2336c46f8af915a62a0c555837107a6178c58283bf013e1c2400289da82bf003c1c5410982122bb41c786ad0d4e155c2a4815f0b7e178c0c68d3d03cd06360af85e30bce239c00e8357069232b4148827f0d5a1aac35488e911ca1624434415f95ce00741c7855b0a92221c223800d1a763382078c6e313b501de35486a7038e) (ReplayFast.packedGroup 6 0x1284226882b0b6a208232fc5a302ce058c3b484a1089a1f942da87e08c5f154c1a786410cea05840b186210fd2197c33185dd15f5188607a84fd105d182e0b0816302ca1e8407a879a86431a8c15384b3064218d2304c5a302ce05840ab816302ca20343c489150fa61e9c48986a109fa0a9c25986350e821d0c6b284a1122216d447f851f089a1c922e4c55d06b215d469345ab82c2058c1698553069e190433a85af0b560584406816301e61f4a2d7c16102c6192432281528b5705840b186430297052c40945a7814e2e0a2d2c523093116461ca837c8b1b177c34b458b8982121223fc47908fe01ca2c3c3ef079d15e61e7845b07a1039e2ce80e70b3d15b61d388cc89570b9c25540cf88da033a2b3c2e703190e8e1d183728ac7085c29283ce8abf07840b7455b82ce058400684330119155e32e85948a0b340c4ae446981760d9a06bc1110a0a035a015c3ad021500960158025096e11a403944a1845a1164083449d8942151424e45518a6a05522a4c5430a9e111a29fc03b08660f3229ec00b0fe1145e21c83cc8a13142428b841d084230fa28bcc470832310a287c203004514265b18b5b082e2d72233c1cd039e079c23344fb866a0cac09d44f5808210540be8179039e0c2c23b43318a620cc434b42338b7a17141198d2689e30e0c37d84d587120e34090c523024112be1ee836488cf05e420a846702f912ae01e81ce892f1c0c334448f83d20732237c001039e07340bc817d082a0c2c23744678616119a23bc18d039a11be1938467845e008a22ac50f01ad110e28580d6883f06d40bd441582f20ac40be440b801e0e22203c4670bb10e76005820d03250e5e2838072870b003c1c6438380820f321afc45b088d0d6e205854f080d0d5e0c7800103990d4610381cc869306bc4294121896e0482183c3ed074601ca17bc04103990bd62998154857310741e142a186520552148c4d10ca109ce2398366834f059c0b28007034d09c60b0816305ce04420d3c1a70049096e0b1816513d1039e189859701ce0dd2125c59b0b3a0c4c123c50d0ce508ae23185d8844f0ae42bc412589fa354c6808d0f0cd6049416881e4844714b411140918122023c297832f1179088e19886230d2d085e1f783cc8427177c33b420587fe0dc20f3c033039a0c9c0e741a18ba61702099c401025b174c2ce4015802a04b2090c0150241024e00a8d1e80e700542af4023802a0d7a00bc2f506820bda00ac0150126005c03981a10d5a1aa43538a91004616fc0f481c7057a0b2c32c84df144d008e00a8133157215242ab80730bc6125c2ef8ae919b62b7c575820515b618a435686ab06ae0d2457380230ada15ac4b68195071e0de429f8d2103ce0a42099c017002a024c2ef8ae919b62b7c0d085e315d6081456d862902662b9c011856b071e042c42c84331a4207dc4ea42058d561ab42be81950126068466d801515be177c57480730bc62bac5488205148235cc530853d030908160ed877c8343210c039c5e7002b005c03981a10126005c35686a700e616fc46e872b040a2bb416688e7002e024c35686a700e616fc46e81e9002a070c0ed856f146d00562f08ae9002e01cc46c85e50bc2239c5768205091e0af435686a70b7e07a46a086ab0d52197400a8adb042616444c088eb0386162c1e28414842701cc2f28d41081e1b341bf42058d5a1a9c03985bf03d2071c00b807303432364390418b87a6103c1e6407380e62bb466d8093002e1ab4354835b06a20d2453d8adf15ce062c2ee85e515d20bbc548865d059a1bac48c84c70b4e1694011846f114a2b6c10b84330f0101ce00a807315da336c04986a706a20d2453d8adf0b12197457485e105de2a4416688728047336c0118ade8127005c049819d80821c9a0c5c8c315cd054e238882e829703dc3ec413391b2005a084c40f06f503c61f8878c802f005c50340b98a420c8c697409f8fba207407a88f481071ec43fc80fd0fe9020603383be80ff0bac0e7405d9af61b6a00bc0ad002e337c57640238b922b9a00ec5711096185200bc01d0046005c5528acb003a1ab4355857b071e092c473401d80fe007453d805d00a901fe565807f19b60d6c1ab835106922b7c66786e480ff336c2ad855108122b2c35686a906b60d5c1a8834915b62b7c37283e10f56190c49e85c9077e03c4573401d95b601fc0df801d0c82008c041809f01020e9c470409f99b6156c2a884090c0a008a041c07f1596336c35686a90ab615442018083083e1eac321887f127a0efc2d289010739020e2ad855119b6100c0df807f098e123c56584d10c82017404084551a7e052c515408180ba020203fc6410aa21524270807f054102061a883491a7e0bca03fccdb11f601fc56d8acb19b6020415e82cd11d62a542f085e509a902062b3864e80ff2b2c02e835b06ae0d441a483e10dca01dc1ad835706a20d241688d3f0db101de0e2858d0c9d008e35686a7012601dc03f817f010229f404181e90045020e03b808301022bdc049807f02fe2b2c2ad854906b60d2404f844304263604336409f959601dc049808114fa020c57b809f02662402040c07f02fe024c35686a706b60d2404082130172062a040c5510106152404f808109ce01fc049870f0ab605fc565819d0b46110c08481530bca1c1c2d182231a8a09cc668419d8aa2)) (q (ReplayFast.packedGroup 6 0x182c0ab8163069e154c04b85390a76129c25684b30962209c411813f102e052c22b82d30c060b0c32085af0bfa19ca04bc161017603cc07a860b003e16140b1809705320a9c14f8807027e1ffc19c82d3013e050431085af018a1d3c3a387530172146c413861f02860cec0a240b982ce058405d80f301ea1dd40ab872508b21a140a286070285027e2ac834f0aa6036c2ff85e30ce5025e0b38161017603cc07a877505fa182c0ab86c70c06348c19f87111aca1d446808ca9050e027c081809701721b5c08f80e8817302ec07980f502c21fcc40b81670eea0bf400f85850aba0d6429b81250b9a05142bb85d9017a050433580b90b6a16dc0a38820817b059c0b080bb01e603d43ba860b003e16140b185970106207402280bd08d20f92092c06302c202ec07980f50a96058c2ae83470b46108c41084490702209c28d832105a5025e0ab80f305fa348c04f86c71af6059c0b080bb01ea1dd40b18097008a020a04fc16702c202ec07980f50eea0bf400f858502c6114c22c809f028a165c0a08083008a0492079c0bb02c203cc406414582c2058c3f280f51055050e2ac83550c7a059c0b285750ae600b209fc0bb027e244a0a0c0bb02c2058c0a9413f82c2058c18c413d806a0f3a00ec629003904de0ec8172823b174c2df40ff8bca18ea07bc67b0c2d039601a83f7079d02ee0b08163022a02ea00fc16102c6045400f80bb868e0d3c1aa83590db102e605c86470c8a20c205cc1bd1019007e05c8105003d02e600f816102c602e407d87b28173040400fc16102c603fc406801f122202e4191831f05a60b3c45040b982c603fc3e98161101a15741ac801f1222175c05d8471061213f42d181650f4e02e448984b3054e04dc0b3878901ee055c07282d30a421a1c3ab87590e4a180c226821f11fe16e445040e58aba0d642eb81670f1205844068157059e16d445088ff043e147c22686d681770d3c2a980ba803f059407f87a70172244c09b81630fa6059c3c48161101a055c1a78553003e11c405dc2130ce9007e11684b3054e0c2400f8145028604fc19f81fb19520b2200fc30909fa116411684b3054e1b5c2a08141027a1adc358811d003d02e609b80ff02ca1e9c0b187d302ce1e240b0880d01ee15641aa8157069e154c07280bb05460a6414f8841119e231c2e4833912220b4c22c8521045219dc31d822708e2181c47784fd096202e2114c1650f4e058c3e98161101a055c2f586010bfe241c23884f7095a125a09bc0ff02c2203407b8163069e154c3508993042611c205dc0ff067a039411481650f4e058c3e981670f12058440680f70ab20d540ab834f0aa60cfc6918ca9050e354c47780bb108204dc48385050cee18fc238857309fa0314488858910dd02ee07f833d01ca08a40b3878901ee172405d845912210cf60b0880d02c60c8c18e82d30672233a072c16301fe1f4c0b0880d069e154c1808309118e0cf423840bb82ca1e9c0b187d302ce1e240b0880d0ab2055c19f8d231952354c14388ef044e141448384f7095a02ec36b813f01c90a1e65481fb09620a1a282c5eb0bfa11c427e86688453059c3c48229045a21042e4891088af15640b082a3053e1fcc3ff8601044d0b0e2ac835502c21d643a886850c0e18ec2f585fd0585052e2ac854b06aa0d1c30d858d0c75040e1518229067e040c0fd814a867b17fc33b433b82c2058c07a833905a6059c3ba845905fa15641aa815701b618f41578621105e19642b085eb161619a43a6874f1aca1c9433f84a0867315642a583470c3a163415743218d36178c34c42cf8aba0d642db85d6858719a4417428788ae03a40a5c11d013503fe07c80fe820708a428280e881ff05840b180fd81fe1eea07bc54b068e19042d586970c3216ac2a9834f0c8219d40b08163050e03dc08180fd0c8e1ef207bc6410a960d1c34b86070d32059c0b1833d0586052c19c80f70eca116422687d50b6a1f420a5c2cf09660a9c2a9834f0c8219d40a586a1099e132c0b3815702c615741ac83210e4a15843a18d270c66198436b833b01ee1d9411687d48677059c0b0876f045a203a161c553069e190433a814b059e152c1a386990b461a5c303833b05850cf60b08163102203dc3eb414b82c2058c0a5433b82ce058c19c80f7063e1d943e384590b6e1f5219cc16702c21dbc22c844d101e16d440542cf82c2058c0b2879501ee1e72161c33b06720cf426784cb02c2055c0b1855d06b212cc19087250ac21d0c39a8d270c6619742e6880f01ee1f52143c6410a960d1c2d586990b461a5c3038553069e19d40b3816102ae15741ac8165050e349c2dd82c3101a1e2448a87a7122624443508309054e12cc1168459059e1adc3698603028204f4164c6b1023a0392161c16702c2055c16182c90c1603d4416882f0eea147441545bb82ce055c0b181650fa61fa43f387690f361f9416182c90a3b1a8415384b3045a116430182cf8e8a1cdc319865d0b990a1e320854b068e16ac34b86070d32154c1a7867502c2058c2b08609059e0b0c164862f050e0c663f380f510590a1e305860702ce055c0b186a3054e12cc31a87390e821d1418c8d650c06197c190866301ea147c28e813f0ed21f843f18287043e16ec31187c48cc7168c0b381610eea128410f882b0b6e1ff232fc5a302ce058432f80f50eea) (ReplayFast.packedGroup 6 0x270c12d82a68103280c0b081650f4603443fb406581160184319854b0aba018c0e381e903e20194222808114ae003c0c781951072069c51c408182c2058c1ee8080811718cc0e3808b03e229741798655807e2322179c1bf069e0d1c1798655003d022e4e9863302ce058401d81c703d2001404546558a96154c272464183b21ca2030c16702c601844d7401b803626ba040c6550c82020432aca0302ce05840b2877101a21d72322ca711342166453b4633857a037600f854b02c2058c2a984e50c661382069ca0302c20594069880301a21e92069ca0302c2059406e80d30f3d006e0b38163003519063da80450fed188e51e825b13d905260b081630c45019e0ed859480cb059c0b0816300ce0524032885f008a1f22032c06500d2206231ec3ef06e118d61d283728c6700fc088462f87c2186e0ef855680cf059c0b0861b00ce18bc025876d00d61dda317c16702c2058c3b1806b0ec1019e0b081630092019c02387b08c3718bc023861a8c5f059c0b1877900961d9a311c0370225188620e861d83ee17ba30dc16102c61f2c03287b689c7152c1a78553068e138a273ca03015a2a3a271c2f309ce007a174c54b0aa6138c17484e08c03016c01882ed8a96154c30084e305d9186650d80ab13f9182e0558a028197180c2ac81630aa605942f08249019518260f881828c07280c05289ec85db15642a58161069e15741a3801f002a0bb2300c5590a9605841a7855d0aa60d1c2f384e1003e005417945ff88f6120403945fd8a0e12222f5c52b09350abe26182ae86270c4c33945d798d231d42688bcc821b043400142958bae17940c782948b43168456e45d7831e0a3a235c23103990d5e2358356836306c40bc450b8022000a066c0c7019a142c09a45cd969e2dbc2688b7c8aa308242a845c99796319c2688c5a8b772f045fc84d117d5015e3c780568b6f117c2dc881e8b6b2ffc5c28473182916be69284e485f7300c32e8c0083fb068c0fe415181160544047429d85f60a741ae43578472028a0fec1fd06ad16ae27f84b50a4601ca2ccc3dd0781165e19482ee8b1b0bbc1948112888f14ac223439786e60dc425a83968b130fc41b8457d83e207dc609457583c205ca2b9c1f3030d014625a8050825f00cc097428b807e0a2a1f5c03f07d5148601e85208ac7027400280288ab704a408842b3856609ba199c4c7057a04e408c408d8012027401786c3087e0234664852f066515460ff80228a8310c41c643ad875a160225cc02b037a0eb40d7852b09721602167c1af059d119e0f4840f034110ce019846681eb00ec219800d01e90f1601d83c489d713ac287453f8cde167a29dc5d30af514e6337859a8a1f0dec287818287cb0e541f240a18c2a0e3c050453788c608dc2eb452185b6073a28fc3d30b3d147629686948a37174c2bf450f832a1daa282c473108d13f60f88b7689d7171c2d844e9907e341c01144d58a061662259c1f7038d12c6125817c81eb0e2407a838c827f07cc43640f581ea10cc09f853e895b10fc01544678636119a253c38f11a5125e0fc8070891f1b7c38b4477883a31ba238c4df01c90a2e26f83ce812307f4101828a80431b0c21f820d073a14f40488021071111a60f4840f00e10f1607a84688597076c1654121878a102c090838488d314fc219840b027e0e1222bc54502a9114e0848cc8889f077c0e2427188e609c20a8c53302a111361f181e1009d108e0cd8838880309ec5d7407785a201da065c48501950fae26f83d087cb0dec0c5844a8703123c47b433f84f6122a133c09d00b106d60da817784ce05da165c2cb03890cf623d83b506dd0cee2398c8e86670ccc0a84339840e064a19bc48d07090cb61c7840f08150c8e1c7848d02bd032609480c88643141c02f4051800212ec25b80c900a2009a18fc2b50c7d0c6e0b1816700b10c66185818c86132d04183c0a5169104c6200813100bd0bf62078384825f04bc02c414187d60502169c657061e19ca164c4d107810a2e011828b05910b3e0038190859306b40c842c5800e34fa161c33302a90a9e05289be828b0514151cb4701562d3214fc2bd03190a661c7815e850f0af437f427182e20d9c2b485f6845f2d7c114c0ad1691089e103818e844b10c41e884d5079908861688caa843f07cc5ac421389fe141c1e741fb833632e20f2c40f005506f600483ad0715055e0f488f682a70e541b3414b859a1c4a0a3c2cd038905160578b4e828707a42e2414187ea01ca09fc12107a104960558b48823f2d042398b78802b00c400a4107808211da081c3a1060d02ee22d80ba81fb0fbc2b140fb85ce113a07ac03b0ab503ce19b855081d300f4138407f807a01fa06dc191032606940d1850e818b01041e740bd8ba615f205dc45d06e102e6275854309d1027e248837c81370c3c32a8672812f08840834083845e0cb40c48210803f02ec00f8105003e02ec07d80bb003e05840b181010f65007e0b1801f0fa602ec0b080fc803f02ec07980f5013e02f404b816102c60c6c16983170ffa0b140b3877505fa007c2c280b9028a020c22c804503ca1bbc0fd809a8173152c1a380b8817b059c0b080bb01e603d43ba801f02c61a943508145105e165c40e8061008e262205cc5b70641027e0b38161017603cc07a877502c60894041409782c202ec07980f505fa))))) (q (q (q (ReplayFast.packedGroup 6 0xbc41c440bb817613e2281c00d1a95039e073817c8043002c010443f85ae072a169c2d7039d056e21f815a83fb140c169410383fa040a10ac65906e1079e10a823103ce086233fc0ab175919de0558b468c8f191c0ec81db1625009e295852d0b8900960128026846b076445840a3892601ca012c0730976028c11a80248ceb10e41f5466f974a305c2488c068cdb02ac5e3466b8a02148c039466981562f52333c0ad188119960538b9e8c3b02ac5ec42d988421872095c3b506e61304013411182560b640884647961e077c5a9421787de26ac31e40fd87de085c07e86468cc700ec00680da8cc30f84400465f9ac608ca323c37506e2117408341518a8e191a04ec005005e02740a8465982f20c6c2ce4657801e063a324c1291a3110be13e8184884b10bc2128107098a026c1ba438b874a0e2a08dc6490b65033e02783690236033a328c3cb079a00fc2724647886a08ca214cbb3015a3112139c3e700e503661ca82728093012401d80d90852085a1a5c129018d0bbe1a1834b04be0bba322c42106fd0e2e1c5838902c20bc22f5c38b0bd60e22044c53301120b0a319c3e7020d06ae21d81aa865f0c9419781108c4705f4135c26b004518661ed88448c1700bc44e4603814e2e1a300c0ab175d17fe0558ba6896b029c0558b7e805306bc01442f18a56048203ac1bd111e181401584b50a0e14ac0b080728053214c00383b70f1a00a423288c900ea014c17845d187fe1e322d5c341069a08422bec41906f515de42e839b074a14ac262455d81ca215c29283f70c7a02ec1ba84bd1a4a01ca2a8c1d9038513d6056849909ea359c5a444f5815a15445d084f5176212642ae840f08322ecc01f8d5d07d623245df8ba509ce03445d3455d80c602b42a88ba109ea2ec424c837b071e0e545d7837107a6152c5d383bf176600fc2c482a70aba2c5c0ef8bb68abb02b446488551749156601e8415882a006c0e64551893202b42a88ba709e22e942a9c03d1191154605684f5176202a45bf84990ba2076c0ec8bb7162e0a941e983ff08962eba28bc3ef175d13d60568243174a145c05684f5174e12642a5c03d0a7f034400144f5815a090c5d284f50a2f13c45d044f5815a090c5d284990c5a078c5a444f1833611be237818489d32d245df84e7859a33ba121c0ad09d220240f484f1174e139c12181c689e3003c6a3849889d302b4007849904ea139c6a38ba689cf02b400784991a7e2c5c27380ad093234fc58b8241026e15bc5d044e7815a07140ec82451742093c0be44e3815a2e7a262c37106e6116c0834499815a11fe0578b9e88df08fc0b8446b87c60da222cc1130542045a0a3c1d9028d10ae1a6835304dd062e1bd818b06c9101e0568bb2875f34145b44397815202b45bf435980020fc41e7435587c2155a155c2370556008a1a7c30b064a1bca048c00701210bc611880a2802f0bc400b832703990cd619a8696861f0c3c01141a789421abc0d34347802e0bc419388ca863708dc2bb8406861b0ecc1b941158222045401f84e08577131415d863a834f11640d342f396aa15f45fd42ed807a0d42174c5d30b790a9e10b8587011618f2149c1df0f5a0a2e32381c4845b00041e6808b079d050e32881c70cf2050a112c4c308ba01ca0d6c10706e506ae2158072834f08b404c416783b2216a0b2c113061a0bba0b1c1ab035a008a0b0c45b02930ebc1b840cd86960ac4066414197b60b345e3401b80361542090c01b072d041e00d85fe8207006c27440e980360482048c01b0121037600d814081b7006c11240d9803611fa06ac01b01b5009600d802481a7006c08340d1803611ba065c01b09e9026e00d81028127006c278408b8036024a040c01b1a6901ce00d80728047006c0114061803601941cd8cf900020182032c3a107ce0dc2030c5ab07a1012601d80fc808f11ac051401b82c6059c0458d1909ce280c052808b003600f44d7816302ca180c3118a790c82031a00dc9af008e022c00d8a0302c2058c0b280a50226044427382e70c060ba431180c707de01243944047935e01842ac854b02ce05840b1849900ca026c040881b0f72011c3b9409b82ce05840b18165029101960b38165013601943af816302ca1e6402387a881370344501408181aa280a032c0df1405018600d816702ca1d22025c4170db901260ec81e114fd006e00d816102c6022c01f84e71a86032c06e40458136166a00dc5530aba006c202831b02c600cc0b38d1905d9006e00d8aa2803f065441c401b8036007c145808a803f0184501801f0092034402240498c06006c1ee83e3159e14fc149401f803e0202022c16302ca1e5c0b381650f4601143ae401f82ce05840b1801f0f6a01143b8401f82ce05840b1804b00921d8200dc60b003e006c00f806509ce034c074899900660c6a069c16702c618044d0401f803e022e3058a22803f139c03281a701d229dc04583dd003e131c03281a709ce03a40218644803f03a4501835502c60d3c1ac834702ca007c05280d301b2279a0d3c06509ce069c0748a7884b700ec28b41a780ca152c2a9860b142a139406241498f3e1d6c02387928117139c0328a7101d21862040c16702c2058c3fb87b1008e1db2032caa3037e139c030808b09c601940408d67139d02060df84e307ba02040d38149098e16620d3c1d91406) (q (ReplayFast.packedGroup 6 0x7e13e8860803b138c141801d003e2f3c5e68bd9169e10643188b9e803f050438a853b003d0a0e2f28bc681bf0c3c2e9859a803f2f6400e8bcf02822f045e28bcd173e1244440872317aa2d3c0058cb30a7a007c58d401d817614ec0a08bcf05162f645e0866317a22f6c5e5801d179a0e54141401d87d2003c5e5801d178a128c1ee8055163500765e58bd1173e003c3e184a316360f541ec801d19822d3a00ec00f144a28842f08bd7003a1ad4191848d01be06541c284690cad0a0e04f8b9e823707dc25982b9083a046a13cc2750d69007613a80e1050609e43f5801d11b6075c0e983990cf90a2e0a08bcf1782198c3768bd917962f345ed83ab17a60f6c1458845178a1c545a743ab979a1b445ea8b9f092218c404f840f071e0eaa376c4b902811ba600786f88dc3071c15e8171049e09321d6c1af07591b464408b9e8d9709d407b4695857a1baa2fac00d071505060a0853b8bca0fa20a0cbc302822f621cfc2bd049909161b9853b0a3611ec1cf414197820504331869507d22f3c5ed80750bc22f5c5e6824517a619741db888f0f1a11b41e985f50b1e189c2e3857a86bb02c41ae428b85160f0205dc0090175190e2f38bc6828305045e5428b83b60a2a198c1a10662047230bc3dd094505060a08bd8894f105c1bcc1f3038e046c1e1414182822f0a1adc51b094e04b20a0c1410cc62f3c1ad827517822f6c37086e9179a06140ca86cb17a60f6c4228365169e0e3c2b18b1b07760f040f083790b2a190c30b46cb830e07a436888cb17aa194458d435b8d9605045e786e9179a1bb45e983db108a2d3c5e68b9f093a1244142863110da235c20781e919920d6a376cbcd048b2e7c142888104891ba65cf886d03d2232c015840f07762c6a372c3dd0dc711cc1b4414182821b2c5e146e189162f42365cbc10d2b2f440cd8cb9173d1a261ee844a82832f3c331814117861a2413a8bc50ae609163688bd482832f0c5e781410d960914344c695178109165ed8bc5179a09145ea85d30da209f45e386890dbf071c15e824b04991b460c381850d9b07a40ca811d017a19e431386128d1307a434446cb978a1b2c4308b4f001a128c1ee8cb316351b2e1428b9e8d2b2f6c5e28bd30cd70f6c0ed870b05170a2c2ca424583e6105c2f74141978219ac2f08bc5178e05040e2824502d60612335c27d050a17845ce46638bce0fa22eac3d30259160e5a68cb716310cde0ca838f0a350c1632b830503d209d42f780f7081e0cda157c51b055e02f2093c1950cae0c140f48275024d14fe01c853e8353155c32e83d303511436347811c880b143420243b9877217542c143ab8a760ba431387328357002403981ab07560e221d8c3b50761194620b83ba82cb059408c445d8a621a52109c45d0425176e2688bc68b83076442a44278bb60dc21fec34d04310f2e1e5842707f9087e2d182f303f2087a244c5430a8a12222a0c38301160312291cb7d0cba2de228bcc7505a22f3225bc5e518e512562478b3303b22fc2247c1df04662c821d0c54f0aaa12241d083728147125405143b1876201ca139c3ed04e510c6247812280cb00fc26b83d080c310c403283d100020e241c783cb07a60d9403040658862019400083890a82148c25b8517093514b60538b9a8a2f019401f85e509cb0fa4249c0af08c302ac5d543e989c62f1a1c3c0ad162d08ce0f081db1649086e619865d185d04865db80ad1899042e0558bc281d3086c5d240db8a4e054204dc0a51721019600480da80c310c403083cb0da20f3400085410a46194427f80e906ea2eba030c0e90862042c0328541070e00042308baf07a2018404d85270465019608580e908622ebc0328061092608cc29681208217145c074c0e900121502074c0e90dbe0fbc21883e9021619ac1e8803f0d99042e21884b702150fce1f983e900e50d161a2823281d310c436f80e907a2000401f83890a821b2c249c061013614b40a840e98dbe1b44218850109ca136c074806500c2026c0398233070e124c1a2c3350d2e17041a2851081d31b7c074866316d22ffc3708c210dc621dc63246e3815a179461b46e189ca063417380ad186d139636f85010da21394293815100c21b2a36fc431079a00fc365843107961b441e680010a82148c01f85ae8db702ac5e946d9896a2e02332c0a50cc91b560528bbc8da702bc60e433b97260cec62f46d188620fac36346cd975e1b2e0558bca8d8f12642f386b88d7f02b45d246bd974e02b460e46598cb22e9a35cc66d17551ade60e80af178901861d2806106e518e6116837080c310c403041a78c7206ec05e41a5834e164a0d1c1a3034a008a359c5fd18a91ac60528bbe8bfb02b45df458797b6085e0558bbe809300ec1f782170b0e0dd4692804909110c8e31583230d6912f61b985fd06e1084e10984bd00e51abe0558b1682db076c0b646ad8922164233ec67d0dad1aae06f80708d53066c304422384460cc41c646a783d21542187c327061d1a260d0868902591a9602086a1841607322adc0310ab51a7e0558bc08d3b179c34dcbe30d3302b45d04579884218c21e7c579079e0fcc039468787e2096a1fec43500e50dbe1fe836e8d0b07e469045378b0214dc2bd4683814a2e1a32cc0ab178910261ad84091a4e141c44744f9962207645a842f1801e02ee2b683a70176) (ReplayFast.packedGroup 6 0x11440e081f50c9a1b5c32d85a08c0703d42f28c8118fe0c140ca88ed07d114b629685a78ee62dfa296c52d09a6007c38e452d8e3203d4269c4791ace361c00e86031b0e359c00e85a70dde134c29e8195196e029c41c8b1489a714b402584d28b4f359c2d346ad9766316c63f86ad18ed064e0528bb28323064c0c881e9032a1b821ccc39917a913d65dc80ad189d11e65d880a51719028624880a1013d103627a8b2880cb019420683cc86db11e41b647759896112c61b4773814a02b45c44771800e33323b7c13f17d11db600f8bea8ed72f7c58f81df17d904fe09f8bf28ed307a40e4413f8d3604fc2f38bf9174202ac5e085e517ee07240f485ef10da10845ee805716a11176248845c8ecf12fc29b47658a9a1514270434d80fe126210cc04106820d3410c81cc853f0a7c375427387061bec26d82728ec732dc5904761964202941528b82827f04fc5f9475f8e0a007209fc13f0d322f8c2f28ba111022fda3aec00b1a7504fe5f5869917c617942f3813f1b0e2f845f98bf90eba2fda09fcbe117e62f745fb813f17411d7616c8b508eb70b84126428388420a0a33ec3f1054907f60fe86fe8b4f169c5e0463997d218e45f541fd87ee03940fe859e8c732f8c5f78bdd0f0a00fc31c83e517cd18e601f875917c202fc1538d5d16a22fc433e8b2107e218e23acc5e503922fdc0f4875790da2e82306cb83014a2e8229dc0950a7501b609c806c8bef18342fb44058ba610140964753883a1b7200fc3bd0476007a353c7c3162d0eb61d68c45065b02ec353832d075a124c0048003178e00f401b8751983a1b1e3168b5e8d4f124c1d6801d186e002469f86618c2e2ca2196c32d075a0bc45fe432d875a2ff461b83ad09262f1c004832d0bd734fc59444f58f8630721d6c407003f007c03a86f8804b0e9c004856d004a0e2200fc4f50e4a0eb42498009000617ac00f861f16362cec01b84e71621007e00f861f8012185a00fc00900062c6c01b8b11003e1b1a2f5c0091a7e12622aacd3f003913d624c86a70d090eb61d686be804b14ac2f58555004912e60ec82fe875b12e437c81bd059e187c1d644b98e4a15bc0048493003a34fc25c832d164112e625c87250ade124c00e80090cc21f0c0048d3f09ea2cc2330c0091a7e1984353c03d0e4d19861968b24812300f404881cc897720e40ca86608123148404840258976153401246618d4e195a2cdc1f1115914760558ba487af0e3c1eb445d850a03da1ebc28519720f5c30a433583420cd4174438d8a3a11741c642918cf60a42123c59d048e166a1fec1df0cc10c9e239846a802f010417b818d064e0ff400b474f814e2f3a202c4050b351d360558bce8e9733c40c7474985ee024c0f4840f0bdd1d1e0fb88f88e8b0a14669427b84f6334a366c4d105a21baa11bc2cd1955085610a81790b3608dc115405380120e9c3028749000611940298824892f107424b467f850a21b43668cb88c5700f439746118cfe2f22196c3dd06470efc1968364831f003c0c9818f04ea06541914299849606542e38790824f18a433d8611024e123414c862a8a83103c36e449587ba0b22204c463081109160718244891f15041b842b7837e1252138c1bf091d096612c8270819b0adc066414182d205023a1c0ab05da00723a0cc1f015a2ea2373c4d105a21b9a39ec0ab17451cee0ec81c48d3b050434e4739815e007239bccb716611cd665b8b248e6733045944731814a2e22397c0ab00390fa62f08c7c828305046b383e88e572e54394c0a517711c960568bae8e432e2438ec0a517551c660548c448e2f1c3458a47118d422e1a387c0a517611c360528b168e132e346608b148e0f2e2c380c0a5175d1a860528ba689bb2ecc0528b8e87d310b41f4801c85d7174463c414185d6050435084dc8df302b427a8bb48d43007c35044dd828210b41f484dd00391a862f18653815a2ef226ec07f0d090bae1148140823302b45da40d781ae04620f5c2eb11461d542ad84dd058505062f38b5f0bce050421683e9003a01fc62586a91839050621683e9003a01fc0a085e70d42194c5ab8b6103d61be2329c1410bce313409e8c1c875710642e981f10a1d050621683e9003a1a842f381410ba60eac207859b0ca60ba21d5c5d5077d05061d585e3189e01fc60e814118a50eae627870118820eac381c0310e4d1c0603f8c1c8107020c15746a1885a1a8237ecc6b0176317237cc5e316c91bde0558b3e8de701d41db80e318e11bc60cd862a820307c4038810107851bbe0538b8e8ddb10840fc84ea8da302bc62246a18bce3112216c6a1085a2132350c42d0d31190e595823518c111c6596823518dd10b605f86a107d210b411483e90d42190c238842d0da202b409e8bb68da315943424643893210b621686d103e2190c23885e70d8a3132368c6430bce159460e46c78bc62ce22e0cb5f0b822ca2350c6c700fe179c35e86a1045202b42e08b168d43179c35e8bab16be07c42f1886d18a51a160568ba68cfb077c42a4663881e215c62f453b83d2023a271c4210d0912ce5b984231621079e0f381cc827b07c4362408b87e2021c09e808b06e1012601d80fd009111a659a842318590fa62f3849287ab002466643ab846a2ca21ccc0ab17710c3e0558bb0851700e4350428383f217ba0a0c1f3082e15cc2d9860f1111))) (q (ReplayFast.packedGroup 6 0x1c3f5827516921b3c248809f0ad21852144c0910bca046c048843f080a001c24d80ab003a34fc11987eb051a0a240b781c3032a07a414a443f82361dc421f8ba709a62c5a21fc0071aba1dc4055865909a62c6a08dc091000e351c08d8217087e2ddc5be8b4f009635dc5b7443f842e001c6a3852d087e007224dcc31107a309a21fc0ab17660ea45df437b8bca2dea1a2c1f708421aac3224163803a02ac0b14339824a0072113c4910af21c8c63d4163977e2ee40258bb28237001c19c8227040e0a3421f816281b70f441e680db07ce0d12012c02516da00941788b68804b046c012800706f50e861ff82a486f72ec41bd8c2301562f3469f87c316590dee176833181562f32155c3ef0259009604885e50049020e0418330804b046c03082ab042e003c0128c2109762cac2668bae804b126c012837b00c2003c1d084bb162e34fc00e838585a20e121d0c0610741009600780250cb1126e0308bb30743003c055801d004b34fc012437b98662efc030800f097602ac2aa8b3a8557046c007821701221794111c207044e0ce414682230b7e10fc155411b842e046c1bd83a118ea31bc6348c230c42131463943a182360dec10b809118ea31bc634840b096e07062f781c107850dee04885e50236085c1bd8c7518de308c639839b83ee0bfc2f781d903b6103c596885718d90dee08d809106db2ec4055856717990d7e0ec87ea83831da42eb411b812217941bd811b042e02441af855303810d7e007839b074a22341d0852b06be0db424d411b812217941bd82170a82046a0e0cc6718c2316c63286211841046e0e08c7f1862327408d8c968383003c0e08c2d177202ac25d801d097334fc59a41c183822e9c5d9811b177d07060078091097210742bb86210bde30a40f4818f038115de0078c3303ee02ac00e8d3f0aa22cea25ccc27097202ac2aa8b2e8aa7319c6308c5b18ca107415c85ef0ed217222a0c37b042e0244255801d01562ecc284cbb90ea62efa0c4cd49031207221bdc00f042e0dec2628c6718c231943a483050cf630840ca88390d9e07dc2d98663165513162f2809086f7003c0488ccd0453179401242178bce0246048869a824f1344327409181222d7c1148091898a001c048812705da30743e185ea824f131435c4091898a02441bb85410a12085c61b8c4f106e312c1bd81af06920e3c0934541898a1dc44648041189e307425c8b28898b024426280af003a101c20c80a9015a15041df83bb07a610362068b168a83085c392453d835e0d6a296c0411191145620c873e89a7001c3e1412783d2049c2d844c58caa12621a8c04106a1085e2628b5f09a6131400380910a2a0b142a985cf042e306a28ac65509a71ae4262c0290df108ce11982b718550ece1d984c488a3177464e440d854a2dfa202c5cf176509fe1fb827e8753106436e434d87521012159c3d507590246048869a854f032415983c88123024462080910f5d09fe01a827e84a707841f1804c84870104153409184a6003c1a684d30122094c121434d8122094c0078ccd048706fc007840c8123090c12983ad001e018460e8c4f0e92314c5d580ab01222f1a121c25304863152129c22904a60d3412184510e8e17f2276c00f0e910d3600f834d080d11460308514869b114434242438d360d341218c4088ef0f54594434d88ee0ef41a6800f04861f0c59484d39756133669f872e88ef090c6228bab08ee19b2264c03f0e4d0abe0d782af059d090e12187ae888f0f24260834a8743003c2bb888d07360e84223434d869a307403f86b888ef003c6ae4451801e35da205c47716d90d361a68684878b06741d6439d87ba033a1c2c4d10709085e3e18b26824f171c2bf400b8016179c005812701ea07d438a82170bbe0e7400f84bb0e650e766228c7d04a204dc6608b2e871b179c0fa41278e2a002c2f38126841b17945de415f861e2f32093c15f024e30745f1853d032a22d441c8b28824f1a6c0af853d032a049c106825102e1057e00585e302bd08360568bba82bf361c0af8c41188a313c62988811755057e6c3875d0e71049e2ef800a817332dc594409d972e015e0538bd6804330cc61884910b2203dc6148275059d002e005815f0eba02746608021041a015c493801d073a179405c8c33185a309c5928c31024e07062f08c2e824f0b241ee8c21024e15dc61440b98bca0e3405c83c505a2132425d8b3503822ce21e2c4bb16750e7600e86d1003e118210bcc1d003e309a02bc75d041a007405c809d0042002c5fc81f517e62fac2f28057071a2fdc0e08be0841b0f1404ec9270eba361c00e85ff0eba361c00e840b08a2085c106839d0a7a0654146809d10721aba10bc217099a308c616804b184d133610b800b19660b44266873b1659133616884c90e76012c59a44c98e762cba228c00b1966114436984ed094b0b4439d4451815e3152205c75d1b0e1d7a1c2c5410285064636581908637002c69f4253803e101a0fac76d17c505360a684e082bf1c54269815f17062e1c1bb84bb0e11057e35084d300421ca426980210a5a057c30641c189a20b4433d86dd038e103c2d481e9081625ec18d865682bf002c2f286030d621b5433d83050322065413a86cf02de05c407b861303ae074c129848d0d4612941c2815f081e0c6c1e183bf0bde16b426484cd07a6) (q (ReplayFast.packedGroup 6 0x941de8639025a2fd45fc8bf717e204cc20786fb098e0a7a099c631174104b609f804503d22fdc007812c817b10d42e980bd0a36130c11283f309aa0f3a096c75717b9024637d83350a4e0ba2032c183066e062a012c065001e0094048813f17ba2f9c5f58be108320eac41b8bee804b0194012809197ce2fac30c8bf0804b019409f8be717d610641df883707ba2fbc0128b2080cb003c5ee8091001e04fc1bb8065077a18e404582ab012504561f383ed01ef041c186807281272fc45f0827110a902460078bdd027e003c1bb8065077a18e41558bf517f22fc414f84c705ee1bec0f4840f0b6e143a032c5cf17d501160d0811d086a13ec34b402989220f5c04f40258ba61bfc0998044801f024400785e50051003e0038b51000e2e84003869f000e1314012806517d201845f58be7001e34fc044c617164101960038be7000e2e84003813f012201945f082070d3d0196003869f000e01945f5884507a60f743b040658122001c2628bf7092204fc2c88bef0bc20d24157877103d20adc0e14029800e2d4400382f117ee00a45d0800717d220f45f54029800e2e8400380ab0caa2f02012c00716a2001c09f8be9012200a401280650112001c2f38bf317f22fdc3108bea8113001c5f04065801e351a014c00f1aba00960038bc10e0a001e0038b4900ca001c5b78025012200a41bd8491013e22242c8838f01562ddc5b98b4f035e0d24103851b03d22d643628b74805302442f2800716da01945b7809116f600a45bb80f7012500a60038b6d001e01945b78217004a185c5888d3f16de2df400e86e705220a1c5ac4021814a2d02003c0910bca00840038bbc804302442f2809100ca001c01080250052022420c8619192220dc29e8c8a8043085c003802900ca00940488115015600742f28c97025a0d14010412d992e0b9c37f8651167104560448090800f00a40328025025a001c5d984190f9a20dc5db853d1769001e01484910e4604b4014860700ca00941b08115184e027c3568007035e0e3c41d851b18f104560968065022a0242096c029032200a403282268053024401484b7012217940148bbd00520194048812d0bca003c61880ab0f86007469f8b38825b019404880ab021b12ac00e40898bca31fa014c029176202442f0808900ca085c0148bb3021a00940328bbf001e2e9c5dd87c3025a2ed43a5832305a20f4c12c840d003904b63748bb7001e04b2086c00f0c0e088c048408980ca085c0148bb301122e9c5df86211771022604884ab042e01940148bb30a120072014c0890122019410b8029021a04540558bcd000e05c41628b2c82e31f0c6114115840e1cba086cc7518de102c31081c118450226014806501220224055801d01ef178407b800f004a043469f8114825b04b41e984a2822b003c01287c300ca0d8459b834d001e2cc40c7862906460f4c2ce85c70b721c6a086c00f0f861ba469f8b3281ef0bb400780251a7e185c5924089801e00a410b806501121f0c055801d01ee188425c40f79a7e2cea044c00f00ca009404880ab003a12ac0448c2c8053085c032809118d200a43a180ab003a309c00787c31a7e2cba014cc8118f60c140ca80ab02e2007412781890052309a049c0650e5d022620e83bb164a34fc32c402983ee00a2032c09100ca0834048829500cb019404480070ee21a9a044c02500ca022404982cf035e09d4050409389221dc400387c30b222cc2044c08900c22ec40448061015619545e640658122022403283510bca30c2032c08906a22e9c04880250112024c1a8849100ca16441678c2880cb12442f3836104ea02ac5e2803f01ee164430a8c290c4e18c43b881af0772103c03240f78922181c2f080830b2230a2049c0611846081c0af4089811202441bd8089169202240498b6d16ee024401284910bce03da049c08901220094007809316b21f0c6668b1081272ddc0498b6d0bce17945a48b7b092203de5be80f70b2209d41678b728127003c17b80930bca179c0f4840f16f617bc5be4089821a022408a410d821a02240c8c0250122179c5dc8421177e17bc41b81e906922ed2086c089021a04561068090821b02245dc8091011204342f381f705fa02440148bbe821b02245dc80910112179c5d38bbf09da2ec2044c09103220cc404483450219022619885e701120a22086c5e5192d02262f28c3101120b9c0e484db09ae0b0c08a800702190cc61af8345000e0cc21afc35f0af2159c616435f8af219a20c8c091042e064414ac5e5015619545ec4191852a0644637800f066333343e18b348323064417ec39b18e906460fb800f00520bfc0ec80ab167634fc5ed4029801e00a40c84295852a30b42b38668852b1954198800f01562f143a48bda8513179430e411b849e0e7a044c1c901f6022437d4029891a0bf42f7402581220094014811b16d217945d78c65107a316a103c2070391046e0148baf015619545e54029804a02442f2802905122dcc08d8b59000e02445bd85e116f22d2424880ab0d6a2d3c13a835f08790a2604885e50512046c01480070122178421f82950b9e31fc63b8c7d080a027c248838f0d6a081413a835f165d10fe04885e107de357431e859d071e171c21f8bbb177a2ed4314856a887f027c30e42958b9e309a144c09105120dec014828916e6046c5ac8b7503b6) (ReplayFast.packedGroup 6 0x2e9c2d28679063e07ec3128c3081e3019c2f0809f017230cc61780f1046620142ab40f1806a0fc433e800306b216bc29283cc80cf027c03380f1024203c403380b9013e04f408d80bf16e5046e09e81db091605d4389823d017e2d7a078c0670172027c07880bf04e103c605f813d0236066c5b94067817203c4033814b013e313464981471665019e05c809f076e1e3407183d3017e019a0a5c0b9013e052c05f80f116ea08cc42a414b876e1e341e981db0b26046c2e381950afd03fe144809e817302e461580ff017206ac04f8c290336157c39a82908173027c07f82950242076c09e814b0846122c0ba8713047a02e45af414b991a052c625429581fe027c14a8c85033620e43548b33196e2dd214ac1db0bc204f408d819b191a32245b9829506aa1cda14acc8316e20a6c0b6cd67179d048664284f11899046e0c2871304ea046c0b640ff8242027c1db80e3111e11b407f8c2b183a086c61782510bf1048614a80ff02410a5607f83b701c61e341e9809f03b6019c0028d3b003a0b2c14d8c5481ff027c2f080ff052a1e341e98c2b043608cc2ca42958bc203fc0d58cb70523308c61385cf16b103fe14883b70f1a223c061847b090203dc231857f0af606ec07f42918356027c65b878d07a60a44033c13d0a46019a148cc7916ea173c6364289974e30a419f8c1c835706ac00483a70c0a1c9c1e3838883570eb404f85e103560a246158c33184e30bc592823306a90a260d5809f00ea08cc1d3828702b622c4643842316690a1e42a84b28357027c03a81ab050e30a2028c0510e4d0a1e0cd85e5186209ee65c8ba68357330403a809f035609c65ba86a9190906ae660809f0e4e01440ed813d11622dda028c3a70012127c1c4856d08760144083836f035509661648c98844b08941f780e6844b33dc17c8225041610a427a823f882e1aea112c2f90ff5085e3168b6c82930fe40a4420b8ba612c2103c2f9024107d610786930b7d028e6b181f505f2085c0068d3b0d6e062417c8cf7040e085c051800d1a761be410540a3801a028a10bc2170df2307210bc6f90d8d081e17c8207001a34ec2c340a38d86127c05185e8840f1d0437c820683eb358c17c81f5001a34ec37c8610840f18b45b341f5985618b45ba417b813e05864938024810306240d0811d088205841d98080813f009403b809f00922fc204fcbf9004a05ec3b78beb17d22e845f0809f0287359c2dd409f87860f0420783d306e20e3c04f8bf70bca050c1668be282f700940068d3b0ebd024e2f283b7048901de049817b00ed077e3968b6282f733dc0bd80cb19ee05ec10382f90d660be435e81df015a126433e81f5162d077e62882171652077c2ab88b107a6096c627421783ba19f4105cc4f04422f1a103ccf702f62df45ac82f916be07d40578b110cfa2d3a0fac2cd089d05ee0fa8927045e07d45be8b790956098c2e6823f02f507d617c86b304160be435e86b303ea02b4103420b893202f2103cd6716bd07d65d58b4917662eec16680370cba1bac26387ad162e04a43aa817d02260c2c2cb415187c20b2205ecc1d18a231145e382d10bb61baa03bc0bd02a201dc0128bf517f21dbc343825b0d4a2c841e9861b17c1054605e81f500ee009401c8bf517f21dbc5d0820b015a05445f141f5817a00945fc8be117ea2fac32e87ad0ec501de0128503004a03d4012800d1a7600742dd8cb30e7a01dc5ef82d103e901de1e083e100ee2c720fac5850ed607120d4c2f90d79024e0498063004a0be467b85e881270894031802503ea06a40498217107e16140658270812718b40498259040e138c6164207840e309212cc2071869024e2c2862d0352309c04981ad835a0dc41ba8481076106b61f683e7076206b20d4c62d03520962138c1b504e106a62f285dd035109c60d880230866006c34885bf0812109a12cc5cf18e907d6031802503ea096406585e5085109663168207184e091e0308c2c83eb018c0128225048e07d4219883f0bca081c37c8c4f1652333c2ac85da848f018c01285e50c5a1af211fc195044f06143758275073d089603182239ac6009210bc0cb18f6081e42788d08353173c6208c2318e220fc0d441f783d217b20d4c063015e2f3401e841518de102c0fc8cd3083608fc0d441f58bca1aca0f3c11918950776343808a8383002c5ee41b7877a0cb20bbc1b702ed001e0b480068017002c00740338066079a012c02516a102262d58246804b00945f4800f17ba0224216838c811302245f58025001e2f745f4806117e607045f1827b174107065f4806117e617945fb874517410226012800f17ba02241de875f17d20ef43ac81f481132fe40e08be7077a00945f4800f17ba2f840f88009011234fc0eac8ad0039070601280bb17d106be20e83788323018424183a30bc2003c2128273002d063e3b384bc83130fec240837482a307240e885bb0d29009601280bd8d3217845f14091817a0242012c025001e1a745ee41338a8a10d4139412d891e18cc1b940938d1e0542012c699004a17945f14025801e0094096818906ee0ef431c8561027e168c5ee8a3b17ea2fe45fb8bf117c2024c32e886110aa00d40998277050207540ee840f082633fc1e683d30b1d0626096800f06ee00941de8639027e020c2f4813f0ba62f745f0817183e21b7a096c00f06ee)))) (q (q (ReplayFast.packedGroup 6 0x32e2638089825200c42c6875480cf000c03b82f9186d009e17c8089002e019c0138c1d188a31545948c4107ba1b1c0f182c9178d02260338027002e000c60e8c4518aa2ca439683dd0782313c3ba83bf0526103c62681f70341019e6b186f8804f000c03b8c36802f179c01380cb002d009e0448017183a1cb4627806701121d4200bc089000630dc00b83ad188a10cc59483dd107e14fc6228c411132313c5af8419106e1f346258c4d02ee006c0134017811231140018c37183a005c620862d16be00346608660802f000c0448c37002e312c1ca88370c5a103c5af84af165203360fb8cc8802f02240018c370e5a313c3638017189a1f343f781f7081e332459440c1984e18b45b740a3907e06c40da802281272dec63f86191921022605685e30b962ef203bc0030e49005e0bb80170d1a05e40be81b304d5009e2e980930342111422d859c802f04740bb820f0402188a001c0170d3a000a00bc0bb002e000c2f380271881005e37c8077074a05dc00185df002e18d423d863b0b020654217865280ef009c3d7402d83e613f2013c02d004e000c2f38d670d71019e33a86b8805b009c6b38498804f000c013807f0006019c2f38b5f0006050401280670bce00b2033c6f900060504111402d8c5a3072013c0030282009401380cb0932000c0138141004a179c0168c1d0c5a077a016c1ad09b215142a38543086a1a2c1e583ef0cbd009e24c80030bce31142e782a2802f178c001c01719ee005c001853f002e05a403b8003005a081c41f81790312152c0be80d10866039c1fc80cd0ce6098c125821510c60d5c00d8023039604ac1a7832b0c7e01cc2f480270c4900b6001801705f200b40bc854b02fa065412585d3073223440a2402d80ce005e04480bf0006022402080fd005a1f7c1f684830bc2038c0bd8191071e01040bf888f076a0ec405180c1002e042413940d3808232d2016c089017e00b2063c64501c2334a051c38118d500b60018089008200b40bd80a30ace1be41c08c4a81470e043e7409f8db62eda016c0030112123c05185450a86022c02080fd02fe0edc01685e5013e08642b381350a6e0aec31d82b5018d00b600180890082028c04580fd02fe034c10c802d002d034e21a81330df6131c24c8c5118aa0a7c62640c1886a177406d40478c4a17a2016c041076e1e3444780a307ce11ec26d804704e614cc08980c1005a06ec06940a3822a123a04fc041017e0edc3c685e503ba04b41f38435008e1bec29385c5013e06ec169801a813f160415d802c8113027c044817b000631ec4938b6f03f223dc63b80750291027e0018927011205ec08c83ad09ea03dc051809f03ce066c468822e823305ec0448003124e03dc08c8121024a028c44085cf06f5028e20580a3077e066c1e9878d18d504965d885cf16910486393803d003a046e15f82c8823302240018927177203fc08d8c6e81ff18ac39340f799322df420e88d1077e066c1e9878d1919028e63788d116d9022604484290112000c5d984ab0e990226044800302f6028c0f38381007a1392075c2e3069603ac01140a381ee0224001817b124e03fc051801d0b9e049207fc5cf16e503de07b83ad0ff503de044817b017631ac0cd81850bca2ec41428c72817312ac2c340a382ae0722044c08900ea31a45d9802918fe02b42f28c4481270684298811c8113022404986b3013f1e341e982c90b9e00746b3822e8127000c2f289270b9e2d240148b7a811305ec1db878d111e01d437983d308da31d45d886670bca02e46398c6d050a19742ab818502d617e2040c77f0aad000e04486bd000602042c280a3044a1be4040808917561b1c0558d67178d022617c808181261af404f8003010205d404080f100050206049809f0102022465b80f709e2046207bcb290846312a044c08909e231dc5b9801f024231aa044cb5f0d52312a040c093013e000c04080890bea174407f80f7046e051c59a40ff989e311462a84a7188102260408093013e022407f842882931bb463440ff81ee03fc00f82cd029632ac63740ff989e06bc5af40f7993208d459d40898ba2000a040c093000605240c480f702fe174c0448081088207d42de81e90d1e14d429385e901fe075401b816481ff3154228827d030d02260a4818901ee0224241888e8113174c2f480890a19024e2f2809301fe027c6148c31033609ea07fc0930006027c07f8175809215740ba40ff81fe024c04f85e502ea06ac211848b16720a1458b41ab991a2cc40ec829b1ace2f420bac28703b213e43548b3081ff000c102838f0126178404f85e5196e03fc0908b7302c72de43788b7a82431aa42e78c7681ff024c001809f040a32dc1b083a70dfa1aa45b640938006024c078c3ef0f19024e00180f101fe024c613823f185903fe0788075184503c607f8003013e03c4049814b0f1a359c1e9801d0242096463d414b8f1a0f4c08d8121846a2264597411b98f6173c5bb40ff800603c404983ff054a058a078c09f00060edc2e8807508e202e62f282448007000c033c16900ee081a001c0671856019c00180ff00ce000c04f80b901e230741198173076e09440718c2e81e319f435b400381e2019c04f8003185208cc37a4003813e06ac05c806701e2178401a83f1000630cc614821b185e066c245827506b2131c19e864b044e) (q (ReplayFast.packedGroup 6 0x19a04ec03b0872096c1e9836906c60764026853b0385024e5a788ad16f9022e00b805d017e009202ec083013a01740458093016605042f28c81158e2b2463f8cb716de026642a886110ee166c0eb81d304ee0a041ae4093816617840a085e519022b1c5648b2f012631dc63f81d910721cec014829b02e6065c16380b10539022e02e809d171e022c59785e5196e31fc5d9887716dd022e42883e880bb020c04e808b0bc20172031cb3506b62cc202ec05d0bca02cc031809901a207c420c884502020f4c152805681a32dec5b980b5805203f204cc6a9072a058a031c06303e2215420c8ced0e4615f403888450c1221842a881d703a6144c1c9839102b20c741ec819913621b5a031c04f1621017665b80b300c6013c2f280930169013e0ec883907760f74026804f0b321cec0b981970822026407c84f30602017409140b596722cc40148b168127054c1ca819b084633542b885f1166d022e041809d0bc2022c05a809302822e6c5a084a70d522e541d58b908127005c053801d01a2024c0ec885501810346084803103e210646768071066633ba05ac08b016a03440218423046a0eec2a88b9108ce019a068ccb7162902d604580d1012607641ee804f016a05ca068c0a500c603f2049c141166e2cec06c86e3094e019c2ea8b30811705041b085e501c2034406f866b01262dd419d8c8f10c21c8c04585f681c32e4c3358b9a81bf0d84068866b0676323c1b4885107a61b0459940d1992607bc64d409d802e2fac04185e7002e179404e8b21002e2fdc00b80250fb6034204ec02502861662041c083186e000c0418720811707c442a816b0305020e0458c59013a022c5b48017004a05042f280e10bc2005c01280df0d5231742f28141037e174c04185e102e103866338c650506318206fc13d18bd022e06f809d01c2022c1f7878d0116157400b80e70049022e00b885501160ada073c6a910aa076459840e181ce03842f080f100061e341db818f111d039e0018017004a178407081dd0556191c0b78195076e223c25e84bf0b01038600182d50006005c012819b08461b3c588855d02122d1206fc09d01be316c00b802516d231640a08c670d5204f462f85e518ba31941d582d918c1037e066809d002e009406f86a9027a03842e782eb18ed038642a81d90b9e2cba06fc003061103064288b78813b027461b80030e41027604e80c118b217946328baf050a122c0148c5c81b7005c00e40d1830a06540c3856303d20e3c22940c1802e2f9c04ec0c1196e359c0a080030bc202740688b9b162a12945c040d1814e214458d40cd800611e2060c01700061832033cc95172a214459a405383fe037a00bc0d1002d00be0db8c40804300bc1334017802e1c842f385e10042014c0d8811f1ac605f4130824b01c2019c16f82090395014e0298021002e12ac06684b501810336219802081832c6c5c08bd3064e2f5a029c053004206c408f804105a6008c16f818c80af2f644368b9e80a7008421980210956014c2e48b2b18b6333c62f40538042005c06084ab023e015c34080ef00a503064938020817b0b9c01e811680af12d405e402181ce008400b8057017e036a02bc0bf0231008607385e1018203dc01080170c5a33045a040218042030407b8193019a015c08a812108e60da41ed811d0416029c3968bd48243078c08cc62d060d015e0048d3f00ae11cc1b483d3023205f4316824f0d8214141bd411d814e2f4a07bc0f7002e2e5c08ac0a5177503de07b80170182045408e8b15002e185c00680da823b11cc1b483dd0e19045601080cd802e1c1a060c021002e04540668c5b18d231f45c7847306ce0e3c1ca8c770372158c06040cd802e04745c68b8b019a358c5c840cd802e0e5441b857d081e03345a0411f84ba107a08ec11d18c631c46b1801719120e54225883706ce0f4c20c86c1023d04763808d630dc60f4c08c80d90d82085a08cc62d0d822dca08ac01709ba358c00b802102322e3458a81151715046608c8c6318e22cdc3448c888233046459886e518b9046638086e301b20f7459641158d122e4204dc09b176900860738021002e04545bf884f002e32e42f28b98822b18b4084c0a501fb32dc5a440218bc20084073c0170e2100860108017171e0304053816c8043008400b862d01fa2e6c5a080051a76039c5c040fd8212001469d80570212001469d8d630bca029c5ec80fd17a104263168d6316f22dcc2f28b7b01fb05f414c817881ef005c26e40c38cca1b62010c0170042030c07b84b5179d03de25a8bdb17ae18bc5e940c3965e2cec59b8b330d9a2c6a010c01701fa030c0848115022e00dc08c84dd002e18b401080f6823318b458840fd82fa0c4407e4115849205f2084cd2509c1030e24480c306e903f6221845506e903de5df8bb707c20a4c1e040e789a20f04071c3d301cd03860d8802281b718b45a040d1802e0e5a065cc3d18721bac61d401785f2005c27240bd969e2c6c5e98bcd0a2a2f3a00bc54b002d019e2ec822b0a9e0c4c2cf401785f2005a013c2471845005e01380bf0ea2009c05f8685002e02b4274402799ee0be40708067035210a40688027107e005c3168b5f005e02f462681310ce6032c06d8bc68197147c16440bd8e16032c05e40e1804e10a441f80170932036e04482a5098e121a068c0170d65) (ReplayFast.packedGroup 6 0x34fc0f580b1054214bc16d80f30032120c007800b013600cc13780d88067006400d848300a634fc05882db001e0d4c07582b5008d006600d8d3f019200641b9401b8aca0274064801b0a0e0a9200dc053013a032400d805b05c60b6c1a58129006219243058023119609a403e84850eca044a00dc09d069600c409480c90642014c05a848504da002c134800f003600ca02dc7550ab613fc0a64053825200c402d80530eaa044c37d832905e9014e02d803109b6017c087805280bf0bdc2ad82e3057a148426d84c700fe003c01881e90c920a9411883d307e20fdc06e8023119203b40758269019211b402f8369030e1004065405f86d22ffa02dcccd02520bdc03d8d18802b192423282a4801f04a400782e7017a02842ad85290276333404282c2801f005413f800f018202cc605401580be005411d805b001a3084152809d07a60324236836880b7016c2ad80df006204a408984d701c2156c17080310252044412f860b004502361e4858b0695016e66681290062039c1e4834b09821784046848500f20fd402d40e78bce003c1278265182a0274064846d054a0f4c1b482fb0bf103861e4834b0982178424240df80621784124808c80bf030400781290062000c60583f100bd030606080d9813a0d2a068c487054903061de85e7049202c469f409981320efa05ac54d0a8a138422c40b38006005609480310bce178469f80b104920b841e4834b098212142a1854f09fe141c00a887900b502c609480310eaa156c29484e109fe1404064801100b5028609485e705ce02f42ad852909c21404152400f85f20c6c007409d8062142c324401b807a07340e782db0035026e0948031065e0a3c15682a90695012660c8b230382026c5fd8049182207842ab83d3174a0e0c302840f0c62301a04dca5f14b6181c0b3873b107207645fe82bd05a20b1c160817303862f0c1278255043a1324126819f0cde09e204cc099180a1074604409988421064606409397fe301c1ca8c0e81233304591408f862e08744ae406780ce05e2046c12907920d2c26084850a86135c22c404f83c2013a045c28d0eb5020e255874e80a70b0c0e84045808201140d3805303990116020804500a606ec048405380a60632024c049048501b6145802480cf20fc0d140658ade002a01bc037011d018e5cd800318cd00fe21a803f09b60f4202ec03b1709016600b869c808714745e1403b814a2e92019c6ff006604bc3248346805f007c605402d80c20eb2010c72f175d0036006803b004200b46228061189e08d423b402d801a00841bb802e801b003401d8021005a010c42a81d90bca0f54033404380c22ddc11a83d5162100b6006803b00b200840218141002e017401681c700c6002469f801d115a041464082b91931018e01681410e06024a02ec0430282005c02e81f1027a1aa40c18195001234fc00e88ad19260d6c646405d8086050400b8b7d16de0e14381801c8087050400b8043005a070c0ec84f916762cbc0d78b348087002400b85a3008607c435488550306076415b819500c5010e588861716dd00360108cc1017e00ec02c8021001a010c21182350c2e31dc2568c7a8087008401d8059001a2cbc251814116762cbc3358b33002e0f4c2cf865b1ace010c00e4059804200ec02c81410012017469f80bb18ce31841108bca80bb0164321805900ea01740328235190d01760df819b0c6e11a202cc05900ba005c03080091a7e00740a080bb18ce166c5b4405d801234fc046405980b2017403281d9017621545b44065965601d4598405d88462cac001871680b3056c25683a71656108c62e403b804200ec00b80f5004900ee00b80210c1a005c5f5800317ce00946608b21001a185a010c03b00423102027c3e3034a094a01dc021007605040278ab7156a31d423c80b30bca31cc65b809916d9013e0a08b2d03b21cec42a85171ace2db2021c2d1024d00ee010801717d100a62188474804300ec0148021008600d403680bf16be016435c4043817e1702010c08300760504014806d009e00846248043196e2d72021c59b179e00c402c402180da020c014803b009e010c0108cb700ca01745e340658cee160a010c031025201640108b5e809f05040278c49164e076442a829b02da2d72027c0b300ca013c594406d80521c82032c1f110aa1064676857d108a33bc43086090aa2075c0e9807109de14641c98391062a0a5c4d389a50dad017620c81008077005c5f1802981060174045803b002e10b403280bf00da00d42f2802903e2015c055859b177d00a61f2802880db005c216806d10aa076458d859b167501b65888b4f094a2df2032c03f00ca026c2f283e50052016609481f119de0af402c855b012a01b2014cb4916f600a45b9409b80ca00fc2f283e500ce076441c8855038606545bd8b7316920604050406796222ce443b8b1680cb00fc65a403b8bc2020c045805d0076030c01f80670bca0f94032809d01361bb43954065807e0f9401f809d03e204f404d8065176e21dc648409d85aa02d45bd4067807e1794058809d00cd02c601f83e50162076442a80c1168102c600b8b11166207c442a8065056d00ee041808b0076017204ec0d10ae500ee65b803b000a027405885e500ce03461f281f3046a0d8c1b483d3079a103c1bf85b309d6183c59e40b18ae6))) (q (q (ReplayFast.packedGroup 6 0x8c00080a900f200b465b8028805b005c00f8019077a02bc2be8619003a11bc1c7800f032a2e4428d8b9280530ef400080171682003c19c40118026008c0088027815202b45bf800f08fd0046016801900f202a42038041015a062c1c7800102822ed40228027162e2edc0f08010804f00040a08045162a2e4c2af819500020504022857f0b8e2c5c5db81e107c6164a011c001002e01b2009c001002e2f8c1458023000200b400c8141188a315402083e5189601146268013165207841f1855708d605cc2ca8365092602dc254830300521132009cbab0156004c5e34023805a00640008017077a2d7c02c8b2908c22eac00e8013801e1cc2005c00b17c2005c2b78bfa80171af42f2802f001602fc5ac400b974e05a40058023002600bc0b4800b000e2e9c6188285091630a45928c210e8a009c61681870c6219fc0348253185500be0b4800b174e008c5d380a50109008e052807e802719645d3800f0d0500461f18575049e033a003c0e900262c8c0088007181600045fd81d900c2304c07a807c8027010c02e40118bce178460c8007181600bc6088c150026008c59185e50021008e1fb885701ca1674292845f196e1122009c01900262ffc60a8c19005e30440038c0b0bca004459183f7006a16741f285d3181d00460008bfb0032004c5ff823b000a2d5460b8a5b14be076441c81370e76070c008825504ae0b1c0f684910b22067a009c013000e302c0178c110aba05a4024400780462ffc00380bb0031001e0118bff077a179c2e7808f000d00460008bfb03b2296c52f823b107234e40e2813704aa095c2f380111831008e0b483bd006200045fd80230076014a011c1d90bc2305469c8023170900c628e801c805f00bc0188bfe805f014402680190112076c0008bfd005e018460980f5043e070a028c05b18160224026801903b6019c60781c300a2000460982f307fa0242028c04d003200ec5c283a700a2021a033c067009a0e2c00c4067809a002400c405b8bc2016c60a404d8112076c0268c1506ee03a42f285e70cde3064040837c80b703a40b48ba500b601262f285e70092305a02dc08903b634e45c2800f021501362f080e880632e9401880ab014a016a018c0e90072004a00cc04d00ce01345f48019001a05040188b2d028e31d2033c00b180d0136387830f179a005c6038b8d00ce1fec131808a8033308c00080cd003200c623c800f02bd00663d78c4100320db46344019965a31643d78c41077a00040bf8031028231d400b84950219001604680bf000a01945fe4005996e0014049806518162c8c5ff83dd009a07040008bfb03b2302c1ee83bb038a0f040828019003901365ff85e106d20d9402685b48127179c047cd67196e023c2b78c0b16462f0c60c81510592038c608408f8002002c0e0801d17f62c8c2528c18811b00344938d670cb102260008bfa810f056c11440859842309c32c8b87001e2c941dd861f184610646b38b5880ff2e1c0018bfa80fb0bfc5aa4007800e2d52037c097094201ba014c4f7005101ee09b82410e7501e6278800080eb01e403a872080f302a400a40758ace030a039c04100020c6416b81cd049a07a43c1405f808216241f8808719ba015411684370425005600a85e50b4d00565cc8001002e18340a08b9b172a017c5c78015172201cc5a081f9050617bc0f28b8c80e7000407a8b8d02822e6c22e8b7e80bf005402f8b91172a2e640398b8d082e18c45bf407380ea2e2c004805500f1017e5ca805f00e600545c8800100962e0401e86ed196a2d0203cc617162901ce5c6801f0bca2e2202fc001002e18340a08b9a807307841f1846b02e617cc2ca40158002005c306838100722d04000819b11a22e52000c001072e000439080010956030a000c0150002040c02f400180e6000400a8203039901ce02f8015107e040c06a8203064a072a02fc00b002b00540744043801e010a02dc0531785016620c83ba80a72c8c0078b84809b0f7c049404789ce003201bc0ad001900ce11d800c80632fa400b8c0680470764320839c8037016403285e717fa019402c86be8033103c02681c3012a01a40f4803716a9005628e84ab1785004e2f08c148023070c14d86c9011d003e06c809d0036003c00c8023002a0044152850100e614a42ad801305de0c2c13785fb0191004600d82a50a9a151422380230eca0fc465b80110ab60274064847d00a60552008c01b054a1514223802302ba19240098019001e0bbc185826f08fa004406440238036006400787550616022200dc013054a008c26f84c707a6003c005869b0282006a011c00f056600c4094811301b21d5417282dd008e00cc011805b013a032202dc013001600645aa82a507e20e8406c83d3002a003c083848306d614d4299842b04de084415882b500b61604288405b9816170c04c40238eaa0b74009800f0066008c2ef82a680471d5417282dd006204a40898015054a1924009800f0a0e016c011826f047211f429c8073080614cc1f5405b854a141c1348457090900ce0188129022600cc324405386860d04009800f04de0232023c1410026003c34d403380f234fa00dc3c11815004e69f8649002605e200cc0190ab60b8c051801b003200c40948113098e000c029800b01a2302a00cccb71a7e014c0f580b105c6028c65b80530036) (ReplayFast.packedGroup 4 0x2c0008003002e001400c85e7001e0434004800b00021bdc1d48062801f0ef425580a7001d004e005800f81b60002004c00b001e004c00f80190002005c00480ff1765002600480550002179c00b8727007a00740558bbf092a2c5a00fc013003e0ddc002c23b0009007e25580010bce005c00e80ab0b0e2d241d48bb28027178400980410002034c0ce801907ca062c00f80ab17762d240118bb905060832011c0d301562d245028a01176a067400c8391072612ac2f385a3008a027c32e829f098e132c26786fb018a1c7c20783d31aca01bc2c7401f8002005c0698025033a0064255804100260f942f38bd117ae2d3c5cf801f163600e40638bd3008a2f5200fcb9f169e2f5c00c80730002179c0fe867117a619742f2849d00ae2f640f48631092204ec035814f1051004e2f380b88023018403a400f8016004c0088001078a006400780bf189e2d7c0638baa801f1c840088001078a006400f8141189e311462a841707762ca4025800f178d007e0008017027e0f1400c40138016000400b8161004e004400983ad003202b458b8bb90ca22eca009c001008202b41e28cb516922ee400c8381084207e42758bb4802300040098023002200a42d1801f003201e414580ad08de065458b84af00b2013c1c78b730a362dd2014c0110026)) (q (ReplayFast.packedGroup 3 0xe5c3908005801e002c0008017000a004400480610e4e00f401040118016249c0058005001e000400b800917ce31842f38c6716d223440cd8c5d033a00ac0de8c5b0a9214ac24b875309c204e407d801c801f002c00280010006004400b810d0016000400180050bce029c5c7811b17350016002800b0032179c004800f002a0ef463383af16d20ea46768013098e03ec09c876900e1005600a8009001e316a00ac00b0012003c2b3860100122f2a007c00b00020014001800f003e005401180c300e60104000800305ce00fc0e4805f0586035a011c00100062e3a00fc0830bca0004053856705ee07a402b400f877a) (ReplayFast.packedGroup 2 0xa00040018009000e011c07e400780362efa001c0070006000403d83868013001401b8000800f00140068000800b01940038003800a15bc00140058006001400b8b85002e00ea002c01702fa098c074400383820004019869a80030024002800b0002003c0018c37001600040048077001f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25093 : (runProg 6 (evenMask 217) (s25093,get4 s25093 0) p25093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h53 h66 h68 h75 h86 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u4 := (R u68 Z141 68)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s25093 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5246,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,(R (R (R Z6265 u41 41) u75 75) u105 105),Z1184,Z1184⟩,⟨Z1970,Z7592,Z1970,Z1970⟩,Z2988⟩,⟨⟨Z341,(R Z5480 u86 86),Z341,Z341⟩,⟨Z1378,Z6476,Z1378,Z1378⟩,⟨Z2180,(R (R Z7802 u41 41) u105 105),Z2180,Z2180⟩,Z3229⟩,⟨⟨(R u9 Z631 9),Z5728,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1531 32),Z6688,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2376 112),Z3617⟩,⟨⟨Z941,Z5869,Z941,Z941⟩,⟨Z1796,(R (R Z7195 u41 41) u105 105),Z1796,Z1796⟩,(R (R Z2678 u114 114) u115 115),Z4825⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5287,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1210 32),(R (R Z6321 u41 41) u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1996,(R (R Z7645 u41 41) u105 105),Z1996,Z1996⟩,(R u121 Z3041 121)⟩,⟨⟨Z383,Z5537,Z383,Z383⟩,⟨(R u32 Z1426 32),(R (R Z6541 u41 41) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2241 u75 75) u105 105),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z690,Z5752,Z690,Z690⟩,⟨(R u32 Z1581 32),(R (R Z6952 u41 41) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2411 48),Z3760⟩,⟨⟨(R Z1015 u4 4),Z6054,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1845,(R (R (R Z7313 u41 41) u75 75) u105 105),Z1845,Z1845⟩,(R (R Z2786 u86 86) u114 114),Z4932⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5368,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u9 Z1260 9),(R (R Z6376 u41 41) u105 105),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2023,(R (R Z7698 u41 41) u105 105),Z2023,Z2023⟩,Z3105⟩,⟨⟨Z498,Z5583,Z498,Z498⟩,⟨Z1475,Z6592,Z1475,Z1475⟩,(R u112 Z2281 112),Z3395⟩,⟨⟨Z738,Z5814,Z738,Z738⟩,⟨(R u96 Z1643 96),(R (R Z7046 u41 41) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2471 48),Z3862⟩,⟨⟨Z1044,Z6112,Z1044,Z1044⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7404 u41 41) u105 105),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2836 u115 115) u117 117),(R Z5098 u86 86)⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u86 86),(R Z5423 u86 86),(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,⟨Z1338,(R (R Z6424 u41 41) u105 105),Z1338,Z1338⟩,⟨(R u112 Z2067 112),(R (R Z7750 u41 41) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3165⟩,⟨⟨(R u9 Z528 9),Z5695,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1504,(R (R Z6637 u41 41) u105 105),Z1504,Z1504⟩,(R Z2342 u105 105),Z3460⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5837,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z7123,Z1712,Z1712⟩,Z2628,Z4751⟩,⟨⟨Z1114,Z6168,Z1114,Z1114⟩,⟨Z1934,(R (R Z7505 u41 41) u105 105),Z1934,Z1934⟩,(R u121 (R u113 Z2928 113) 121),Z5167⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5255,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1189,(R Z6272 u75 75),Z1189,Z1189⟩,⟨Z1974,Z7601,Z1974,Z1974⟩,Z3005⟩,⟨⟨Z346,(R Z5493 u86 86),Z346,Z346⟩,⟨Z1388,Z6492,Z1388,Z1388⟩,⟨(R Z2185 u105 105),(R (R Z7820 u41 41) u105 105),(R Z2185 u105 105),(R Z2185 u105 105)⟩,Z3236⟩,⟨⟨Z647,Z5738,Z647,Z647⟩,⟨(R u32 Z1535 32),Z6708,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2386 112),Z3654⟩,⟨⟨Z967,Z5879,Z967,Z967⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7241 u41 41) u105 105),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z2749,Z4854⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5301,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u32 Z1218 32),Z6328,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,(R (R Z7667 u41 41) u105 105),Z2007,Z2007⟩,Z3054⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5551,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1440 96),Z6552,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2253 48),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z702,Z5775,Z702,Z702⟩,⟨(R u96 Z1601 96),(R (R Z6985 u41 41) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2431 112),Z3764⟩,⟨⟨Z1019,Z6062,Z1019,Z1019⟩,⟨Z1850,(R Z7342 u75 75),Z1850,Z1850⟩,Z2797,Z5023⟩⟩,⟨⟨⟨Z263,Z5381,Z263,Z263⟩,⟨(R u121 Z1287 121),Z6398,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2028,Z7711,Z2028,Z2028⟩,Z3121⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5624,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1482,(R (R Z6603 u41 41) u105 105),Z1482,Z1482⟩,Z2303,Z3405⟩,⟨⟨Z742,Z5824,Z742,Z742⟩,⟨(R u96 Z1647 96),(R (R (R Z7061 u41 41) u75 75) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2475 112),Z3874⟩,⟨⟨Z1082,Z6124,Z1082,Z1082⟩,⟨Z1906,Z7439,Z1906,Z1906⟩,Z2841,Z5106⟩⟩,⟨⟨⟨Z310,(R Z5451 u86 86),Z310,Z310⟩,⟨Z1349,Z6440,Z1349,Z1349⟩,⟨(R u112 Z2074 112),(R (R Z7769 u41 41) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3181⟩,⟨⟨(R Z591 u4 4),Z5705,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1511,(R (R Z6644 u41 41) u105 105),Z1511,Z1511⟩,(R Z2346 u105 105),Z3514⟩,⟨⟨Z883,Z5855,Z883,Z883⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7130 u41 41) u105 105),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2648,Z4763⟩,⟨⟨Z1148,Z6188,Z1148,Z1148⟩,⟨Z1953,(R (R Z7532 u41 41) u105 105),Z1953,Z1953⟩,(R u121 (R Z2942 u105 105) 121),Z5185⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z5265,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1195,(R Z6288 u75 75),Z1195,Z1195⟩,⟨Z1978,(R (R Z7613 u41 41) u105 105),Z1978,Z1978⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z351,(R Z5504 u86 86),Z351,Z351⟩,⟨Z1408,(R (R Z6508 u41 41) u105 105),Z1408,Z1408⟩,⟨Z2209,(R (R Z7825 u41 41) u105 105),Z2209,Z2209⟩,Z3255⟩,⟨⟨(R Z665 u73 73),Z5743,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1557 96),(R (R Z6894 u41 41) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2401,Z3675⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5946,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1819,(R (R Z7272 u41 41) u105 105),Z1819,Z1819⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4903⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5306,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z6344,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2015,(R (R Z7671 u41 41) u105 105),Z2015,Z2015⟩,Z3067⟩,⟨⟨(R (R u9 Z429 9) u41 41),Z5563,(R (R u9 Z429 9) u41 41),(R (R u9 Z429 9) u41 41)⟩,⟨(R u96 Z1450 96),Z6568,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2260 48),Z3333⟩,⟨⟨Z715,Z5787,Z715,Z715⟩,⟨(R u96 Z1605 96),(R (R Z7016 u41 41) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2435 112),Z3829⟩,⟨⟨(R u68 Z1027 68),(R (R Z6075 u41 41) u105 105),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z7363 u41 41) u75 75) u105 105),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z5058 u86 86)⟩⟩,⟨⟨⟨Z275,Z5410,Z275,Z275⟩,⟨Z1316,Z6408,Z1316,Z1316⟩,⟨(R u48 Z2044 48),(R (R Z7715 u41 41) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R u9 Z513 9),Z5661,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1486,Z6612,Z1486,Z1486⟩,Z2315,Z3437⟩,⟨⟨(R Z773 u75 75),Z5828,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1651 96),(R (R Z7088 u41 41) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2479 112),Z3879⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6140,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7468 u41 41) u105 105),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2866,Z5140⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z5460 u86 86),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1356,Z6454,Z1356,Z1356⟩,⟨Z2155,(R (R Z7779 u41 41) u105 105),Z2155,Z2155⟩,Z3206⟩,⟨⟨Z618,Z5715,Z618,Z618⟩,⟨Z1515,Z6660,Z1515,Z1515⟩,(R u48 Z2351 48),Z3536⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5859,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7146,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4775⟩,⟨⟨Z1160,Z6212,Z1160,Z1160⟩,⟨Z1957,(R (R Z7547 u41 41) u105 105),Z1957,Z1957⟩,Z2962,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u68 Z176 68),Z5277,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1199,Z6308,Z1199,Z1199⟩,⟨Z1990,(R (R Z7617 u41 41) u105 105),Z1990,Z1990⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z378 u4 4),(R Z5508 u86 86),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1419 32),Z6528,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7829 u41 41) u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3261⟩,⟨⟨(R Z670 u73 73),Z5748,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1575 32),Z6935,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2405 48),Z3733⟩,⟨⟨Z991,Z6042,Z991,Z991⟩,⟨Z1832,(R (R Z7276 u41 41) u105 105),Z1832,Z1832⟩,(R (R Z2781 u114 114) u117 117),Z4915⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5312,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1247 96),Z6370,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z7692,Z2019,Z2019⟩,Z3087⟩,⟨⟨Z471,Z5576,Z471,Z471⟩,⟨(R u96 Z1457 96),(R (R Z6576 u41 41) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2274 112),Z3341⟩,⟨⟨Z724,Z5801,Z724,Z724⟩,⟨(R u32 Z1628 32),(R (R Z7020 u41 41) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2457 48),Z3858⟩,⟨⟨(R u68 Z1031 68),Z6088,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z7379 u41 41) u75 75) u105 105),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2823,Z5067⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z5415,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1327,Z6420,Z1327,Z1327⟩,⟨(R u48 Z2050 48),(R (R Z7734 u41 41) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3155 u117 117)⟩,⟨⟨Z519,Z5681,Z519,Z519⟩,⟨Z1498,Z6628,Z1498,Z1498⟩,Z2335,Z3454⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5832,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),(R (R Z7111 u41 41) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2483 112),Z3886⟩,⟨⟨Z1101,Z6152,Z1101,Z1101⟩,⟨Z1929,(R (R Z7472 u41 41) u105 105),Z1929,Z1929⟩,Z2891,Z5146⟩⟩,⟨⟨⟨Z331,(R Z5476 u86 86),Z331,Z331⟩,⟨Z1370,(R (R Z6466 u41 41) u105 105),Z1370,Z1370⟩,⟨Z2176,(R (R Z7798 u41 41) u105 105),Z2176,Z2176⟩,Z3211⟩,⟨⟨(R u9 Z624 9),Z5723,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1519,Z6676,Z1519,Z1519⟩,(R u48 Z2362 48),Z3596⟩,⟨⟨(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114),Z5864,(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114),(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114)⟩,⟨Z1770,(R (R Z7155 u41 41) u105 105),Z1770,Z1770⟩,Z2674,(R Z4805 u86 86)⟩,⟨⟨Z1167,(R Z6244 u75 75),Z1167,Z1167⟩,⟨Z1962,(R (R Z7551 u41 41) u105 105),Z1962,Z1962⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z5217 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z5249,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1185,(R (R (R Z6266 u41 41) u75 75) u105 105),Z1185,Z1185⟩,⟨Z1971,Z7596,Z1971,Z1971⟩,Z2991⟩,⟨⟨Z342,(R Z5484 u86 86),Z342,Z342⟩,⟨Z1379,Z6480,Z1379,Z1379⟩,⟨Z2182,Z7807,Z2182,Z2182⟩,Z3232⟩,⟨⟨Z634,Z5730,Z634,Z634⟩,⟨(R u32 Z1532 32),Z6692,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2377 112),Z3618⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5870,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1798,(R (R Z7208 u41 41) u105 105),Z1798,Z1798⟩,(R Z2680 u114 114),Z4843⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5293,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1212 32),(R (R Z6322 u41 41) u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1997,(R (R Z7653 u41 41) u105 105),Z1997,Z1997⟩,Z3044⟩,⟨⟨Z403,Z5538,Z403,Z403⟩,⟨(R u32 Z1430 32),(R (R Z6542 u41 41) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2247 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z694,Z5757,Z694,Z694⟩,⟨(R u32 Z1582 32),(R (R Z6964 u41 41) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2428 112),Z3761⟩,⟨⟨Z1016,Z6056,Z1016,Z1016⟩,⟨Z1846,(R Z7319 u75 75),Z1846,Z1846⟩,Z2787,(R Z4957 u86 86)⟩⟩,⟨⟨⟨Z247,Z5371,Z247,Z247⟩,⟨(R u9 Z1266 9),Z6380,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2024,Z7701,Z2024,Z2024⟩,Z3108⟩,⟨⟨Z501,Z5585,Z501,Z501⟩,⟨Z1476,Z6596,Z1476,Z1476⟩,(R u112 Z2285 112),Z3397⟩,⟨⟨Z739,Z5815,Z739,Z739⟩,⟨(R u96 Z1644 96),Z7047,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2472 112),Z3863⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6114,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7416 u41 41) u105 105),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2838 u115 115),(R Z5101 u86 86)⟩⟩,⟨⟨⟨Z300,(R Z5427 u86 86),Z300,Z300⟩,⟨Z1341,Z6428,Z1341,Z1341⟩,⟨(R u112 Z2070 112),(R (R Z7751 u41 41) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3166⟩,⟨⟨Z531,Z5700,Z531,Z531⟩,⟨Z1506,(R (R Z6638 u41 41) u105 105),Z1506,Z1506⟩,(R Z2343 u105 105),Z3509⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5849,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7124,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,Z2645,Z4754⟩,⟨⟨Z1116,(R Z6172 u75 75),Z1116,Z1116⟩,⟨Z1943,(R (R Z7515 u41 41) u105 105),Z1943,Z1943⟩,(R u121 (R u113 Z2930 113) 121),Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5260,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R Z6276 u75 75),Z1190,Z1190⟩,⟨Z1975,(R (R Z7605 u41 41) u105 105),Z1975,Z1975⟩,Z3006⟩,⟨⟨Z347,(R Z5499 u86 86),Z347,Z347⟩,⟨Z1395,Z6500,Z1395,Z1395⟩,⟨Z2188,(R (R Z7821 u41 41) u105 105),Z2188,Z2188⟩,Z3251⟩,⟨⟨Z652,Z5740,Z652,Z652⟩,⟨(R u96 Z1546 96),Z6710,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2387 112),Z3656⟩,⟨⟨Z968,Z5930,Z968,Z968⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7250 u41 41) u105 105),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z2750,Z4868⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5303,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u32 Z1219 32),Z6332,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2009,(R (R Z7668 u41 41) u105 105),Z2009,Z2009⟩,Z3060⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5557,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1444 96),Z6556,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2254 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z703,Z5776,Z703,Z703⟩,⟨(R u96 Z1602 96),(R (R Z6994 u41 41) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2432 112),Z3826⟩,⟨⟨(R u68 Z1021 68),Z6064,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z7346 u41 41) u75 75) u105 105),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2807,Z5028⟩⟩,⟨⟨⟨Z267,Z5389,Z267,Z267⟩,⟨(R u121 Z1293 121),Z6400,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R u48 Z2038 48),(R (R Z7712 u41 41) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z508 u73 73),Z5649,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1483,(R (R Z6604 u41 41) u105 105),Z1483,Z1483⟩,Z2305,Z3433⟩,⟨⟨Z748,Z5825,Z748,Z748⟩,⟨(R u96 Z1648 96),(R Z7062 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2476 112),Z3875⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u117 117),Z6128,(R (R (R Z1090 u81 81) u86 86) u117 117),(R (R (R Z1090 u81 81) u86 86) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7446 u41 41) u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2853,Z5107⟩⟩,⟨⟨⟨Z320,(R Z5453 u86 86),Z320,Z320⟩,⟨Z1350,Z6444,Z1350,Z1350⟩,⟨(R u112 Z2076 112),(R (R Z7776 u41 41) u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3182⟩,⟨⟨(R u68 Z605 68),Z5706,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1512,(R (R Z6648 u41 41) u105 105),Z1512,Z1512⟩,(R Z2347 u105 105),Z3515⟩,⟨⟨Z894,Z5856,Z894,Z894⟩,⟨Z1749,Z7134,Z1749,Z1749⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4767⟩,⟨⟨Z1149,Z6192,Z1149,Z1149⟩,⟨Z1954,(R (R Z7539 u41 41) u105 105),Z1954,Z1954⟩,Z2946,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z5266,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1196,(R Z6292 u75 75),Z1196,Z1196⟩,⟨Z1984,(R (R Z7614 u41 41) u105 105),Z1984,Z1984⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z352,(R Z5505 u86 86),Z352,Z352⟩,⟨(R Z1409 u75 75),Z6512,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2223,(R (R Z7826 u41 41) u105 105),Z2223,Z2223⟩,Z3257⟩,⟨⟨(R Z666 u73 73),Z5744,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1558 96),Z6896,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2402 48),Z3708⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5951,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1820,(R (R Z7273 u41 41) u105 105),Z1820,Z1820⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4904⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5308,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1236 96),Z6348,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,(R (R Z7672 u41 41) u105 105),Z2016,Z2016⟩,Z3075⟩,⟨⟨Z459,Z5564,Z459,Z459⟩,⟨(R u96 Z1451 96),Z6572,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2261 48),Z3335⟩,⟨⟨Z720,Z5788,Z720,Z720⟩,⟨(R u96 Z1606 96),(R (R Z7017 u41 41) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2436 112),Z3830⟩,⟨⟨Z1028,(R (R Z6076 u41 41) u105 105),Z1028,Z1028⟩,⟨Z1858,(R (R (R Z7370 u41 41) u75 75) u105 105),Z1858,Z1858⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5062⟩⟩,⟨⟨⟨Z277,Z5411,Z277,Z277⟩,⟨Z1321,Z6412,Z1321,Z1321⟩,⟨(R u48 Z2045 48),(R (R Z7716 u41 41) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u9 Z515 9),Z5668,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1487,Z6616,Z1487,Z1487⟩,(R Z2318 u41 41),Z3439⟩,⟨⟨Z774,Z5829,Z774,Z774⟩,⟨(R u96 Z1652 96),Z7090,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2480 112),Z3880⟩,⟨⟨Z1096,(R (R Z6142 u41 41) u105 105),Z1096,Z1096⟩,⟨Z1924,(R (R Z7469 u41 41) u105 105),Z1924,Z1924⟩,Z2867,Z5143⟩⟩,⟨⟨⟨Z328,(R Z5463 u86 86),Z328,Z328⟩,⟨Z1359,Z6456,Z1359,Z1359⟩,⟨Z2156,(R (R Z7780 u41 41) u105 105),Z2156,Z2156⟩,Z3207⟩,⟨⟨(R u9 Z619 9),Z5716,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1516,Z6664,Z1516,Z1516⟩,(R u48 Z2352 48),Z3564⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5860,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7152 u41 41) u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2671,Z4778⟩,⟨⟨Z1161,Z6224,Z1161,Z1161⟩,⟨Z1958,(R (R Z7548 u41 41) u105 105),Z1958,Z1958⟩,Z2965,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u68 Z177 68),Z5279,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1200,Z6310,Z1200,Z1200⟩,⟨Z1991,Z7635,Z1991,Z1991⟩,Z3031⟩,⟨⟨(R Z379 u4 4),Z5526,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1420 32),Z6532,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7831 u41 41) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3262⟩,⟨⟨Z671,Z5749,Z671,Z671⟩,⟨(R u32 Z1576 32),(R (R Z6939 u41 41) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2407 48),Z3741⟩,⟨⟨Z993,Z6044,Z993,Z993⟩,⟨(R Z1840 u4 4),(R (R Z7277 u41 41) u105 105),(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R (R (R Z2782 u86 86) u114 114) u117 117),Z4916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5353,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z6373 u41 41) u105 105),Z1254,Z1254⟩,⟨Z2020,Z7694,Z2020,Z2020⟩,Z3101⟩,⟨⟨Z472,Z5580,Z472,Z472⟩,⟨(R u96 Z1458 96),Z6580,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2275 112),Z3392⟩,⟨⟨Z735,Z5810,Z735,Z735⟩,⟨(R u32 Z1629 32),(R (R Z7021 u41 41) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2461 48),Z3859⟩,⟨⟨(R u68 Z1035 68),Z6092,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1865,(R (R (R Z7380 u41 41) u75 75) u105 105),Z1865,Z1865⟩,Z2833,Z5068⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5416,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1333,(R (R Z6421 u41 41) u105 105),Z1333,Z1333⟩,⟨(R u112 Z2058 112),(R (R Z7741 u41 41) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3158⟩,⟨⟨Z522,Z5683,Z522,Z522⟩,⟨Z1500,(R (R Z6632 u41 41) u105 105),Z1500,Z1500⟩,Z2336,Z3455⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5833,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z7119,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2484 112),Z4734⟩,⟨⟨Z1102,Z6156,Z1102,Z1102⟩,⟨Z1930,(R (R Z7473 u41 41) u105 105),Z1930,Z1930⟩,Z2892,Z5147⟩⟩,⟨⟨⟨Z332,(R Z5477 u86 86),Z332,Z332⟩,⟨Z1374,(R (R Z6468 u41 41) u105 105),Z1374,Z1374⟩,⟨Z2177,(R (R Z7799 u41 41) u105 105),Z2177,Z2177⟩,Z3222⟩,⟨⟨(R u9 Z625 9),Z5724,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1520 32),Z6678,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2363 48),Z3614⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5865,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7156 u41 41) u105 105),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R (R Z2675 u114 114) u115 115),(R Z4809 u86 86)⟩,⟨⟨Z1173,(R Z6248 u75 75),Z1173,Z1173⟩,⟨Z1967,(R (R Z7571 u41 41) u105 105),Z1967,Z1967⟩,(R u121 Z2982 121),(R Z5221 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5252,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,(R (R (R Z6267 u41 41) u75 75) u105 105),Z1186,Z1186⟩,⟨Z1972,Z7597,Z1972,Z1972⟩,(R Z2998 u114 114)⟩,⟨⟨Z343,(R Z5486 u86 86),Z343,Z343⟩,⟨Z1380,Z6484,Z1380,Z1380⟩,⟨(R Z2183 u105 105),(R (R Z7818 u41 41) u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3234⟩,⟨⟨(R u9 Z637 9),Z5731,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1533 32),Z6696,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2378 112),Z3619⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5871,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1800,(R (R Z7220 u41 41) u105 105),Z1800,Z1800⟩,Z2734,Z4846⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z5297,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u32 Z1215 32),(R (R Z6323 u41 41) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z7656,Z2004,Z2004⟩,(R Z3050 u115 115)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5540,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1431 32),(R (R Z6544 u41 41) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2248 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z695,Z5759,Z695,Z695⟩,⟨(R u96 Z1599 96),(R (R Z6975 u41 41) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2429 112),Z3762⟩,⟨⟨Z1017,Z6057,Z1017,Z1017⟩,⟨Z1847,(R (R (R Z7325 u41 41) u75 75) u105 105),Z1847,Z1847⟩,Z2795,Z4993⟩⟩,⟨⟨⟨Z261,Z5372,Z261,Z261⟩,⟨(R (R (R Z1276 u17 17) u57 57) u153 153),Z6384,(R (R (R Z1276 u17 17) u57 57) u153 153),(R (R (R Z1276 u17 17) u57 57) u153 153)⟩,⟨Z2025,(R (R Z7705 u41 41) u105 105),Z2025,Z2025⟩,Z3109⟩,⟨⟨Z504,Z5586,Z504,Z504⟩,⟨Z1480,Z6600,Z1480,Z1480⟩,(R u112 Z2287 112),Z3399⟩,⟨⟨Z740,Z5816,Z740,Z740⟩,⟨(R u96 Z1645 96),Z7048,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2473 112),Z3864⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6116,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1899,(R (R Z7427 u41 41) u105 105),Z1899,Z1899⟩,(R (R Z2839 u115 115) u117 117),Z5103⟩⟩,⟨⟨⟨Z308,(R Z5429 u86 86),Z308,Z308⟩,⟨Z1343,Z6432,Z1343,Z1343⟩,⟨(R u112 Z2071 112),(R (R Z7752 u41 41) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3175⟩,⟨⟨Z588,Z5702,Z588,Z588⟩,⟨Z1508,(R (R Z6639 u41 41) u105 105),Z1508,Z1508⟩,(R Z2344 u105 105),Z3510⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5852,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7126,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2646,Z4757⟩,⟨⟨Z1119,Z6180,Z1119,Z1119⟩,⟨Z1950,Z7517,Z1950,Z1950⟩,(R u121 (R u113 Z2934 113) 121),Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5263,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R Z6280 u75 75),Z1193,Z1193⟩,⟨Z1976,Z7608,Z1976,Z1976⟩,Z3009⟩,⟨⟨Z348,(R Z5501 u86 86),Z348,Z348⟩,⟨Z1397,Z6504,Z1397,Z1397⟩,⟨Z2189,(R (R Z7822 u41 41) u105 105),Z2189,Z2189⟩,Z3252⟩,⟨⟨Z653,Z5741,Z653,Z653⟩,⟨(R u96 Z1548 96),Z6712,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2388 112),Z3658⟩,⟨⟨Z979,Z5934,Z979,Z979⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7258 u41 41) u105 105),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z2754,Z4875⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5304,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1221 32),Z6336,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,(R (R Z7669 u41 41) u105 105),Z2010,Z2010⟩,Z3061⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5560,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1445 96),Z6560,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2255 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z706,Z5784,Z706,Z706⟩,⟨(R u96 Z1603 96),(R (R Z7002 u41 41) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2433 112),Z3827⟩,⟨⟨(R u68 Z1023 68),Z6068,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u68 Z1854 68),(R Z7348 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5053⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5404,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6402,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),(R (R Z7713 u41 41) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5652,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1484,Z6608,Z1484,Z1484⟩,Z2309,Z3434⟩,⟨⟨Z765,Z5826,Z765,Z765⟩,⟨(R u96 Z1649 96),Z7071,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2477 112),Z3877⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u117 117),Z6136,(R (R (R Z1091 u81 81) u86 86) u117 117),(R (R (R Z1091 u81 81) u86 86) u117 117)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7454 u41 41) u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2864,Z5114⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R Z5455 u86 86),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1353,Z6448,Z1353,Z1353⟩,⟨Z2136,(R (R Z7777 u41 41) u105 105),Z2136,Z2136⟩,Z3184⟩,⟨⟨(R u68 Z606 68),Z5707,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1513,(R (R Z6652 u41 41) u105 105),Z1513,Z1513⟩,(R u48 Z2349 48),Z3528⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5857,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7138 u41 41) u105 105),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z4769 u86 86)⟩,⟨⟨Z1151,(R (R Z6206 u41 41) u105 105),Z1151,Z1151⟩,⟨Z1955,Z7541,Z1955,Z1955⟩,Z2958,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u68 Z174 68),Z5267,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1197,Z6302,Z1197,Z1197⟩,⟨Z1988,(R (R Z7615 u41 41) u105 105),Z1988,Z1988⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z353,(R Z5506 u86 86),Z353,Z353⟩,⟨(R Z1411 u75 75),Z6516,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2232,(R (R Z7827 u41 41) u105 105),Z2232,Z2232⟩,Z3258⟩,⟨⟨(R Z667 u73 73),Z5745,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1573 32),(R (R Z6910 u41 41) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2403 48),Z3710⟩,⟨⟨Z989,Z6032,Z989,Z989⟩,⟨Z1821,(R (R Z7274 u41 41) u105 105),Z1821,Z1821⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4910⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5309,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1244 96),Z6356,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2017,Z7674,Z2017,Z2017⟩,Z3077⟩,⟨⟨(R u9 Z465 9),Z5565,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1452 96),(R (R Z6573 u41 41) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2269 112),Z3337⟩,⟨⟨Z721,Z5792,Z721,Z721⟩,⟨(R u96 Z1607 96),(R (R Z7018 u41 41) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2437 112),Z3831⟩,⟨⟨(R u68 Z1029 68),Z6080,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z7377 u41 41) u75 75) u105 105),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2821,Z5064⟩⟩,⟨⟨⟨Z282,Z5413,Z282,Z282⟩,⟨Z1322,Z6416,Z1322,Z1322⟩,⟨(R u48 Z2047 48),(R (R Z7717 u41 41) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u9 Z516 9),Z5669,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1489,Z6620,Z1489,Z1489⟩,Z2319,Z3451⟩,⟨⟨(R Z775 u75 75),Z5830,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1653 96),(R (R Z7100 u41 41) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2481 112),Z3881⟩,⟨⟨Z1099,(R (R Z6144 u41 41) u105 105),Z1099,Z1099⟩,⟨Z1925,(R (R Z7470 u41 41) u105 105),Z1925,Z1925⟩,Z2872,Z5144⟩⟩,⟨⟨⟨Z329,(R Z5464 u86 86),Z329,Z329⟩,⟨Z1360,Z6460,Z1360,Z1360⟩,⟨(R Z2159 u41 41),(R (R Z7781 u41 41) u105 105),(R Z2159 u41 41),(R Z2159 u41 41)⟩,Z3208⟩,⟨⟨Z621,Z5720,Z621,Z621⟩,⟨Z1517,Z6668,Z1517,Z1517⟩,(R u48 Z2360 48),Z3572⟩,⟨⟨(R (R (R Z909 u2 2) u50 50) u146 146),Z5861,(R (R (R Z909 u2 2) u50 50) u146 146),(R (R (R Z909 u2 2) u50 50) u146 146)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7153 u41 41) u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2672,Z4779⟩,⟨⟨Z1163,Z6228,Z1163,Z1163⟩,⟨Z1959,(R (R Z7549 u41 41) u105 105),Z1959,Z1959⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z5211 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5280,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1206 32),Z6312,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1993,(R (R Z7636 u41 41) u105 105),Z1993,Z1993⟩,Z3032⟩,⟨⟨(R u68 Z380 68),Z5529,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1424 32),Z6536,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7832 u41 41) u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3264⟩,⟨⟨Z676,Z5750,Z676,Z676⟩,⟨(R u32 Z1578 32),Z6947,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2408 48),Z3758⟩,⟨⟨(R Z1010 u4 4),Z6048,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1843 u4 4),(R Z7296 u75 75),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R (R (R Z2783 u86 86) u114 114) u117 117),Z4926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5359,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1255,(R (R Z6374 u41 41) u105 105),Z1255,Z1255⟩,⟨Z2021,Z7696,Z2021,Z2021⟩,Z3103⟩,⟨⟨Z475,Z5581,Z475,Z475⟩,⟨Z1466,Z6584,Z1466,Z1466⟩,(R u112 Z2279 112),Z3393⟩,⟨⟨Z736,Z5812,Z736,Z736⟩,⟨(R u32 Z1631 32),Z7025,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u48 Z2462 48),Z3860⟩,⟨⟨Z1037,Z6100,Z1037,Z1037⟩,⟨Z1871,(R (R (R Z7381 u41 41) u75 75) u105 105),Z1871,Z1871⟩,(R (R Z2834 u115 115) u117 117),Z5071⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z5417,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1335,(R (R Z6422 u41 41) u105 105),Z1335,Z1335⟩,⟨(R u112 Z2061 112),(R (R Z7748 u41 41) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3163⟩,⟨⟨(R u9 Z524 9),Z5684,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1502,(R (R Z6633 u41 41) u105 105),Z1502,Z1502⟩,Z2337,Z3456⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5834,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z7120,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2485 112),Z4742⟩,⟨⟨Z1104,Z6160,Z1104,Z1104⟩,⟨Z1931,(R (R Z7494 u41 41) u105 105),Z1931,Z1931⟩,(R u121 (R u113 Z2921 113) 121),Z5160⟩⟩,⟨⟨⟨Z334,(R Z5478 u86 86),Z334,Z334⟩,⟨Z1375,Z6472,Z1375,Z1375⟩,⟨Z2178,(R (R Z7800 u41 41) u105 105),Z2178,Z2178⟩,Z3223⟩,⟨⟨Z628,Z5726,Z628,Z628⟩,⟨(R u32 Z1522 32),Z6680,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2364 48),Z3615⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114),Z5866,(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114),(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z7157 u41 41) u105 105),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R (R Z2676 u114 114) u115 115),(R Z4812 u86 86)⟩,⟨⟨Z1175,(R Z6254 u75 75),Z1175,Z1175⟩,⟨Z1968,(R (R Z7581 u41 41) u105 105),Z1968,Z1968⟩,Z2984,Z5230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5253,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1187,(R (R (R Z6268 u41 41) u75 75) u105 105),Z1187,Z1187⟩,⟨Z1973,(R (R Z7598 u41 41) u105 105),Z1973,Z1973⟩,Z2999⟩,⟨⟨Z345,(R Z5487 u86 86),Z345,Z345⟩,⟨Z1383,Z6488,Z1383,Z1383⟩,⟨(R Z2184 u105 105),(R (R Z7819 u41 41) u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3235⟩,⟨⟨Z646,Z5733,Z646,Z646⟩,⟨(R u32 Z1534 32),Z6700,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2385 112),Z3620⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5872,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7231 u41 41) u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2748,Z4850⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5298,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u32 Z1216 32),(R (R Z6324 u41 41) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2006,(R (R Z7660 u41 41) u105 105),Z2006,Z2006⟩,Z3052⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5541,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1432 32),Z6548,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2249 48),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z697,Z5760,Z697,Z697⟩,⟨(R u96 Z1600 96),Z6984,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2430 112),Z3763⟩,⟨⟨(R u68 Z1018 68),Z6059,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z7336 u41 41) u75 75) u105 105),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2796,Z5007⟩⟩,⟨⟨⟨Z262,Z5376,Z262,Z262⟩,⟨Z1281,Z6392,Z1281,Z1281⟩,⟨Z2027,Z7708,Z2027,Z2027⟩,Z3115⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5603,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1481,(R (R Z6601 u41 41) u105 105),Z1481,Z1481⟩,Z2295,Z3401⟩,⟨⟨Z741,Z5823,Z741,Z741⟩,⟨(R u96 Z1646 96),(R Z7057 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2474 112),Z3873⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6120,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1901,(R (R Z7437 u41 41) u105 105),Z1901,Z1901⟩,Z2840,Z5104⟩⟩,⟨⟨⟨Z309,(R Z5430 u86 86),Z309,Z309⟩,⟨Z1347,Z6436,Z1347,Z1347⟩,⟨(R u112 Z2073 112),(R (R Z7753 u41 41) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3180⟩,⟨⟨(R Z590 u4 4),Z5704,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1509,(R (R Z6640 u41 41) u105 105),Z1509,Z1509⟩,Z2345,Z3512⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5854,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7127,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2647,Z4760⟩,⟨⟨Z1121,Z6186,Z1121,Z1121⟩,⟨Z1951,(R (R Z7524 u41 41) u105 105),Z1951,Z1951⟩,(R u121 (R u113 Z2937 113) 121),Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5264,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R Z6284 u75 75),Z1194,Z1194⟩,⟨Z1977,(R (R Z7612 u41 41) u105 105),Z1977,Z1977⟩,Z3018⟩,⟨⟨Z349,(R Z5502 u86 86),Z349,Z349⟩,⟨(R Z1407 u75 75),(R (R Z6506 u41 41) u105 105),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2208,(R (R Z7824 u41 41) u105 105),Z2208,Z2208⟩,Z3254⟩,⟨⟨Z660,Z5742,Z660,Z660⟩,⟨(R u96 Z1549 96),Z6887,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2389 112),Z3660⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5938,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1818,(R (R Z7265 u41 41) u105 105),Z1818,Z1818⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5305,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z6340,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,(R (R Z7670 u41 41) u105 105),Z2014,Z2014⟩,Z3066⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5562,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1446 96),Z6564,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2259 48),Z3331⟩,⟨⟨Z714,Z5785,Z714,Z714⟩,⟨(R u96 Z1604 96),(R (R Z7009 u41 41) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2434 112),Z3828⟩,⟨⟨(R u68 Z1025 68),(R (R Z6074 u41 41) u105 105),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1856,(R (R (R Z7355 u41 41) u75 75) u105 105),Z1856,Z1856⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5056⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5405,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1307,Z6404,Z1307,Z1307⟩,⟨(R u48 Z2041 48),(R (R Z7714 u41 41) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5658,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1485,Z6610,Z1485,Z1485⟩,Z2311,Z3436⟩,⟨⟨(R Z771 u75 75),Z5827,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1650 96),(R (R Z7075 u41 41) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2478 112),Z3878⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u117 117),Z6138,(R (R (R Z1093 u81 81) u86 86) u117 117),(R (R (R Z1093 u81 81) u86 86) u117 117)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7461 u41 41) u105 105),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2865,Z5139⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z5459 u86 86),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1355,Z6452,Z1355,Z1355⟩,⟨Z2154,(R (R Z7778 u41 41) u105 105),Z2154,Z2154⟩,Z3189⟩,⟨⟨(R Z614 u75 75),Z5712,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1514,Z6656,Z1514,Z1514⟩,(R u48 Z2350 48),Z3533⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5858,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7145 u41 41) u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4773⟩,⟨⟨Z1152,(R (R Z6208 u41 41) u105 105),Z1152,Z1152⟩,⟨Z1956,(R (R Z7546 u41 41) u105 105),Z1956,Z1956⟩,Z2959,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u68 Z175 68),Z5272,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1198,Z6304,Z1198,Z1198⟩,⟨Z1989,(R (R Z7616 u41 41) u105 105),Z1989,Z1989⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z377,(R Z5507 u86 86),Z377,Z377⟩,⟨(R u32 Z1418 32),Z6520,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2236 u105 105),(R (R Z7828 u41 41) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3260⟩,⟨⟨(R Z669 u73 73),Z5746,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1574 32),(R (R (R Z6925 u41 41) u75 75) u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2404 48),Z3715⟩,⟨⟨Z990,(R Z6040 u75 75),Z990,Z990⟩,⟨Z1824,(R (R Z7275 u41 41) u105 105),Z1824,Z1824⟩,Z2774,Z4912⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5311,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1245 96),Z6360,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,(R (R Z7690 u41 41) u105 105),Z2018,Z2018⟩,Z3078⟩,⟨⟨(R u9 Z469 9),Z5574,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1456 96),(R (R Z6575 u41 41) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2273 112),Z3339⟩,⟨⟨Z723,Z5794,Z723,Z723⟩,⟨(R u96 Z1608 96),(R (R Z7019 u41 41) u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2456 48),Z3832⟩,⟨⟨Z1030,Z6084,Z1030,Z1030⟩,⟨(R u68 Z1860 68),(R (R (R Z7378 u41 41) u75 75) u105 105),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2822,Z5065⟩⟩,⟨⟨⟨Z288,Z5414,Z288,Z288⟩,⟨Z1325,Z6418,Z1325,Z1325⟩,⟨(R u48 Z2048 48),Z7718,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3141⟩,⟨⟨Z518,Z5674,Z518,Z518⟩,⟨Z1497,Z6624,Z1497,Z1497⟩,Z2330,Z3452⟩,⟨⟨Z777,Z5831,Z777,Z777⟩,⟨(R u96 Z1654 96),Z7107,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2482 112),Z3885⟩,⟨⟨Z1100,Z6148,Z1100,Z1100⟩,⟨Z1927,(R (R Z7471 u41 41) u105 105),Z1927,Z1927⟩,Z2890,Z5145⟩⟩,⟨⟨⟨Z330,(R Z5473 u86 86),Z330,Z330⟩,⟨Z1369,Z6462,Z1369,Z1369⟩,⟨Z2162,(R (R Z7797 u41 41) u105 105),Z2162,Z2162⟩,Z3210⟩,⟨⟨Z622,Z5721,Z622,Z622⟩,⟨Z1518,Z6672,Z1518,Z1518⟩,(R u48 Z2361 48),Z3589⟩,⟨⟨(R (R (R Z930 u66 66) u81 81) u86 86),Z5862,(R (R (R Z930 u66 66) u81 81) u86 86),(R (R (R Z930 u66 66) u81 81) u86 86)⟩,⟨Z1765,(R (R Z7154 u41 41) u105 105),Z1765,Z1765⟩,Z2673,(R Z4799 u86 86)⟩,⟨⟨Z1164,(R Z6240 u75 75),Z1164,Z1164⟩,⟨Z1960,(R (R Z7550 u41 41) u105 105),Z1960,Z1960⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z5213 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5284,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1209 32),Z6320,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1994,Z7642,Z1994,Z1994⟩,Z3035⟩,⟨⟨Z382,Z5534,Z382,Z382⟩,⟨(R u32 Z1425 32),Z6540,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2240 u75 75),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z678,Z5751,Z678,Z678⟩,⟨(R u32 Z1580 32),Z6951,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2410 48),Z3759⟩,⟨⟨(R Z1014 u4 4),Z6052,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1844 u4 4),(R (R (R Z7300 u41 41) u75 75) u105 105),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R (R (R Z2785 u86 86) u114 114) u117 117),Z4928⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5360,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u9 Z1257 9),(R (R Z6375 u41 41) u105 105),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2022,Z7697,Z2022,Z2022⟩,Z3104⟩,⟨⟨Z497,Z5582,Z497,Z497⟩,⟨Z1471,Z6588,Z1471,Z1471⟩,(R u112 Z2280 112),Z3394⟩,⟨⟨Z737,Z5813,Z737,Z737⟩,⟨(R u32 Z1642 32),(R Z7037 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2465 48),Z3861⟩,⟨⟨Z1042,Z6102,Z1042,Z1042⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z7382 u41 41) u75 75) u105 105),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2835 u115 115) u117 117),Z5072⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z5422 u86 86),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1336,(R (R Z6423 u41 41) u105 105),Z1336,Z1336⟩,⟨(R u112 Z2064 112),(R (R Z7749 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3164⟩,⟨⟨(R u9 Z525 9),Z5694,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1503,(R (R Z6636 u41 41) u105 105),Z1503,Z1503⟩,Z2341,Z3458⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5836,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),(R (R Z7121 u41 41) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2487 112),Z4745⟩,⟨⟨Z1105,Z6164,Z1105,Z1105⟩,⟨Z1932,Z7504,Z1932,Z1932⟩,(R u121 (R u113 Z2924 113) 121),Z5164⟩⟩,⟨⟨⟨Z336,(R Z5479 u86 86),Z336,Z336⟩,⟨Z1376,Z6474,Z1376,Z1376⟩,⟨Z2179,(R (R Z7801 u41 41) u105 105),Z2179,Z2179⟩,Z3228⟩,⟨⟨(R u9 Z630 9),Z5727,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1523 32),Z6684,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2375 112),Z3616⟩,⟨⟨Z936,Z5867,Z936,Z936⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R Z7181 u41 41) u75 75) u105 105),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R (R Z2677 u114 114) u115 115),Z4817⟩,⟨⟨Z1178,(R Z6260 u75 75),Z1178,Z1178⟩,⟨Z1969,(R (R Z7590 u41 41) u105 105),Z1969,Z1969⟩,Z2985,Z5242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25093 ok25093)
