import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s40112 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3457321) (lf 1108015258624950298) (lf 1204357)) (node (lf 10920724715757726105608) (lf 6863008536317934354460) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125907840344261) (lf 882794047180668942) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832738461) (lf 6567788564747913576460) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828892453707908) (lf 3473755) (lf 7453376416366379712562) (lf 918828892453707908)) (node (lf 3288719377) (lf 8855364983772758523934) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323595) (lf 108862456250394) (lf 130306155323595) (lf 130306155323595)) (node (lf 16174882985) (lf 6567779558648170446862) (lf 16174882985) (lf 16174882985))) (node (node (lf 7822230220957885309074) (lf 963877534855512118) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633258023) (lf 9150539922645040398388) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410819158163) (lf 1157540566243360838) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 6567779561946705330196) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 7895909108658213191704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 9372063014101892137072) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 8707610875103090622472) (lf 1777753) (lf 1777753)) (node (lf 17114816759) (lf 7305712376390724501526) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 22541666230281) (lf 3424567) (lf 7305793448880598712356) (lf 22541666230281)) (node (lf 12416524425) (lf 8043699236229295472668) (lf 12416524425) (lf 12416524425)) (node (lf 117661167575234) (lf 1125988427059118094) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967038159) (lf 8707745985290935238668) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187857) (lf 3408241) (lf 9076689904751377694788) (lf 1187857)) (node (lf 16174686377) (lf 9297969753449839362088) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 891802896977936420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788193594314162220) (lf 7231925395697705566222) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 100615985504407) (lf 5756068777307456864272) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418983) (lf 9371900852629469298742) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704818709) (lf 1157562557281550418) (lf 5704818709) (lf 5704818709)) (node (lf 1144050661371822262) (lf 7748434233061047418900) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52228882882575) (lf 9297915701458217795608) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091053) (lf 88519813054472) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 9076707886164538376200) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 9076707893861119770646) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294115631236) (lf 3342661) (lf 9076743930354720194596) (lf 900812294115631236)) (node (lf 11879686285) (lf 6862972508620426952734) (lf 11879686285) (lf 11879686285)) (node (lf 14564270279) (lf 945844442366623764) (lf 14564270279) (lf 14564270279)) (node (lf 1810649) (lf 6051198666989325418510) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 9224317901636362715206) (lf 7674638256168252833928)) (node (lf 133603213598867) (lf 8043735273822407524396) (lf 133603213598867) (lf 133603213598867)) (node (lf 113813078204559) (lf 909818392851595302) (lf 113813078204559) (lf 113813078204559)) (node (lf 17047617710) (lf 9076689875064563744782) (lf 17047617710) (lf 17047617710))) (node (node (lf 48929945346057) (lf 7379409277394614468624) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120639543) (lf 9298140900131284402234) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 7231763262812585050120) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702429936701104186) (lf 9076707892761608142868) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 270353) (lf 9298275989428408090648) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 1125988426656464904) (lf 12819226783) (lf 12819226783)) (node (lf 67626072629275) (lf 5534689831825006821388) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326229) (lf 882796790993436698) (lf 3326229) (lf 3326229)))) (node (node (node (lf 24740957921293) (lf 3539277) (lf 7748524314949199642662) (lf 24740957921293)) (node (lf 11879702695) (lf 7896026205547059920926) (lf 11879702695) (lf 11879702695)) (node (lf 119860593516738) (lf 909815645481811990) (lf 119860593516738) (lf 119860593516738)) (node (lf 1876133) (lf 7453160223793056235534) (lf 1876133) (lf 1876133))) (node (node (lf 1243039680132513813) (lf 3539327) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 103915996995733) (lf 9297978767246163886132) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448521) (lf 1107983375673507890) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 7453160227091591118868) (lf 16577880243) (lf 16577880243))) (node (node (lf 32437673631771) (lf 7527109330774125920272) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9372081008709192351820) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 747672307484540936) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615725) (lf 6567779563046216957974) (lf 8389615725) (lf 8389615725))) (node (node (lf 1026915284316102788) (lf 9371657643955939688476) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105529) (lf 1157532865769537548) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 7453160222693544607756) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 945863679390810138) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9463472261) (lf 3457325) (lf 7231871364596804927524) (lf 9463472261)) (node (lf 101716168335525) (lf 9371765730346996776988) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 909805195020738574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 7748380185467472363532) (lf 6376087639) (lf 6376087639))) (node (node (lf 25840603766799) (lf 3408225) (lf 9224263847445717893170) (lf 25840603766799)) (node (lf 7583703085) (lf 8855419026968287068190) (lf 7583703085) (lf 7583703085)) (node (lf 112713566560397) (lf 115459526115354) (lf 112713566560397) (lf 112713566560397)) (node (lf 131956697792680) (lf 7748371179367729233934) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 1237015) (lf 981894683016511560) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9372026952319524274228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605092909203) (lf 1157540566511796298) (lf 133605092909203) (lf 133605092909203)) (node (lf 8523800631) (lf 7748371182666264117268) (lf 8523800631) (lf 8523800631))) (node (node (lf 121508719730837) (lf 6641539518842936737816) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107765) (lf 141301337702433) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 7453286321284087955464) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 9076599807470062682134) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188972293469110281) (lf 3375425) (lf 9076680879959936892964) (lf 1188972293469110281)) (node (lf 1425580) (lf 8043735265026314502172) (lf 1425580) (lf 1425580)) (node (lf 48933166964805) (lf 88520618360852) (lf 48933166964805) (lf 48933166964805)) (node (lf 14966972575) (lf 7748524300655548481548) (lf 14966972575) (lf 14966972575))) (node (node (lf 82209907356971112272592904) (lf 3506545) (lf 9224281871739832057924) (lf 82209907356971112272592904)) (node (lf 1378133375436881971) (lf 8043618178033072422952) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 44535523139655) (lf 1062939682818326564) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307497500845) (lf 8707664921597154050062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 7379382255796850196496) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 9371927874227233570870) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 1157562559697469558) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929))) (node (node (lf 105014031999119) (lf 7822230218754297856024) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341791) (lf 801729253485199368) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 5534662810227242549260) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 9224317875248083648534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221197) (lf 3424585) (lf 7453286337776762372134) (lf 221197)) (node (lf 15906218149) (lf 9150368773764572102686) (lf 15906218149) (lf 15906218149)) (node (lf 119310502109321) (lf 1157562553120800788) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 7305577264003856629774) (lf 1777873) (lf 1777873))) (node (node (lf 12013723795) (lf 3187075) (lf 9076743951245441122378) (lf 12013723795)) (node (lf 1089973376486105234) (lf 7379508373079091216430) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14966972615) (lf 1107976778603741222) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 9076707889463073259534) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 8855148803294062952464) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 9372081006510169096264) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470487) (lf 9076437670186895654920) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067229371) (lf 9224317874148572020756) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319057) (lf 6420178592157042720796) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 725160913262510092) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 6567707499954620760076) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375385) (lf 1062940778772611098) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95117487743109) (lf 3195219) (lf 7748542329347709157414) (lf 95117487743109)) (node (lf 11879702671) (lf 9297978755151535980574) (lf 11879702671) (lf 11879702671)) (node (lf 51132458688581) (lf 1157554856673509398) (lf 51132458688581) (lf 51132458688581)) (node (lf 974919) (lf 9224047654872394416142) (lf 974919) (lf 974919))) (node (node (lf 99516339626131) (lf 981891931620196380) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 9297996781644673400884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948557) (lf 945863684692525124) (lf 16174948557) (lf 16174948557)) (node (lf 1126035163082014898) (lf 9224047658170929299476) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 50031738724379) (lf 7822338300747308433424) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624193450035) (lf 8855419056655101018196) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116164807) (lf 909801896485797896) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8707601875600417259542) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691323431) (lf 7527046286976412385308) (lf 3691323431) (lf 3691323431)) (node (lf 9445588753034933305504) (lf 1107974028415385612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 801717702841548812) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 909835981346619418) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 10000375941) (lf 3326257) (lf 8707610890496253411364) (lf 10000375941)) (node (lf 12416524455) (lf 8043618171436002656284) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172895966150788) (lf 945844441963970574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604055) (lf 7231925394598193938444) (lf 8523604055) (lf 8523604055))) (node (node (lf 43433863667727) (lf 3514795) (lf 9224281861844227407922) (lf 43433863667727)) (node (lf 91882494582086001678942224) (lf 9150666011339979096094) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724033677) (lf 135250735710234) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 6567788565847425204238) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 963886881576763476) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 9297996782744185028662) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929206032956583854226) (lf 1126010968322555978) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775538359) (lf 7305658332095684329492) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8117414157133615890572) (lf 7822131139562495524888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107381) (lf 725156514947497992) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 8707745983091911983112) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 9224254824853300346902) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 8707755005684329529380) (lf 92918464454789)) (node (lf 59926672416805) (lf 9298140883638609985564) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101460469257547055112) (lf 801729254290505748) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1056861) (lf 7748542315054057996300) (lf 1056861) (lf 1056861))) (node (node (lf 79724190736521) (lf 3277173) (lf 9076861041537218084932) (lf 79724190736521)) (node (lf 102816619602099) (lf 7822230229749414133804) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300615) (lf 1157562554194542628) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080994217999302828) (lf 7453367389375915655182) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 963870386017198226) (lf 6198808649475800924176) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925142) (lf 8043681238323460374586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 7231754255613330292744) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130745) (lf 9076680871163843870740) (lf 16712130745) (lf 16712130745))) (node (node (lf 999887088878010510) (lf 9371765728147973521432) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8523341855) (lf 909801896485855240) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978075) (lf 6567680478356856487948) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408145) (lf 882795691481792538) (lf 3408145) (lf 3408145)))) (node (node (node (lf 614427) (lf 3162443) (lf 9224173768856100552742) (lf 614427)) (node (lf 130304007577765) (lf 7379508364282998194206) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1157515274254319638) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 9076464695083194810382) (lf 1712289) (lf 1712289))) (node (node (lf 1220629) (lf 3342715) (lf 9224480033421971603530) (lf 1220629)) (node (lf 3557187621) (lf 9298140893534214635566) (lf 3557187621) (lf 3557187621)) (node (lf 5436465169) (lf 882803394304573490) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 9224317870850037137422) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 119307280490633) (lf 7379454313390888255504) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622839) (lf 9150566957436944203852) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 6124985639985762959368) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578660539) (lf 882787994900316182) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 160531650773029) (lf 7379409283991684235292) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564833) (lf 88520081489932) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 7748299120674179547148) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 891810587452260378) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95118293049477) (lf 3342675) (lf 8707809049979369701414) (lf 95118293049477)) (node (lf 12819226767) (lf 8043618172535514284062) (lf 12819226767) (lf 12819226767)) (node (lf 59928551710733) (lf 90162369667098) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081637) (lf 882783596853805070) (lf 16712081637) (lf 16712081637))) (node (node (lf 99516071190661) (lf 1116999921246863400) (lf 99516071190661) (lf 99516071190661)) (node (lf 846776247694688404) (lf 7822338320538517733428) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16174948497) (lf 1157560357318737988) (lf 16174948497) (lf 16174948497)) (node (lf 8389304373) (lf 882786895388688404) (lf 8389304373) (lf 8389304373))) (node (node (lf 6107389979) (lf 9372026932528314974224) (lf 6107389979) (lf 6107389979)) (node (lf 12685107379) (lf 9150666042126304673878) (lf 12685107379) (lf 12685107379)) (node (lf 135804653068439) (lf 1125974681820807176) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513899808129212) (lf 7231871356900223533078) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100067236446375) (lf 8043564128240474112028) (lf 100067236446375) (lf 100067236446375)) (node (lf 1728707) (lf 725162012908371982) (lf 1728707) (lf 1728707)) (node (lf 14832853205) (lf 945832893064888332) (lf 14832853205) (lf 14832853205)) (node (lf 3260709) (lf 1126008766681628698) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 13221666949) (lf 3277107) (lf 7453286336677250744356) (lf 13221666949)) (node (lf 101716168319113) (lf 9371783744745506291740) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468220762757857351) (lf 1062927586042937358) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 9076599801972504543244) (lf 14967070935) (lf 14967070935))) (node (node (lf 113260302041231) (lf 3260781) (lf 9224480020227832070194) (lf 113260302041231)) (node (lf 16174686383) (lf 9372080983420424912926) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629901) (lf 141304022384666) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 7748380186566983991310) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1252047979033116695) (lf 1135026965952036954) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105015642841255) (lf 9150503894947532996662) (lf 105015642841255) (lf 105015642841255)) (node (lf 46734814781461) (lf 1157554860700041298) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310421687) (lf 9076545763175022510100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 52228882915351) (lf 6641584554839210524696) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058221) (lf 725160912994074632) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 7748524298456525225992) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 9076689879462610255894) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261177481) (lf 3195205) (lf 8707773020082839044132) (lf 110512261177481)) (node (lf 11068532865974057410572) (lf 7379454321087469649950) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119310502125765) (lf 1157532866306408468) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827033) (lf 8707809035685718540300) (lf 1827033) (lf 1827033))) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 9076707920249398837318) (lf 6493974569610265067656)) (node (lf 133602810945683) (lf 8043699245025388494892) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858267791) (lf 1157532867514368038) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734767) (lf 9224254820455253835790) (lf 17114734767) (lf 17114734767))) (node (node (lf 13745439023113) (lf 6198817656675055681552) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 8043708259921224646714) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 5460875831733246869512) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69827377979451) (lf 9076689878363098628116) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1318945) (lf 9298077831044803428376) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1157540562082611208) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195803) (lf 7748272099076415275020) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522833) (lf 1062939679260966938) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5167521805) (lf 3375437) (lf 8707745999584586399782) (lf 5167521805)) (node (lf 1433647) (lf 8043591150937750011934) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 1157522970835828758) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990851) (lf 6124994650483552600078) (lf 1990851) (lf 1990851))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074901) (lf 7822239241346715402292) (lf 4094074901) (lf 4094074901)) (node (lf 7583965257) (lf 945853789087875122) (lf 7583965257) (lf 7583965257)) (node (lf 16174948529) (lf 6051207677487115059220) (lf 16174948529) (lf 16174948529))) (node (node (lf 7969822190145161576596) (lf 7822230214356251344912) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416524441) (lf 9298239989218691383372) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 9224038644374604775432) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663316666) (lf 1062931982679490582) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 125905692598437) (lf 8043492070646436053020) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548449) (lf 747686058225090572) (lf 1548449) (lf 1548449)) (node (lf 1126021967399051466) (lf 6051207673089068548108) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3391773) (lf 1107983372787269658) (lf 3391773) (lf 3391773)))) (node (node (node (lf 774704907479523460) (lf 3424599) (lf 7305793456577180106802) (lf 774704907479523460)) (node (lf 12819226791) (lf 9371783745845017919518) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 91270269943834) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16711983273) (lf 1062927584632979470) (lf 16711983273) (lf 16711983273))) (node (node (lf 117110136348821) (lf 954870335466537012) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772796951) (lf 9298086853637220974644) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823505580115) (lf 909835987185123398) (lf 185823505580115) (lf 185823505580115)) (node (lf 204517484953652) (lf 1062930883167862804) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 51129237069845) (lf 6641530511643681980440) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001528610995) (lf 9150666044325327929434) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002144061571222) (lf 6567788562548890320904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093889002893577470014) (lf 8707610882799672016918) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1384489) (lf 7527082315773431414812) (lf 1384489) (lf 1384489)) (node (lf 178125984563269) (lf 1157515273717448718) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832804045) (lf 6125057699778824273932) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 1126010965704917018) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1597573) (lf 3506473) (lf 1126029657402867738) (lf 1597573)) (node (lf 10920724719606218145800) (lf 7379517370382741323804) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117111478853765) (lf 1157532865903755278) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353181) (lf 7231871351402665394188) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980976582788) (lf 3539291) (lf 7748524321546269409330) (lf 7527046286980976582788)) (node (lf 7583703087) (lf 9150512888952648220702) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082829) (lf 141300532297754) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711753897) (lf 7231862345302922264590) (lf 16711753897) (lf 16711753897))) (node (node (lf 7822230218758660702340) (lf 981891933365026870) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 9298113875234985246772) (lf 65424633258007) (lf 65424633258007)) (node (lf 133604958691475) (lf 1157554859894734918) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147447) (lf 7231862348601457147924) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736230924) (lf 8043483061248158040088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 9372081028500401651824) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 9076545756577952743432) (lf 5973401673) (lf 5973401673)) (node (lf 17114816703) (lf 7453286328980669349910) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 7453367401470543560740) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 9298077833243826683932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661570228418) (lf 1157562552718147598) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587351) (lf 9076680866765797359628) (lf 17114587351) (lf 17114587351))) (node (node (lf 9346855575561) (lf 3441009) (lf 9224263857341322543172) (lf 9346855575561)) (node (lf 16174686353) (lf 7379517376979811090472) (lf 16174686353) (lf 16174686353)) (node (lf 8707854107422429315212) (lf 909817295487451172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639378441399271468) (lf 7305712371992677990414) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118209782161559) (lf 5829855753602429288464) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 9371909859828724056118) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762089264516544363790356) (lf 1157560360003092588) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117028513516011702) (lf 8707664924895688933396) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52231030431767) (lf 7379472332187444281368) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091037) (lf 738678858701897736) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 9224281838754483224584) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 9224281846451064619030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652502148) (lf 3162439) (lf 9224317882944665042980) (lf 900812294652502148)) (node (lf 15906250925) (lf 7600842271570151194654) (lf 15906250925) (lf 15906250925)) (node (lf 13490512009) (lf 1157540562887917588) (lf 13490512009) (lf 13490512009)) (node (lf 1810641) (lf 6124985643284297842702) (lf 1810641) (lf 1810641))) (node (node (lf 10134659219) (lf 3506553) (lf 9076861042636729712710) (lf 10134659219)) (node (lf 837769598330101906) (lf 9298140892434703007788) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14966972619) (lf 1157536166049300518) (lf 14966972619) (lf 14966972619)) (node (lf 16107815086) (lf 9224263827654508593166) (lf 16107815086) (lf 16107815086))) (node (node (lf 84628054252200188107210772) (lf 7600770206279531741200) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 9371927876426256826426) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 7453124191697502322696) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702428837122097210) (lf 9224281845351552991252) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319071) (lf 9372080980121890029592) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 1157562552315494408) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357895706) (lf 666609712409772044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 891803990382395418) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42333143965709) (lf 3440975) (lf 8707755006783841157158) (lf 42333143965709)) (node (lf 11879702671) (lf 8043600158137004769310) (lf 11879702671) (lf 11879702671)) (node (lf 1679437) (lf 1157536164975558678) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 7748308128972945932302) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321931657363) (lf 981891930814890000) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 9371765743541136310324) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948559) (lf 1157560356110778418) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 7748308132271480815636) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859676187) (lf 8043618164838932889616) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064487963) (lf 9372081009808703979598) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631495) (lf 801715503818293256) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615709) (lf 7305649325995941199894) (lf 8389615709) (lf 8389615709))) (node (node (lf 1026919682362613892) (lf 7379454319987958022172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1450145) (lf 891801246301208588) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 7748308127873434304524) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 1062957271447273498) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 10000343173) (lf 3506477) (lf 7305658340891777351716) (lf 10000343173)) (node (lf 92919941079177) (lf 7527109337371195686940) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 909815644944941070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 8707610877302113878028) (lf 6376087631) (lf 6376087631))) (node (node (lf 43432789811215) (lf 3440993) (lf 7748542335944778924082) (lf 43432789811215)) (node (lf 3288670225) (lf 9150566932148176764958) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629963) (lf 141301337702426) (lf 130306960629963) (lf 130306960629963)) (node (lf 136354744303784) (lf 8707601871202370748430) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 30238650343447) (lf 954875284275494988) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 9372062981116543303732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206034056162730178) (lf 1107996569813041226) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69826975031351) (lf 9076536755975767752724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 846764701413179532) (lf 6862900447727854010392) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4094009373) (lf 141303082745889) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 7305793433487435923464) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 7305793441184017317910) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989885655154697) (lf 3408193) (lf 9224254832549881741348) (lf 1188989885655154697)) (node (lf 1523884) (lf 8043744272225569259548) (lf 1523884) (lf 1523884)) (node (lf 40136939708425) (lf 738678859507204116) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587295) (lf 8707754992490189996044) (lf 17114587295) (lf 17114587295))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 8707809066472044118084) (lf 82209907429036952849072140)) (node (lf 168228903354419) (lf 7822320299542938452008) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232104534087) (lf 1157554857613033508) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104127393965) (lf 9076599803072016171022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782210711) (lf 7895891089861657165840) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 9372026953419035902006) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330785941) (lf 5239505895649074839560) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147449) (lf 7453367392674450538516) (lf 8121147449) (lf 8121147449))) (node (node (lf 122606218043535) (lf 7896017195049270280216) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 882794046778015752) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278219) (lf 639588114645499916) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178761) (lf 9224480004834669281302) (lf 3178761) (lf 3178761)))) (node (node (node (lf 614413) (lf 3457353) (lf 7748434242956652068902) (lf 614413)) (node (lf 12684992653) (lf 9297942726354516951070) (lf 12684992653) (lf 12684992653)) (node (lf 13490495625) (lf 88520752578582) (lf 13490495625) (lf 13490495625)) (node (lf 2105561) (lf 7453151216593801478158) (lf 2105561) (lf 2105561))) (node (node (lf 14161207443) (lf 3219847) (lf 9224317903835385970762) (lf 14161207443)) (node (lf 1089973376620322962) (lf 8043618181331607306286) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13893165199) (lf 1157560355305472038) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200706640) (lf 9224281842053018107918) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 101715094462601) (lf 9150296708473952649232) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 8043735291414593568844) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 9224011622776840503304) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 738672804676976662) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1351717) (lf 6641539521041959993372) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 1157506477490077708) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 1107976775717404698) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95118293082253) (lf 3227987) (lf 8707773021182350671910) (lf 95118293082253)) (node (lf 12819226791) (lf 9371765731446508404766) (lf 12819226791) (lf 12819226791)) (node (lf 59928551710789) (lf 1157560354231730198) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 738668406630465550) (lf 974887) (lf 974887))) (node (node (lf 117108525670547) (lf 981891931754414110) (lf 117108525670547) (lf 117108525670547)) (node (lf 846777897163571364) (lf 7822320306140008218676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14027432081) (lf 1157540566109143108) (lf 14027432081) (lf 14027432081)) (node (lf 8389599317) (lf 738671705165348884) (lf 8389599317) (lf 8389599317))) (node (node (lf 3959676955) (lf 8043699229632225706000) (lf 3959676955) (lf 3959676955)) (node (lf 67624193450011) (lf 9298140914424935563348) (lf 67624193450011) (lf 67624193450011)) (node (lf 118211661586583) (lf 945830694041632776) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910172) (lf 9076536757075279380502) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3691372583) (lf 8043555121041219354652) (lf 3691372583) (lf 3691372583)) (node (lf 1614019) (lf 1157562552583929868) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 882782497342177292) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 945864778902454298) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 11074117765) (lf 3162419) (lf 9076545771971115532324) (lf 11074117765)) (node (lf 11342766217) (lf 8855274910680699322396) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 1157540562485264398) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 7305712370893166362636) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198713999) (lf 3539297) (lf 8707809056576439468082) (lf 113811198713999)) (node (lf 11879702701) (lf 9298239963929923944478) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 135248588226586) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 7231871352502177021966) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252030385236410391) (lf 981901280086278228) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206034056095482002) (lf 1126010966175072330) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204444672215) (lf 7453232284685629177876) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302559) (lf 8043492068447412797464) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 1157502079175065608) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 9076680864566774104072) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 7453376400973216923670) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 9076689887159191650340) (lf 110510650499205)) (node (lf 59927477723173) (lf 9371927859933582409756) (lf 59927477723173) (lf 59927477723173)) (node (lf 12101460473106039095304) (lf 882786895388745748) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 729169) (lf 8707773006888699510796) (lf 729169) (lf 729169))) (node (node (lf 114908697059465) (lf 3309941) (lf 9224434994127162933316) (lf 114908697059465)) (node (lf 100617462112403) (lf 9371765739143089799212) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448523) (lf 801732003941990438) (lf 14027448523) (lf 14027448523)) (node (lf 1135039063399170220) (lf 7748515294555805351950) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 963870386419859607) (lf 6862891436130552741904) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9076626847213796245654) (lf 8043699252721969889338) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 7453115184498247565320) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315055288) (lf 7453376399873705295892) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 999903581619609750) (lf 8043618169236979400728) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325111) (lf 909815644542287880) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905995) (lf 7231763265011608305676) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440913) (lf 891802890870751258) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1197998184555724812) (lf 3244363) (lf 7305793449980110340134) (lf 1197998184555724812)) (node (lf 130304812884133) (lf 7600869293167915466782) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 747686058896179222) (lf 5302231115) (lf 5302231115)) (node (lf 9445732885817342951584) (lf 9224038647673139658766) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 29139004497941) (lf 3391869) (lf 9224435001823744327762) (lf 29139004497941)) (node (lf 3557187605) (lf 9372080992216517935150) (lf 3557187605) (lf 3557187605)) (node (lf 5436448841) (lf 891810593559330866) (lf 5436448841) (lf 5436448841)) (node (lf 1974509) (lf 9076861011850404134926) (lf 1974509) (lf 1974509))) (node (node (lf 119309428007049) (lf 8043537100045640073232) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622761) (lf 9298140910026889052236) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 7231790284410349322248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138005018534075) (lf 891795194289274902) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 160532187643941) (lf 7600770212876601507868) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105535) (lf 141296639623180) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675210) (lf 8707529812508821061644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 909824986230177818) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112710479093893) (lf 3391829) (lf 9076743931454231822374) (lf 112710479093893)) (node (lf 1564847) (lf 8855274911780210950174) (lf 1564847) (lf 1564847)) (node (lf 59928820162629) (lf 90170758299674) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175112393) (lf 891790796242763790) (lf 16175112393) (lf 16175112393))) (node (node (lf 117108257235077) (lf 981891932693938220) (lf 117108257235077) (lf 117108257235077)) (node (lf 846777897163456660) (lf 9298077846437966217268) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 1126007669787672644) (lf 1728595) (lf 1728595)) (node (lf 204517485248596) (lf 891794094777647124) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 10404369013426501156891) (lf 9372080975723843518480) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001394393267) (lf 9372026971011221946454) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804116066455) (lf 6125057697579801018376) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060608667254972) (lf 7305658333195195957270) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 11678318759) (lf 6715425576528734748700) (lf 11678318759) (lf 11678318759)) (node (lf 1613893) (lf 1157507577135939598) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1062926485121351692) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 945866977925742618) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221798021) (lf 3309875) (lf 7748434241857140441124) (lf 13221798021)) (node (lf 12416524453) (lf 7527172387765978988572) (lf 12416524453) (lf 12416524453)) (node (lf 118211393167559) (lf 1157554856136638478) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 9224173754562449391628) (lf 14967070927) (lf 14967070927))) (node (node (lf 113261375783055) (lf 3309933) (lf 7453376426261984362564) (lf 113261375783055)) (node (lf 11879686313) (lf 7379508369780556333096) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 747687708901818404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441600868428) (lf 8707610878401625505806) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 87421443301523) (lf 1144034165206794330) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642841239) (lf 9298077847537477845046) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933397) (lf 1108000967859552338) (lf 5704933397) (lf 5704933397)) (node (lf 135805995245751) (lf 9224119715764967358484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 34636696870927) (lf 6862945483724127797272) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058205) (lf 1157506477221642248) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 9076689871766028861448) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 9224263832052555104278) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 9076707901557701165092) (lf 110512261243017)) (node (lf 11068532865973856010252) (lf 7895963155152276619294) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490512069) (lf 891801246838079508) (lf 13490512069) (lf 13490512069)) (node (lf 1827025) (lf 9224317869750525509644) (lf 1827025) (lf 1827025))) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 9224281872839343685702) (lf 7674566190327676371080)) (node (lf 102816619585683) (lf 9150503889449974857772) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448463) (lf 891803996489564198) (lf 14027448463) (lf 14027448463)) (node (lf 16174932143) (lf 7453376396575170412558) (lf 16174932143) (lf 16174932143))) (node (node (lf 31337759301653) (lf 6420178585559972954128) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 8043744288718243676218) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 639585915622244360) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727731871803) (lf 9224263830953043476500) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 8043735262827291246616) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 1157554855733985288) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 8707502790911056789516) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178773) (lf 1107975676205760538) (lf 3178773) (lf 3178773)))) (node (node (node (lf 3020136461) (lf 3391821) (lf 9076680881059448520742) (lf 3020136461)) (node (lf 11142112670088899641358) (lf 8855247890182446678046) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 981897982156300482) (lf 882794047717539862) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16242213058) (lf 6567716508253387145230) (lf 16242213058) (lf 16242213058))) (node (node (lf 1243022086335823893) (lf 3383707) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3557072917) (lf 7896026217641687826484) (lf 3557072917) (lf 3557072917)) (node (lf 5436416017) (lf 1157540564901183538) (lf 5436416017) (lf 5436416017)) (node (lf 16175177905) (lf 6124994653782087483412) (lf 16175177905) (lf 16175177905))) (node (node (lf 7969822190145161576584) (lf 9297969740255699828752) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622825) (lf 9372026965513663807564) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 675614712641273864) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135045111048782010) (lf 1107967979624284182) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 99517145063557) (lf 8855148809891132719132) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105533) (lf 1157516373094875148) (lf 2105533) (lf 2105533)) (node (lf 1126020867820241098) (lf 6124994649384040972300) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3440925) (lf 1125997771565187098) (lf 3440925) (lf 3440925)))) (node (node (node (lf 918820095555379332) (lf 3539287) (lf 7453367409167124955186) (lf 918820095555379332)) (node (lf 11745419407) (lf 7896107270340352737310) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 141298384551962) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369576617) (lf 1107963581577773070) (lf 15369576617) (lf 15369576617))) (node (node (lf 117110136283269) (lf 981891933230809140) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 7896161325630509187124) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505596499) (lf 909835985037639750) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023543) (lf 1107966880112656404) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 6715317487938654404632) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16845889723) (lf 9298239996915272777818) (lf 16845889723) (lf 16845889723)) (node (lf 9076770979996205891734) (lf 7231871349203642138632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186634616894) (lf 9076545764274534137878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 22542605918217) (lf 7822230220953321111580) (lf 22542605918217) (lf 22542605918217)) (node (lf 178126521434181) (lf 747686058359308302) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353237) (lf 7305649320498383061004) (lf 16980353237) (lf 16980353237)) (node (lf 3309863) (lf 1062964968028782618) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1597587) (lf 3522857) (lf 1126035154961088538) (lf 1597587)) (node (lf 10920724719606218129416) (lf 7896026204447548293148) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125908377247941) (lf 891801246435426318) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298154428528259072156) (lf 7305658327697637818380) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 1171471) (lf 3318163) (lf 8707755013380910923826) (lf 1171471)) (node (lf 3288703017) (lf 9298086841542593069086) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849541) (lf 111061479538714) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355549839560) (lf 7305649321597894688782) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 7822230220957683957892) (lf 1144021519950659638) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 9298122882434240004148) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 1107994370789785670) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 7305649324896429572116) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 103914386137229) (lf 6198817661073102192664) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107771) (lf 9372081032898448162936) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 9224119709167897591816) (lf 5973401625) (lf 5973401625)) (node (lf 17114783967) (lf 7748434234160559046678) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 40134926016521) (lf 3506491) (lf 7748515306650433257508) (lf 40134926016521)) (node (lf 12550791341) (lf 9371864809538799108124) (lf 12550791341) (lf 12550791341)) (node (lf 1646665) (lf 725162013311025172) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 9224254819355742208012) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361882121) (lf 3457393) (lf 7748542345840383574084) (lf 44531361882121)) (node (lf 8855234388183685070992) (lf 9371765736944066543656) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8707854109071898083468) (lf 945846092506480676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 7453286324582622838798) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 6641512492847125954576) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 8855419040162426601526) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 1126029660020228204) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371592886) (lf 9076599806370551054356) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798350) (lf 6715425574329711493144) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 747686057956655112) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 9224317867551502254088) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 8707809041183276679190) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 7231925408891845099558) (lf 900812294652559497)) (node (lf 12684992677) (lf 8043564129339985739806) (lf 12684992677) (lf 12684992677)) (node (lf 14027399365) (lf 1157554856539291668) (lf 14027399365) (lf 14027399365)) (node (lf 2105565) (lf 6567707501054132387854) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 3539321) (lf 9224480031222948347974) (lf 12013707411)) (node (lf 1089973376620331187) (lf 9372026947921477763116) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609439694991) (lf 945847192018108454) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084542638) (lf 7748542316153569624078) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 84628054252200188107210760) (lf 7895918111459421437968) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825541145) (lf 9372026955618059157562) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 7748272096877392019464) (lf 65426915254295) (lf 65426915254295)) (node (lf 1702429936633724986) (lf 8707809040083765051412) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319069) (lf 6198817663272125448220) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 725157614727577612) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 6051198665889813790732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 909818389160312858) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42334217707533) (lf 3539279) (lf 9076689888258703278118) (lf 42334217707533)) (node (lf 1450159) (lf 8855256897381701435422) (lf 1450159) (lf 1450159)) (node (lf 44535388921925) (lf 945844442500841494) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676901) (lf 8707538820807587446798) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 878294296514854936) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7822257255745224917044) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 1125997774183022642) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 8707538824106122330132) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 7527172381168909221904) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232283) (lf 9298122900026426048596) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068499) (lf 882780298318921736) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732019261) (lf 7453223278585886048278) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1026919682631049348) (lf 8043537106642709839900) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105521) (lf 1157540562351046668) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 738667307118837772) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 1107993268392067098) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 11074084997) (lf 3522861) (lf 7453232293481722200100) (lf 11074084997)) (node (lf 11342766245) (lf 7600896313666168111132) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 909805198712061966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604059) (lf 9076545758776975998988) (lf 8523604059) (lf 8523604059))) (node (node (lf 43433863553039) (lf 3473761) (lf 8707773027779420438578) (lf 43433863553039)) (node (lf 7583703081) (lf 9298140884738121613342) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 129753177489434) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549610152) (lf 9076536752677232869390) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 47830836387863) (lf 1144026468625399884) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 9372080995515052818484) (lf 101717107957927) (lf 101717107957927)) (node (lf 8043744303020015894674) (lf 1157560357721391178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 6567788569145960087572) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282853224596) (lf 7379409281792660979736) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8389107757) (lf 141303753916449) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 7453367386077380771848) (lf 8120901705) (lf 8120901705)) (node (lf 1056895) (lf 7453367393773962166294) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1188989886728896521) (lf 3440961) (lf 7453376408669798318116) (lf 1188989886728896521)) (node (lf 1523886) (lf 8855419025868775440412) (lf 1523886) (lf 1523886)) (node (lf 44535120453641) (lf 747686058761961492) (lf 44535120453641) (lf 44535120453641)) (node (lf 778321) (lf 9076689873965052117004) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 9076743947946906239044) (lf 82209907429036952849072136)) (node (lf 168229171789875) (lf 9372026945722454507560) (lf 168229171789875) (lf 168229171789875)) (node (lf 12322848423588720623630) (lf 1107975679092113444) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1135039063399366860) (lf 9224173755661961019406) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 819742003801809042) (lf 8043465042451602014224) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7010591510958326464662) (lf 9372062982216054931510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 6124949611188743929864) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259286072) (lf 7748515297854340235284) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 122608365592719) (lf 9297969744653746339864) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228309023) (lf 1157532865501102088) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978131) (lf 6051171644292049518604) (lf 67626206978131) (lf 67626206978131)) (node (lf 3211529) (lf 747687700647411738) (lf 3211529) (lf 3211529)))) (node (node (node (lf 221199) (lf 3490121) (lf 8707664934791293583398) (lf 221199)) (node (lf 15906349229) (lf 6715425577628246376478) (lf 15906349229) (lf 15906349229)) (node (lf 14564270217) (lf 141297310711830) (lf 14564270217) (lf 14564270217)) (node (lf 1777825) (lf 7748299121773691174926) (lf 1777825) (lf 1777825))) (node (node (lf 14161436819) (lf 3244411) (lf 9076861044835752968266) (lf 14161436819)) (node (lf 1482805) (lf 9297996778346138517550) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 1125991177113255974) (lf 14966972559) (lf 14966972559)) (node (lf 1657395039200706608) (lf 8707809036785230168078) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 119307280507017) (lf 9297870661063897497616) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639145) (lf 9371900864724097204300) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 666607513386516488) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578857179) (lf 747680004065935382) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 29140078370853) (lf 6715326497336932417564) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564857) (lf 725162012774154252) (lf 1564857) (lf 1564857)) (node (lf 138003676356819) (lf 7305577262904345001996) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424537) (lf 1125991174495322138) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112710479126669) (lf 3277139) (lf 9076707902657212792870) (lf 112710479126669)) (node (lf 11745419407) (lf 7600896314765679738910) (lf 11745419407) (lf 11745419407)) (node (lf 42336231399437) (lf 1125988427595989014) (lf 42336231399437) (lf 42336231399437)) (node (lf 581671) (lf 747675606019424270) (lf 581671) (lf 581671))) (node (node (lf 117110136283283) (lf 878301994170105896) (lf 117110136283283) (lf 117110136283283)) (node (lf 846777897163571348) (lf 8043681235024925491252) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16174948553) (lf 1157554859760517188) (lf 16174948553) (lf 16174948553)) (node (lf 8389599285) (lf 747678904554307604) (lf 8389599285) (lf 8389599285))) (node (node (lf 6107160603) (lf 9298077826646756917264) (lf 6107160603) (lf 6107160603)) (node (lf 67623924949019) (lf 9372026969911710318676) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164759) (lf 1062924286098096136) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609606910140) (lf 9224110709665224228886) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1324087980348211239) (lf 6715398554930970476572) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630403) (lf 725160913396727822) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 891789696731136012) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 1062958370958917658) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 13221601413) (lf 3195187) (lf 9224119724561060380708) (lf 13221601413)) (node (lf 97318121808009) (lf 9150422815860589019164) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 1062927584633036814) (lf 5302198343) (lf 5302198343)) (node (lf 6375989279) (lf 7453286323483111211020) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198828687) (lf 3424615) (lf 9224317890641246437426) (lf 113811198828687)) (node (lf 11879702697) (lf 9372026940224896368670) (lf 11879702697) (lf 11879702697)) (node (lf 121509793800333) (lf 141303753916442) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 7305658328797149446158) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047977422454807) (lf 1117009268907638868) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135802102669479) (lf 9371846809433940754486) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1157562556744679498) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 7748380189865518874644) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 17044242358287) (lf 8855148807692109463576) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107357) (lf 725157614459142152) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 9224254817156718952456) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 7748524306153106620438) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 9224263839749136498724) (lf 92919001391241)) (node (lf 59926403915789) (lf 9372026939125384740892) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460473106039078920) (lf 882794047583322132) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 9076707888363561631756) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 97316510998665) (lf 3342709) (lf 7748542346939895201862) (lf 97316510998665)) (node (lf 102816485367955) (lf 8043618180232095678508) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858300559) (lf 1157522971909570598) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 8707745986390446866446) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 963870386419851410) (lf 7379400270195359711248) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 9298077849736501100602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 8707493781512778776584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 7748524305053594992660) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609742) (lf 7822320290746845429784) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325103) (lf 909801900177178632) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195859) (lf 7305550241306580729868) (lf 67626341195859) (lf 67626341195859)) (node (lf 3457297) (lf 909817289648668698) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155085) (lf 3260747) (lf 7453367402570055188518) (lf 1155085)) (node (lf 130304812884109) (lf 7822230222052832739358) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 1157516373765963798) (lf 6107537483) (lf 6107537483)) (node (lf 1990885) (lf 675618011176157198) (lf 1990885) (lf 1990885))) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639461) (lf 7379517383576880857140) (lf 3825639461) (lf 3825639461)) (node (lf 7583965261) (lf 1157533967831318578) (lf 7583965261) (lf 7583965261)) (node (lf 1974481) (lf 9224480000436622770190) (lf 1974481) (lf 1974481))) (node (node (lf 6789122479188201341064) (lf 7379472327789397770256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 9371927886321861476428) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 7305577260705321746440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663513306) (lf 909809593067192342) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 160532187676709) (lf 7822131141761518780444) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548473) (lf 738678858970333196) (lf 1548473) (lf 1548473)) (node (lf 999920078253867210) (lf 9076464693983683182604) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 945853783786012698) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112711552835717) (lf 3473749) (lf 9224317884044176670758) (lf 112711552835717)) (node (lf 1433743) (lf 9150422816960100646942) (lf 1433743) (lf 1433743)) (node (lf 59929625468997) (lf 90168610816026) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175112361) (lf 909805195020681230) (lf 16175112361) (lf 16175112361))) (node (node (lf 117110136316053) (lf 981891932828155950) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 1157562556342026308) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 204517485248564) (lf 909808493555564564) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1286173) (lf 1286173)) (node (lf 16845873339) (lf 9298276023513268551766) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571270) (lf 7453223270889304653832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 7453232285785140805654) (lf 2089087) (lf 2089087))) (node (node (lf 12215189671) (lf 6862999529118679597084) (lf 12215189671) (lf 12215189671)) (node (lf 46734412161093) (lf 88520215707662) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353243) (lf 1107962482066145292) (lf 16980353243) (lf 16980353243)) (node (lf 3326245) (lf 1062960569982205978) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 7231862348606289805445) (lf 3326259) (lf 9076599815166644076580) (lf 7231862348606289805445)) (node (lf 11342749833) (lf 8043681221830785957916) (lf 11342749833) (lf 11342749833)) (node (lf 963883583378350274) (lf 1107974028549603342) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587355) (lf 7305793435686459179020) (lf 17114587355) (lf 17114587355))) (node (node (lf 927837191354318991) (lf 3342701) (lf 7748524331441874059332) (lf 927837191354318991)) (node (lf 11879686289) (lf 7822230227550390878248) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 801730904430362660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639378441600868396) (lf 9076545759876487626766) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 100615582834835) (lf 1144046259834699888) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322675) (lf 9371864823832450269238) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385285) (lf 1157560358258262098) (lf 5973385285) (lf 5973385285)) (node (lf 140204310192311) (lf 7305712375291212873748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882915343) (lf 7379454317788934766616) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 725162012505718792) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 7748542312855034740744) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7748542320551616135190) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756688309946753156) (lf 3260741) (lf 9224281854147646013476) (lf 756688309946753156)) (node (lf 90673421238059478307602444) (lf 7527046288075924013086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 1157533965818052628) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105567) (lf 5534689832924518449166) (lf 2105567) (lf 2105567))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 8707809067571555745862) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 9298077842039919706156) (lf 133603213631667) (lf 133603213631667)) (node (lf 122609439695047) (lf 909818389160312865) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114456239) (lf 7748524301755060109326) (lf 17114456239) (lf 17114456239))) (node (node (lf 48929945346069) (lf 6641539514444890226704) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655849) (lf 8855419042361449857082) (lf 3825655849) (lf 3825655849)) (node (lf 990910679573102740) (lf 6051171642093026263048) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 69827243499579) (lf 7748542319452104507412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 9150666008041444212760) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 1107974028146950152) (lf 12819292319) (lf 12819292319)) (node (lf 50033349713947) (lf 9076437672385918910476) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 1125990074983677978) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5167620109) (lf 3457357) (lf 9224254833649393369126) (lf 5167620109)) (node (lf 11142112670088899641358) (lf 6863008537417445982238) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 113263389532354) (lf 891801246972297238) (lf 113263389532354) (lf 113263389532354)) (node (lf 1941733) (lf 7231799294908138962958) (lf 1941733) (lf 1941733))) (node (node (lf 1243039678521868309) (lf 3473791) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 101716973740197) (lf 8043600170231632674868) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965201) (lf 1062947379399721010) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 6567716511551922028564) (lf 16846348531) (lf 16846348531))) (node (node (lf 7969822190145161560200) (lf 7379517363785671557136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622809) (lf 9298276018015710412876) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 7453160220494521352200) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052310303523002) (lf 1125982378402201622) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 125906229502117) (lf 9150296715071022415900) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515697) (lf 801729253753634828) (lf 1515697) (lf 1515697)) (node (lf 1126021967331868874) (lf 6567716507153875517452) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473693) (lf 891820483057057818) (lf 3473693) (lf 3473693)))) (node (node (node (lf 918828891648401540) (lf 3391835) (lf 7748515314347014651954) (lf 918828891648401540)) (node (lf 12819226767) (lf 8043699237328807100446) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 97867339808794) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081609) (lf 1125977980355690510) (lf 16712081609) (lf 16712081609))) (node (node (lf 6641530511650192507012) (lf 1116999922052169780) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307680279) (lf 8043735278220454035508) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410953392339) (lf 1157536168196784198) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523817079) (lf 1125981278890573844) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127537679366701088780) (lf 6862891440528599253016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16845856947) (lf 9372026973210245202010) (lf 16845856947) (lf 16845856947)) (node (lf 9076798002144061472918) (lf 7305658325498614562824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893577273406) (lf 9224119716864478986262) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 26940786663433) (lf 8043591149838238384156) (lf 26940786663433) (lf 26940786663433)) (node (lf 178126521466949) (lf 1157516373229092878) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832803997) (lf 7453223273088327909388) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 1108000964973576218) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 13020315780) (lf 3391789) (lf 6567788577942053109796) (lf 13020315780)) (node (lf 97318121824421) (lf 8043600157037493141532) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907840311429) (lf 1157533965415399438) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826911) (lf 7453232280287582666764) (lf 1826911) (lf 1826911))) (node (node (lf 2080514063) (lf 3375457) (lf 9076689894855773044786) (lf 2080514063)) (node (lf 3288702993) (lf 8043744273325080887326) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871749) (lf 141300800765978) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355549839528) (lf 7453223274187839537166) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7822230220957885309060) (lf 981891933633462330) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 9298140896832749518900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410953375891) (lf 945866983227408458) (lf 120410953375891) (lf 120410953375891)) (node (lf 8523800663) (lf 7453223277486374420500) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506572181645) (lf 6420178589958019465240) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 10805583898) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 7305712368694143107080) (lf 5973385289) (lf 5973385289)) (node (lf 17114783935) (lf 8707664925995200561174) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 8707745998485074772004) (lf 40134926082057)) (node (lf 12483674284) (lf 8043708243428550230044) (lf 12483674284) (lf 12483674284)) (node (lf 44535120453701) (lf 1157507577538592788) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587343) (lf 7453376395475658784780) (lf 17114587343) (lf 17114587343))) (node (node (lf 44533509398537) (lf 3482023) (lf 9076707919149887209540) (lf 44533509398537)) (node (lf 1466419) (lf 7379535391378320605224) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 1157540563961659428) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 7748434229762512535566) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171532435) (lf 6862873421732043227152) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 9298140897932261146678) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530389) (lf 1157562559026380908) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050111280234678) (lf 9224173758960495902740) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86441664369572614550765582) (lf 7379508360984463310872) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 1157516372826439688) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 5460875833932270125068) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3514795) (lf 9076743922658138800150) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122893) (lf 3408201) (lf 7305712385186817523750) (lf 122893)) (node (lf 11611185293) (lf 8855220868584682405918) (lf 11611185293) (lf 11611185293)) (node (lf 14564270277) (lf 1107974028952256532) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 7231790287708884205582) (lf 1810593) (lf 1810593))) (node (node (lf 14161191059) (lf 3162491) (lf 8707809069770579001418) (lf 14161191059)) (node (lf 1089971177462849682) (lf 9372080991117006307372) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 13893197967) (lf 1157554857747251238) (lf 13893197967) (lf 13893197967)) (node (lf 17047339182) (lf 8707773007988211138574) (lf 17047339182) (lf 17047339182))) (node (node (lf 84628054252200188107194376) (lf 8043492064049366286352) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 9372026963314640552008) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 8707502788712033533960) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067229403) (lf 9076743921558627172372) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 466993) (lf 1157503178955145228) (lf 466993) (lf 466993)) (node (lf 138003542139091) (lf 6124985642184786214924) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326231) (lf 945847186716147738) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42334217805837) (lf 3162451) (lf 9224263840848648126502) (lf 42334217805837)) (node (lf 11879702695) (lf 9150404802561591132190) (lf 11879702695) (lf 11879702695)) (node (lf 59928820162635) (lf 1062938032812687382) (lf 59928820162635) (lf 59928820162635)) (node (lf 15369543845) (lf 9076473702282449567758) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 981891931351760920) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 8043618184630142189620) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 909834887673495620) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 9076473705580984451092) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107144219) (lf 7822320286348798918672) (lf 6107144219) (lf 6107144219)) (node (lf 34638576115739) (lf 9371909876321398472788) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976631447) (lf 891787497707880456) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389501021) (lf 7748371183765775745046) (lf 8389501021) (lf 8389501021))) (node (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 1157554856002420748) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 747674506507796492) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 1126007667169984538) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 13221568645) (lf 3359023) (lf 7748380198661611896868) (lf 13221568645)) (node (lf 11879653543) (lf 7896044218846057807900) (lf 11879653543) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 1157536164438687758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087583) (lf 9224119711366920847372) (lf 6376087583) (lf 6376087583))) (node (node (lf 5301854223) (lf 3490145) (lf 9076707909254282559538) (lf 5301854223)) (node (lf 7583703057) (lf 9371927861033094037534) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 141303082745882) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664285675688) (lf 9224110705267177717774) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 47832447000599) (lf 981897981551394894) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 8043618185729653817398) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 1126010965704917025) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775538391) (lf 7231871355800711905300) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 990895282853224588) (lf 7600770210677578252312) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107741) (lf 141304022384673) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 7748515291257270468616) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 7748515298953851863062) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1188989886728962057) (lf 3473729) (lf 7748524313849688014884) (lf 1188989886728962057)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039095364) (lf 1157516373631746068) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 761937) (lf 9224263826554996965388) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849055752) (lf 3228021) (lf 9224317900536851087428) (lf 82209907429036952849055752)) (node (lf 168229171806259) (lf 9372080988917983051816) (lf 168229171806259) (lf 168229171806259)) (node (lf 12322848423588720590862) (lf 1125990077601628196) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399366828) (lf 7305793436785970806798) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 963857191877664914) (lf 5829873768000938803216) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9076653869361651925158) (lf 9372080996614564446262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 6567671468958578475016) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130777) (lf 8707745989688981749780) (lf 16712130777) (lf 16712130777))) (node (node (lf 855771900802154638) (lf 7379517368183718068248) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228243487) (lf 891801246032773128) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 6124958620587021942796) (lf 51133398278171) (lf 51133398278171)) (node (lf 3358987) (lf 801730896981164058) (lf 3358987) (lf 3358987)))) (node (node (node (lf 614415) (lf 3539273) (lf 9076599816266155704358) (lf 614415)) (node (lf 15906218125) (lf 6862999530218191224862) (lf 15906218125) (lf 15906218125)) (node (lf 7969930299079227113608) (lf 738678859641421846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105553) (lf 8707529813608332689422) (lf 2105553) (lf 2105553))) (node (node (lf 945853788350218387) (lf 3309947) (lf 9224434997425697816650) (lf 945853788350218387)) (node (lf 29140480991253) (lf 9371783754641110941742) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191291231262545068174) (lf 1157562554328760358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200477232) (lf 9076743918260092289038) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 101715094446217) (lf 6641584550441164013584) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 8855419052257054507084) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 6051198663690790535176) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578857147) (lf 801723200399687702) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1315079681447624741) (lf 6862900449926877265948) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564849) (lf 1157507577001721868) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 7453151215494289850380) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473689) (lf 882803388063301658) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552868493) (lf 3293523) (lf 9224281855247157641254) (lf 112711552868493)) (node (lf 1433767) (lf 7896044219945569435678) (lf 1433767) (lf 1433767)) (node (lf 59929625469003) (lf 1157562553255018518) (lf 59929625469003) (lf 59929625469003)) (node (lf 196820500791334) (lf 801718802353176590) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 99516339658901) (lf 981891932425502760) (lf 99516339658901) (lf 99516339658901)) (node (lf 828761849185206420) (lf 9298059832039456702516) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14027399313) (lf 1107993271278157892) (lf 14027399313) (lf 14027399313)) (node (lf 8120868917) (lf 801722100888059924) (lf 8120868917) (lf 8120868917))) (node (node (lf 50031738740763) (lf 9371864802941729341456) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751533025091610) (lf 9372081013107238862932) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068487) (lf 1107960283042889736) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606779068) (lf 6567788570245471715350) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 100617059377319) (lf 7379481341585722294300) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 1157506477624295438) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 909804095509053452) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 1107994367903711258) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 11074183301) (lf 3227955) (lf 7305712384087305895972) (lf 11074183301)) (node (lf 11879653541) (lf 9297996768450533867548) (lf 11879653541) (lf 11879653541)) (node (lf 5839069255) (lf 1062938032275816462) (lf 5839069255) (lf 5839069255)) (node (lf 8523603999) (lf 7748434228663000907788) (lf 8523603999) (lf 8523603999))) (node (node (lf 95668115996815) (lf 3244397) (lf 9076861031641613434930) (lf 95668115996815)) (node (lf 11879702673) (lf 9298275992726942973982) (lf 11879702673) (lf 11879702673)) (node (lf 130305886822541) (lf 137449758998554) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 7453232281387094294542) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252047979033067543) (lf 1117012567442522202) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 135802102669463) (lf 8043699250522946633782) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933445) (lf 1062964971585765458) (lf 5704933445) (lf 5704933445)) (node (lf 136905775308983) (lf 8707610881700160389140) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 9297870665461944008728) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091067) (lf 1157503178686709768) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 7453376393276635529224) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 8707754997987748134934) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187435657) (lf 3178821) (lf 7748542328248197529636) (lf 110511187435657)) (node (lf 59927477723149) (lf 9372080982320913285148) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455614661) (lf 882786899482673172) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827037) (lf 9224281840953506480140) (lf 1827037) (lf 1827037))) (node (node (lf 114908697043081) (lf 3252619) (lf 8707773038774536716358) (lf 114908697043081)) (node (lf 133603213615283) (lf 7527172396562072010796) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448519) (lf 882796797234806822) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 9076680867865308987406) (lf 17114734799) (lf 17114734799))) (node (node (lf 1253401) (lf 8043483056850111528976) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 9371864826031473524794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990910679573217428) (lf 9224002615577585745928) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69827377979483) (lf 8707754996888236507156) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843072142) (lf 8855337958876459368472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 945844441561317384) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905947) (lf 7453124193896525578252) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490065) (lf 945846087204503578) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1946296333) (lf 3293515) (lf 7748515307749944885286) (lf 1946296333)) (node (lf 8707709976289488437388) (lf 7896017198347805163550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1486237360290627659) (lf 801729254424723478) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876163) (lf 6051207674188580175886) (lf 1876163) (lf 1876163))) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639445) (lf 7527091336166825705524) (lf 3825639445) (lf 3825639445)) (node (lf 5436448785) (lf 909824992068845618) (lf 5436448785) (lf 5436448785)) (node (lf 1974449) (lf 675621309711040532) (lf 1974449) (lf 1974449))) (node (node (lf 7969714099905612644488) (lf 7379508356586416799760) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622837) (lf 9150666036628746534988) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 7453151213295266594824) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663513274) (lf 945838390623027222) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 99517413531813) (lf 7895918118056491204636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 1157515273583230988) (lf 1548465) (lf 1548465)) (node (lf 1126021967399051474) (lf 675616911664529420) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3375389) (lf 1062947375842476058) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112711552966797) (lf 3359063) (lf 9076861025044543668262) (lf 112711552966797)) (node (lf 105015105872015) (lf 9297996769550045495326) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 141298250317850) (lf 59928551661581) (lf 59928551661581)) (node (lf 16711983305) (lf 945833992576516110) (lf 16711983305) (lf 16711983305))) (node (node (lf 117108525670533) (lf 878301994975412276) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 7822347327737772490804) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823237144659) (lf 909835981346619425) (lf 185823237144659) (lf 185823237144659)) (node (lf 204517216518196) (lf 945837291111399444) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 15944730714125) (lf 6198808653873847435288) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325107) (lf 9372081014206750490710) (lf 12819325107) (lf 12819325107)) (node (lf 8191327264458147414166) (lf 9076536749378697986056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093889002893577470046) (lf 7748380190965030502422) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 12215238823) (lf 7379508363183486566428) (lf 12215238823) (lf 12215238823)) (node (lf 1459212463857270853) (lf 738678859104550926) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853149) (lf 1125976880844062732) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 1107996566926999578) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1122313) (lf 3359031) (lf 9224173767756588924964) (lf 1122313)) (node (lf 11879653513) (lf 7600977378459460927516) (lf 11879653513) (lf 11879653513)) (node (lf 113263121064130) (lf 1157560353694859278) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070879) (lf 7748515293456293724172) (lf 14967070879) (lf 14967070879))) (node (node (lf 113261375897743) (lf 3285391) (lf 8707755023276515573828) (lf 113261375897743)) (node (lf 11879653521) (lf 9150395800859894513704) (lf 11879653521) (lf 11879653521)) (node (lf 8707800064226900869260) (lf 882795697723179044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1639371844329504812) (lf 9224119712466432475150) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118207768879251) (lf 1144052856904466556) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 7896161326730020814902) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820693) (lf 1126015366369067090) (lf 6241820693) (lf 6241820693)) (node (lf 1144050661371822294) (lf 7453286327881157722132) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 52231030431771) (lf 8043537104443686584344) (lf 52231030431771) (lf 52231030431771)) (node (lf 12684992669) (lf 1157507576733286408) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 8707773004689676255240) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 8707773012386257649686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609028) (lf 3293509) (lf 8707809048879858073636) (lf 900803498022609028)) (node (lf 11879686309) (lf 6641611579735509680158) (lf 11879686309) (lf 11879686309)) (node (lf 14027399367) (lf 909815645347594260) (lf 14027399367) (lf 14027399367)) (node (lf 1826977) (lf 666610811921399822) (lf 1826977) (lf 1826977))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 9076743949046417866822) (lf 7674638256168252850312)) (node (lf 133602945163411) (lf 9371864818334892130348) (lf 133602945163411) (lf 133602945163411)) (node (lf 13893198023) (lf 909818394999078950) (lf 13893198023) (lf 13893198023)) (node (lf 17047617742) (lf 8707754993589701623822) (lf 17047617742) (lf 17047617742))) (node (node (lf 31337759301641) (lf 6862900443329807499280) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 9150566947541339553850) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 6567680476157833232392) (lf 1761367) (lf 1761367)) (node (lf 1702429936701104218) (lf 8707773011286746021908) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 270361) (lf 9372026936926361485336) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 1157560353292206088) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694811) (lf 9224011624975863758860) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293461) (lf 801731996492808218) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5167751181) (lf 3490125) (lf 7453376409769309945894) (lf 5167751181)) (node (lf 1360121175480778766) (lf 7379517371482252951582) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 119860459299010) (lf 1157533965952270358) (lf 119860459299010) (lf 119860459299010)) (node (lf 1876165) (lf 7305586271203111387150) (lf 1876165) (lf 1876165))) (node (node (lf 1243039680132481045) (lf 3506559) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 101716973740181) (lf 8855256909476329340980) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448525) (lf 1157554858552557618) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 7305586274501646270484) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080612379) (lf 9371765723749927010320) (lf 2080612379) (lf 2080612379)) (node (lf 9150418326558640242840) (lf 9372062994310682837068) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311441649815) (lf 738665108095582216) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 6125057705276382412822) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682631073957) (lf 9297870667660967264284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1515681) (lf 882794047046451212) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 7305586270103599759372) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 909834881834975258) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918828892453732493) (lf 3440987) (lf 8707746006181656166450) (lf 918828892453732493)) (node (lf 1450033) (lf 8043708244528061857822) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 107762944606234) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712081577) (lf 6125057700878335901710) (lf 16712081577) (lf 16712081577))) (node (node (lf 7822122132367603810436) (lf 1135014320561684532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 8855392017465150701620) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211795902611) (lf 945864784204152902) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511223) (lf 6125057704176870785044) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280084) (lf 7379400274593406222360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126004373065261234) (lf 9298276025712291807322) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076798001593970114710) (lf 7453232278088559411208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889002893308837950) (lf 7231925400095752077334) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 26940786647049) (lf 9297969746852769595420) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 801729253887852558) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 7748371178268217606156) (lf 16980353229) (lf 16980353229)) (node (lf 3424553) (lf 1126015363751493658) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p40112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8445086d105120a345598aa50dda2b8c87780ed03ae0bca366c79511a62c74366801f0c9e0f9c1f287b098d31e544698b1d0d9a007c32783e707ca31a43d8c0c10f62257a634d1a90d9a007c325864f089e1e543cd8b2b0f2e2cbc4698b1d0d2610bc32283e707c231140ae8535136204e463480cb0ad604c28d4c0110f2a1e5c5978799165a241400380ed235146ae0638b218022001a535c075000d234e21787950f322cb43cb8b2f120a193c32586450dd61bb45908ae307fe14f4252801101da001a3d8c7950f362cac3cb8b2f0d2610bc5f38063234628220d1c1090f2e1e54597878b0c7a0f9c1e985ef071e18d41e481a3036629aa366c42f0f2a1e6c5958797165e193c32286cd0d2a1a4c5598b1d236a46ac252805500de01dc4af8a0903820a3c2f7838f11a61ec43d087d91a1334240c151b58f2a1e645968b210f2e1bac59748d380aa01bc4af81c111a51b363ca8799165a1e5c59786cd16471bac59046cd8f2a1e64596842f177646e4221879b165646d436688a30f461ffc6818b230b2226c401d8aa50cda080a8dcc34706922a9401d89b0964710bc5dd844b0f2a1e6c59591b50d9a228c3d188bd0f9a2e2c3cc8b2d0f2e2cbc3c5864b0c8a1cb43768b230a7a2b8c0a280f513611b363ca879b16561e2c36651b5851a0a3c552803912bd2c8e08486fb085e1e54325863d0886340c2be8551164546ae21787950f362cac3cb8b2f07fe2c74349844b1775342632586451653034429e48d389ba02ba217c65d0f2a1e64596879b0f2e192c32286ad235610bc2c4858d16422c541ff8532885f46ac3cd87970d5a1a443ca8799165a2cbc3c5864b0c8a18f48da80d10dd61bb45908ae30a6603d407c83f3090e0ffc4d88a09162a06fc2f7838f085e1e843ec88d302fe1da42ea8b290b7e211e2e08d08885f1e543cd8b2b09b21e645968349037e1e2c325863d0f96211c45d8143085e1cb408485510df615e459151b7851e137436851b5a3561e543cc8b2d0f2e2cbc32586450dd614dc59051b391aa234a8d5d1ab23631e643cd8686a35f21043fa81d4a35b1fcc41fc885107d46ae3cd87970d5e1e543cc8b2d165e24141f0865b0dce454c8d4c6ed15c5469e3d487d2a34b449c45d51a38c8a0f9c1ed818e96f30f6c1e98c1f06fd2d463cd879916a21a4c5bc51a18f361e5435f47ab8fee23243d5519f8cda331a8cec56b0845466e16d81d4a33316ec27c51978f361e5c35651958f2a189c32951938536075c111519187921cb48a6882ca2ff139c8bf518f89c2001c8a383eb089d46361e9863d0369462e33081e0a313197c208477b8c6a1dec46c8886a2fb07148be518787e215da8bec5f722f946160e2839507660fa28c1d1710ba9460633081e2a2ff0ffc227517d8c36194a8b6c3eb09c2186c8ba916d0ca611642cd8410a2f72f7c5f083e8a2f318f431f83e8a2ef1b7419851758be217cc208482b90560f228b9c2c90dce14da8b6c4e122da194a8b8c50d0a1e1b8c2ec516f87d6103a8b1d163079145b621c84cea2d71b8416451698dba1c7a8b3c7a9112543c60f7832c8f8b43c43e2514d8f4622f20bdd14d02f5223e0e2860100ee063a439c8d510e51e9e3d3888f0c69459631c84ce901717ac34c823d08fa202c42fc89110bd458e41488d991b623628b0c4590ba9457e46587c4a2bb410c2de903c8fab22dc3ea515b8cbe103a8acc29b0732075c5ebcbd717aa0fa2657ccaf19620fa28abc1c72272192c1f451558dba196a8a9c1d707320baa8a8c65d0cb5453e3328667093505560e38154835f070c0d7514d8fbe0f243d38830a29730b461783e8a293070c0e38984a28f0fb4003514585ca08240f15109a2121f128a1c59f2271450617180fca27f197c32d513d8cc6196a89dc1c70b46056a89cc1c702b544de1f58006a26b070c1db81ae88c30fbc23051338cc2196a898c0c7000d44be372865a9047236c411512d86fa08b2895c7810e4d10761f6841ca2531e0435f477f8f1a1dfa893c8d50fb144963c986cf07922294453882ea2472354450512190d6233645b88cca23f0fac21d841ca23b091c03c511b8dc2196a88cc0c5000d445e46d887688470fb4211486f89f21e7643786f90f3a22ca88ac5690e45444e00484a4a1db0f941ed801b002a095a60fc7970f2a307c680c6e519ab0df43ab47fd829215f23cfc79f0ff9307e0f3879b0f321e5c3ca86450c7a307c36e87550eae43b435f871f0e4216a41b085d50a7e0bd425f8cd521ea19b46804cd58cda3352888c56b0269307e3cd87950d8209d43358c95009a307a887c3f1221b1b8c32d510b802e001a884c8cb10d1214e45b8852906f20dc4648812a20f030c0ae47f58f3e1fd2882c3ef002a12242085103a1be219a3ddc8c90f75440637686eb21ff0ab487984f8a1fb2214437486d913e21b287dc43b0d0943e60618006a1ef121c35650f589f60abc879c86f110a206a878c8cb102943be00a8006a1db1e643ca83e107a61c7c390856d065943ae0bb80e095af1e6c3cb8ad715be1a4c57050e98c96191400b801b0a79439e17f8c6aa1cb204c3f5c8c90fd5438e16882ac9033227c40c50e1a1c20fe242bc88510ad438642890df919220da86ec7990f2a436e2b4871ea1b302c404d50d78192001a422c8cb10891fe646587f8a1ab1e6c3ca826f0d81) (ReplayFast.packedGroup 6 0x1e645c0864f0c9619141f383e50f96472c58491cf137e16441a481450286007c06880d501822db44b8802100462ab45a391d30396075c56280610a7a0a1c1f983ff0062135c40551d387c247461ed82f299c7338c0ac51cf8f2a1e6c8e58b09123a25bc32583e707c20f6c0ae91cf001a0bca8e7c3e10f2a1e6c48e83db18c71b341764b798f2e1e543cd8b830f322e045bc8c5e885f1e643ca8321085d2de66318b790f2a1e6c48e8b1d238a001a8e6c7cf1003229c4005123837e448a8e4c8bf0f99471e31e83e707a603240d94c95905a0f225bcc7950f362de4631891d000e1e5c3ca879b17061e645c083e107b6030c06482ed18bd2de663187950f3632544df891d0c7a0f9c1f083db07a62de400391c7239a472417651cd8f361e5458491cb8f2e1e543cd8b830f321bb45c051c9856603b40d9810b1529471e3cd87950c7a0f9c1f083d3018a06cc1968a95021603b28e2c3e107b60bac06282f298c71e543cd879717061e645c083e107b6004c00882f318bf1bb45844b7996f2317c3cd87950d7e12fc631804f17e5470632f868496f3317c64a8b79001202c4221803e96f331543cd8795123a47040098247000e08ac330865b03ca0ae45bc51c3819a0bb262fcc550cda317a8e0cb9f18aa1e6c3ca83e507c2088c62881fb155946fe0df8147015e1f3445f87b2a37b17045be51578cc21a1264ad157192a46e48ddc79b0f2a24740034ce38f2e1e543cd8b830f322e0437586ed16da03d45844c958f361e543cb8b830f322e0408d91bb023e047406480cb152a28d45b980ed0e4a1c1464a8d1d19c6058c0b09100903f236c40f51b98c960f9c1f08011001205728abc3e507c20f6c1e991b922ad46ee32283e707b6038c0c651b980121e6c3ca891d000e0f9c1f0864b02b21e5c3ca879b17061e645c080e7236b1bac5b651a99186467e44887d0a32f1e6c3ca827b0d81048e09191389a070e3c0c14bbb818e143a5c5c1f90d191ed63e688bf11151e963d287b492df03945dd47e191b61f823fec64b0c7a031c06185768f471e5c3ca8799170a2dbc2c4891f09aa2e2c068878b0c9e192c31e8ced07ea145c5a48d19089e031c00f896f0caa19ec2878aaf051a0d1c36888a30f461f3445e81470e5a270c37d87fc92df340c4b7919ea3170064208518980324622891c1471412060a876c4f721e60aaa5aac7990f2a2d52873c0c321af002c0034b558ae61c7a486c79b0f2e1e544868b55170534368d683fa999703044b84c6981e6001a5ddc0f1000d2d7e678846b1a192d6e3cc87970f2a2e143828b7696ab1a5c5634b4d8f2e1e543cd8b830c9e0f9c1f283db0182095c4b98ac700ca1a5c5f3490d8f361e544864b378f361e643464ae399c6439c665490d8d261a6456242898f361e64327864b089e1a120eec37f045900c63ca8031121a2b8c88c81dd0f2a1e5c5b0879916be0f841ed828895c71e543cb8b6103ba1e645af83e107b60bac5714af587c20f6c1754abf88961032512c3fd136346b40e9496f8f361e641098686900f084c1c6c26d03e500c60ee89b10f2a1e5c5b0879b16b61e6432283e707ca0f6c1c6880704ae2afc34a8be71776002c0c88a2500c225bc01880330d1920be3d487b8871b1e643ca8b5f071a007c1f281dd0f2a26c43cb8b610f362d6c327864507ce0f6c12b80c1157e25bc34a8be700c2063c51248078f321e545af838d83ba1e5c5b083e107b60044144c2f315c50776417801315ea462c1448af50f321e6c0ee428995ea20bc0099180847b0a2434a838d047a1b44891880695eb20bc0098795121a1e645af879716c2192c32283e107b61bb43758af5169a075c04080f9165b14dc595c2ed164703340034b158b22051a417c7990f2a2d7c3cb8b610c8a0f9c1ed8b1515ea2c8c4178a25032203e43758b4c964719848d8482f8f2a2c5457a89b10f2e2d843cd8b5b0c9e0f9c1f281d703b6087455f80c1105e25ba58ec6610f361e641068686962b1e543cb8b610f321bb45af4ae38dda2bd20eec1dd0d0d2ace1fc8aa5a35a0742504c7d911aa1f2a4d8c65d232d257e3d288a4920b2cdc39d8b549143002412b482f82ea08bc34a806101062f9a347c79b0f321a122f5c8a7109510be37087208347002400340ed8f361e643cb87950f16192c3228b2f16562cb42f58b1509b216348da842f136206fc1a480ed15660a2434a86d111461e8c3e688490346051c55284348347068c02a8795085e26c42f58b150c9e0f9c1f2801f004603044af41a38f2a1e6c59585eb162a13643cc8b2d0f2e2cbc0768ab30d2a1e2c14486d1114a1e94446882f11461e8c3e688a10f42201c3768ae3071a10bc4d88349037e46d42c683e107b608f40e582f301a203e40a181a3141103b63ca91b50f322cb42f58797165e24141f083db0dda2b8c34782f301da03ee07d80068d1f1e6c3cc81dd03ae1a3a552c3f31651234e3d488048f63032c003442f8f6246d421787950f322cb43cb8b2f120a192c32283e107b61bb457180f50a7a0bb487686cc8f6346d43ca8799165a1e5c597864b0c8a0f9c1f083db0dda2b8c07a853d05e6057432f800f043a0782366c64b07ce0f8486b81588bd71e543cc8b2d0f2e2cbc5918c6907e61e543cd8b2b11a62c7426a8797165e1a4c2f58799165a24143c583e107b61b3402a847d10b6)) (q (ReplayFast.packedGroup 6 0xf4c31e891d036a2a6432f80eb01861ff406380c5158a44144df872503de133c362491d87ce19141ed818c8f6f0f9c32283db01a20632041c0d10f2e1e541f083db146e03540698b6f161a0ffc17981d7010518ce3cb879507ce19141f083db01a206441798a3701a62c320d0c7970f2a1e645c281a11432068454a844b09aa1e543cb863312e6070400f891d11221edc0578b45115620d440287d10f322e145568aaf007608744e18591028e03445a14b45814a1e2c3674aad83f201543cd87990f2e1e54327864507ca0f6c10281cb0d0e1974252825716c20194563491d8342112c26a8a95014a1e2c48e46338342112c54a801f0f2e1e543cc8b85123e0f9c32783e5006602f401c803700aa2abc4e18347037e16443198aad16de1e8c563806b146e001c06a862f028e0e1c3e88b0d1122471440181cb04091e8e3ca879716c202943cd822f0d2e1acc67687a30fa63112556c7950f2e247c32586450a7a44c429946338f2e1e543cc8b850b22015448f864b0c8a01bc0368007158e28dc1c5862f16de14f406385328c5f03542f4912289ab007c3cb87950f322e1405283e70c9e192c32283e50c6618bc26e84d512e62d8405e8039006e01bc0368055155e270c5638a37068e0e2c89180d515592a5605287970f2a0a341478aaf007225ca3e9c7970f2a192c32283f30a422a520d0c1a10f2a1e5c3e989c302921e643cd868d043a1a1432f8b428fa7068408487970f2a1e645c28b490b1a029426c801f123e1e6c0df8349028a1f4c41a884f086a0fcc346821d21ce2d0e3cb87950f322e14325864507c20f6c179853d16132c3428fc6ef16dd06863ca87971612270c5a4801f123e1e6c3cc868d042608745a181a121ae1e5c3ca83e107b60bcc28f8b0c83431e543cb8b09138618f41e983e7036e2a645a4801f03412d0e3cb87950c7a0f4c1f381b7153247145628b0d0a3e068662881a117f1147e3cb87950c7a0f4c1f381b715320b6c6138bef0343068428f4b3799560b6c6224b098f2e1e5431e83d307ce06dc54c891f0f361e6432583e102b2002c3468213158a001a57ac7970f2a247c0034ac58f321e541f083d3018e03143fe832d0e4a243228fc1bb0f2e1e543cc8b850b1a029426c878b0c96191431e8349021a2ddc2be86fb0e5a22f446088c3117e229c448888b10961f4431a8435028e147c1f98aad81a22a5629e8b6e8d8b1e543cd86c4951f22a453cc8910f6d28d614784dd015528ce3cc87950e3d27863cb879507c20f4c4f04a19868e0d24557803b1385278619889e09413435411149e18f962cba4dfc193121a030c09749719122247645486ce921b1e5c3ca8799170a192c31e83e107a615e41988b7701da1c140888c6a901709b404f47e98ad604ba0c1c79b0f2e060c01847df87da003c21e840c8f971e5c3ca8b5b0f962dda3ecc8910fbd1f2e0878c6a89af135c5198a1902de27823d4c4bf08c1135e26b8a7902c62d0a3d0c3ed0cb516263d487e889af05a40b08a8e88fb0db487a4287887a00fa052cb790f2a1e6c05291a31469060e359890d17cd03ee2c481bd069203540a38a0902fd029607d810916f21e6c3cb87950c7a0f9c1f083d303662a540c18b7d02c6183c5e98287137e042c07680a501a62c2423e8c990eb21d54158917688fb1e5c3ca879b17060f6c1e987350e762d1423cc2b106fd02963ca87990f362e041a485910f2e2e0c1c785ef037a2de43c5864f07ce0f940bf87d90f421f2c44481470c6a007c0528cca850f03ec08483e70c960f84671418381f604243ca879b0c960f9c1f0818319c626fa0c1c7950f360f4c31e80fb02120f9c0d98a950f2e2e0c3cc8b810c961914086810b16e603b40c186eb16da13f42eb85790e361d5a0c1c7950f361e645c08797170646d43ca879b07a618f407d810907ce06cc54a8797170624743cc8b810c961914086810b16e603b427e85790e36196c37685331612199c1588af481f7060c3cb87950f362e0c48e879917020f841ed86ed16121bac8e282f301f62db20c1c479001a192c32284d708fa060c8dd8533018e032c61381771899060e23e82870f4211e426b800d0fb21e5c3ca879b17060e3c2f781bd16f224743258645179e060c06887b10a6911f623c844b08f9135e3cb87950f362e0c3cc91b51701103e333840e88fb11e410e8b3688f30a1c3d087d90f2e1e543cd8b830bde06f45bc87991702193c1f383e5018225c43768b0908fa340c0308ac503ae2cdc3ca879b17b611e45b6447d8f361e545ed8b6d0c9e0f941f38b79018225c442d87d90f2e2e0c2f7864b0c8a0f84068880b02ba14f44df83f307fe00c403184d708fa24345c981d700422ab2405c7950f360f9c1f0864b01a205744df80d31612193c1f28b79018225c45a38b371016075c0308ac497b71e543cd879717061e643758b8090171e543cd864f07ca0f9c5bc80c112e21e5c5c1838f0bde06f432583e103062e4c068802302ba26fa23ccb1d0f2a1e6c32783e507ce2de40608971050e1e8442d87d90f2e2e0c1c785ef037a191431e880b07e60ffc018806309ae06045ed8479183e11445f585d92379202e33087950f36193c1f283e716f203044b882870f421f643cb8b83071e17bc3cc8b810d0e202c0308ac503ae317a405c1bd1a110a1e3cb87950f362e0c1c781bd16f2) (q (ReplayFast.packedGroup 6 0x6dc5f98a99085e002c0788b971386008c010810b16922abc597841b044607bc362442f8512020c5a180c715e90a260758c030f2e1e54325864509aa304a075c3e70c7a0f4c0da808300e603ac221843b16860f9c1f0864b0512056c06187950f2e193c1f280bf12e6247c3228a9901162d8c2178223236212fc32e849b16c22c845a6442f8f2e1e5454c80eb00e6193c1f283e7088602fc4b9808b16c6106c041843b16860f84325828902b6030c09a891f07b60c7c1758b0d18d21e543cb843c85131e543cb864f07ca0f9c03980eb088602fc4b9843b0106192c322863d07c20f6c1e989c305121b44299802109b22abc1758223085e16340db857915321f2c0448b2f03de2b4a2c6c08307c20f9403980eb08861e543cb89c30c9e0f9c05f897308760a243688021155e088c1ed86450c9614cc26c82eb238a18f41e9831f036a04b2144c7970f2a1e645c289c30b220d24041807301d6110c21d8b4301a2029432783e507ce02fc4b984dd051e07043c5858d02120a240a1458d8f2a1e5c32783e507ce01cc0758443017e25cc31e83e107a606dc54c808901162b4c5b1841b16ee1e8c08687cb173e2cbc010833503de2aba26cc7950f2e2c3421ec7990a3e2e12144c9710fa103ae07581838f32020c3cd86850cbe2d0c3cc80730f2e1e5448f8421014a2d2426c8b850b1a104c219884b114e1f3c42688911152230c1f3864b0c7a0f841e980d1030606dc54c81bb0512031c2b4843d02b62efc4e1872b028d10f63cb8795123e435a144c7970f2a1e645c280a50f16192c31e85790df61cb41e386ce83071e643cd80730d0a197c3cb8795123e1084061856b21ae1b42075c7970f2a2d240398799123e1e6c1f3864f0c9619141f283e1003e02fc4b980a3004603ac4e1815b08421a142b5865f0a662dbc0c18be10a2e2f920c1c0c30f2e1e5448f8b2081071e5c3ca891f0106005c87c81830f2a1e5c32783e507ce0a2405f89730382020c00b80d100e6104c48f864b0c7a0f841e9815b036e270c54c802300422d24557843d08362d8c362808b17e6042c597911921e110f63cb87950f322e142c8834907c20f4c5bb810d0c26050c3e488db10ee155437d8b5b165e2c7419a4183851201cc3cb87950f322e141f3864b07c2060c0ad89c30b220d2421e4183963a1ee421d81828f731b442b586d1174e1e8c3358bbe8f471b7c51946d1975a1e5c3ca864b0c8a2ee426ac5330a2e2dba21ec0a50f2a1e5c32783e507ce0a2405f897309ba0a3c0e0808301a2051c8df87d1112222a405287950f2e193c1f283e7051202fc4b984dd051e01cc3c586d1030610ec1ff4289810603440e587970f2a1e645c2801f03062a541448039006e2abc4e1834703ae06fc2c891cd028d0ffe02a87970f2a193c32286912346129451b806316c10a263ca879712e607040c18073087a135454a801f010603440e58799170a02943c586cf114a22ac45388350f9e20140eb8aaf0076270c1a48b1483af0d1c10241838f361e648ab408380e61e5c3ca87990f360f9c32783e5010625cc05f844322ad020e03980830886020c00680a1043a0102041c0730f2e1e543cc8b85123e192c32283e107b6020c02a801301d62d240c1843b0a7a30e45b785170dde310c5958b0c83431b7c86e41838f2e1e5402a80eb16920f9c1f0864b02ba270c03986450f6e28dc06a8b6f087614f2075c7950f2e0f9c1f0864b02ba270c3cc8b85014a008c3d187d31735020e3ca879707ce0f84325815d1386072c32283db0322020c51b80d501a62dbc586853d0cce03ac0308ac703ae46c2075c3f30f2e1e543cc8b85014a0f841e98b930f4600845a48aaf07fe45640c140738f2e1e5448f83e70c9e192c32283e507c20f6c0d080bf12e601cc075828902ba06444e18a37010603540698b6f165a2c32144c7b921aa0a241f281a10cbe1e6c3cc83e104461a1a3dcc0eb0f2a1e5c1f3891f0c7a0f4c58e8007018606d45628a98851301cc32781a10f361e64325844f22ae0a22075c073034203ac00c80170513193c3cb87950c8a0a2432e84a5169a2d82075c0730f2a1e5c32783e507ce068405f89730c9619141f083db02ba06444e18a3701d6006c319808397962e6c0518bee80e71e5c3ca83e70c7a0f4c4df80730c9e0f941f381a1017e1e5c3ca891f0c9619141f0808300221ee407180070186031c562815b0a66041c58e91c48f731e54327879b0c7a133c35f40e3891201ea041c7970f2a01cc51b80550c9e0f941f381a1017e25cc3cc8b85014a192c1f0815d1386038c07583f30f462d243dc8021155e020c61e866d21aa30ba3dcc1a10f2a1e5c32783e507ce02fc4b98073146e03ac32580a50f322e1402a83e102ba270c1f987a31692197c071879b1736020c34347a38b22137414781c1004602bc21a87b9106a213a075c7950f2e0f9c1f0864b02ba270c3278645089e14f45a48b6f004603545cd40e3802a004c5a140738f2e1e5448f864b0c8a038c0038015002201cc038853d0f462b1a071c7970f2a03ac1f3863d07a6247407189bf836a2a62071c7990f36038c3fe80c7018a26fc51986550d0903ae0d087970f2a247c327864b089e005448e800701c6270c3ca87970c9e0f941f381a1017e25cc02a80a5051e13743cc8b850b22192c22787b7069246fc0108aaf026e) (ReplayFast.packedGroup 6 0x232c3d64889919222b2337c8950cdd18d64498634910f223431a4831911618d2408c8890c691ebe4438634879320c41e4429190220a42029c7af00a528661f590ee834b06ec0d240ad838202b20d3c1bb034d13663cb84d88b1b07242c640e3802a038a201c3f10805020e0e38082881f006c207428987d60a22141c3eb0505179e0e08a348323179c0c849e18f2646da4e1c3eb231526fe1f5918892e70fc45dd497187d645d248fc59b22fd24761a99192921b004c88e48bd87d6456a452c35322a5228e00b91448183072406040bb839202ea05cc1c9017102fe0e480be831b07140c6440d87d6103205ec1c90179062e0e2818a831f07140c7445d87de11720dbc1c3036d06ce0e181b288170fac205441187d61042287c3f10a1d14361f8850c8a170fc4285440987d61022210c3ed0841107e1f6841e8a230fc4288451387e2144a0aec1c702b9055e0e3815682b3071c0ac445b87de116a22fc3ef08bd1dce3cb87728e671e6439941b1838606c20dac1c303691e263ca87888ee31e5c3b8476f8f2e1dba3b6c7970ed91dae3cb876a8a3f072428f410787d6041a447c39f111d20b610183c9105a1ffe45f87fe90670f2431a9167106521de300849a905320a41e4484f879220d4419484d8996108a425c0b100f9211e0588096901f236c40748058912095a1f3c3e70c960f8409a910702651ff6127822a8fa709b40fb47d1825a1c6c09741cf85a2073a3e6c7950f361b0413a90d50f9a1f3e5fe804d18f51f363368c07009a320a3e5c7970f2a34023e4c3e70c9e0f9405f800901791ee61f3918c8e571cac4238c8a8e5716fc2dd8c868da3191431e85d881db1cac368879701da1cac39c8b268f6f089435747b38f663154571830319691ed63a2912109f51ece5718301060a31623d1ccc71a460c0466f472b8f2e03b4587873716211b4639e873b00e51b3e5a88b7e8d9b1e5c0188b350e6e2cca362cbeb08e2349a347c08b011a2912319cb53169e1a5455c458d853a02f228fc4f1054602fa26cc3a30ee1135627385f30ca510f63c986ce88071b84066851287ff0e3c3b44107801e197c55f4101820e000408042898cc61032141c6630821096e31b863b094106460de838302d205fa0c1c0172301056e16882db1e3903ce1a485910c6a1ed40a140838b320562039c3db07c2191432583e70f2a1e5c48f818300e6020c4e1815b0a7a13540798b6f032228dc06c8b0d05e60bb400686cc82b71e543cb8083138601cc3cc8b85123e002c4b78007161a039c28f408380e6007c3cb87950f322e1448f878b07ce18f41e981bf0692164404181470fa2224446180f30016001c06180c7018a06cc54c890d0df61cb2079c07303061e5c3ca891f0512001c0068b428107060c3cb879507ce192c32283db01a214f426a808280e7060c3cb87950f322e141f3864f0c9619141f283db04b603044b981c100e6042407989c30692164414188bf0f9a050c068853d0107064404140f38c9601cc3ca879707ce1e645c2891f07c205744b780c3161a001c079851e80e71e543cb83e707c2192c0ad89c3050622fc3e6864f07ca096c06089730f322e142c8834903821e6c0398aaf0d0e00843308633028d01ce3ca879707ce096c1f0864b02b6270c0398799170a1e2c2c88349050622fc45e872d0df6247c31e83d3087a2c741ff8335000e2cbc8d187cb146e15e40638402887b193c1f283e7018218f41f083d3044609b40d9809687ff1e5c3ca8799170a076c8748b0885071e543cb864f07ca0f9c12d80c112e6060c05281c100e602143c587b3114628d41ff91b684b701cc0c187970f2a1e645c2891f0f160f9c327864b0c7a0f841e9843d09aa034400380c50186031c0ad81b30da2270c54c81bf0692164448686fb04b62d24227872d118622443e88143021604345978b77065a106c405425b8f2e1e543cc8b850b220d240df8073010a02943c583e107a6009c3968aaf1172230c46d8891101e1f440a1810b165e43c41968ad303ce0a0c1d7825a89ab1e5c3ca843d123e247451b8403000d10f60c1801300222d0a201c1830f2e1e5448f864b0c8a0f841ed853d16de0a2406c80d5161a318c4e142898f2e1e5432581830c8a14f45b78799170a0f841ed8c390dde145c58691c31885060e0c187970f2a1e645c283e70c9e192c32283e507c20f6c0078015003600640c880c105e6057451b8973161a270c0698b9b0dde008c5b784031691060e3cb8795123e001c078865f0f2e1e543cd879907ce18f41f083db07a6060c06280c3018e1ff40d98a99121a28cc39286870dba43c40ee4183887a1e5c3ca8799170a0f9c32583e107b6060c225815d13860a245b786ef161a0bb415980c9238e2cbc613810b153110f63cb879507ce192c1f080d10306112c0ae89c305122dbc06a87b7146d0a2632586450a6e140c06684ff019628cc4f041838cbe1a3a07bc26d0459020e5b780d5146d01ce039808301e31e6c3cc80eb88764702041c0730f2e1e541f3864f07ca020c4b980bf003e110c0c1408381062d0c14480c701e22bd428a808301d62fe46018b430f2e1e54005801101e603dc5cb8bc7138628dc011802100c210be55283fa81e303ac0418b430512031c03987970f2a1e645c2891f07ce18f41f283e107b60f4c5b786ef161a0bac373850f0ad6)))) (q (q (ReplayFast.packedGroup 6 0xb1c2e987b301da47842dd8ad7194e0b4466d40ed87b60f8417991b50f361e5c58b8b27164a2b743498b36806f27a439a90d50cae19543cc879507c20f4c5e986d1000e1b3438f8037066a03b43d991c5058900de3e684210caa1e543cc871f0f361b0413a86570c66001c3dc90d50c8a0f841ed83d323b203240c6832f00f604cc01b83e68d9b195c00387350da227a45e9865f21aa46248da83e107a62f9c8c9832f01da1e8c3d980cb0e561b345af80730dfe468a5f3c7950f361f3439a86d113d22f4c32f86c104ea46240d0872b0d9a013c8da864f0c96191431e8c1b08d6300a5e9c6330f361e543608657044a02048d7800693d3193c8c48645236a27a255cd1b51a2a349a368d1890da128f634a8ab093d3197c24d46cd8f2e00c45a987390d9918ce31987cf8f2a307c3cd86c121aa09d43e746338cc247c4322863d231217641ed818f236a193c250879b0f2a1b041f283e107a6095c55c863317a632bc64c8beb046a09d44f481b502c628f25e9d1b507b60f9412b80310f2e170439b8c77157a08d45e946338f361e5c3194ab9a36a0f6c1f2825723e2191431e91890bb2063c32784a10f361e543608be7191e349c2e08ab91442018413a80bd12d547c632f91eca3df012c5f551ed87ca0f841ed83d323da11c48bd846b23db46d4676846d17cd47ae18f812c9097002442551e98fd6074a8f3c6ed0dd6289255dc7990f2e2d7434a8abaa3cb16f427c51e3a29a20c28f0d1b50b82323a8efc51707f5477640c82aaa3b700448ecc65721f1475e3f581d488fb08ac22f83610b521d0a052c5bf08f901ce052869300e529765378a5d021e262a8eac075000e141c21151d3891211728e7c03d0cf600fa8e6c2590d8146c637287970f2a191431e91b0a397091c00981e0a38f1b8c3d051c388c61f7c68a51c18dba15e28dfc019081946f600691bc9a2b34542358cf4a37b082c0f051b5a36a46ee07887cca36f0b6c0e951b5a3121e6c3cb864f0c8a197435786ad19fb093c24e4cc399fa19b466151b18baa1d528d7c64507b60f4c1bf80c50319448e0699122a3471e643cb8b7f0e722cfa8c9c64b0c7a03340648578a31b437c1fd5189a3121f328c5d1af07f146263cd8795097e1afa8c1c1f9045e0742453c53f114d460628b84f4a2ff093c1145177819a144a547c6650cb527864f08a8f0bcd45d62dd84faa2e315cc3925167894e115a8b1c20b03e50f1e247845c8383153446540ad8382221c41887a5239202b41e38146a2b7190431c859f0b32460a8acc5f10bb1455e116845d012a44c28a9d0f90365451637280c505c60b2289fc01b081944c61e081b4807700ec1ac815ca23b166c2c9841c980730046018652a20f027c04c90f1852e0302874c1370085439e1068c4d03ea078c1a583bb0661437621284209a7f0bd40fa4d09841a07d2104c209061a07d2681c39905260fa2680c75d0eae17d45fe4c8b991632241f44ce388d6232a665c5170df132d63238651038a072424d807a990715d40974c6b88e211ac7084c699d4210ac69f4b7d8a9e2df2631d1630ef9317e2908c3898b313dc62ac42518a314fc2104c4d841a07ca622c0cd05952dbe2258b6e985f15ac8ce842109c230ba621c83f07f930f633a86c2987311ac1fe4c2f88422eb422085cc984f20dc1564c138eba1d541cb8772980f00240214bfd873a1dca5fcc6bb0d192fce2218213083e10840f981f50aae1aec3468bef86a21cca5f2c4b7087e107a5f0c303055d2f6e06682c8866f0bd445f4333866e0f341994bcf8cbe10ec2064bcb977614422e6c5c70b9a194a5e3c01508192eee0008410975b1b8c2894ba7842207ca5cfc211062607d25cdc267041e07ca5cbc51b1de12e4e399868c970b146c27b4b838cf607d25c0c30316912df6182811896f310dc20f4b778876107a5b9c1fb03a12dbe00788bc96db457c08c47e78fce20925b1c43b08412d6e32f8015117a10342c985f90ca52d462cb8732969f0fac89f4b4d8292002c0214b4985a20aaa5a3ca330ead2d160588040968707e40fa4b2f8ebe1a8a596c34d06612cae4af843c962b0b4c1554b118cce2252586c4eb017d2c2617381e4840f081c0f94af5a1be0fda571c6f715a722244094ac7892a1042562c46b07f12afe2a5854f1ec52abe3ba86c6955b11ac28c83fc954b14fc2538422952b146c8cd84f7146f43f43f94a358996107a519c3a10ee5236e16788be91ab146c16990ec9197146444948c985a222fe15588b7a1ca0752458c83b115b222c35148a78a2e13da44fc6670821225e36486be912b006c0f2489389ee224688183fc910b1bc415647c585561f1408b48358b7a13ea413c5f30bad05ee0de817a81e706fc079462f87e245c22c5c58b0c5d03ee2f480fa847b1e3c11e43ff8f1e0ffa396c7910e5906060de818082ff06f40bf417d837a05f23bec78d0ef91dde3c687768ef31e343bc40a9838202a2057c1c1015d02ae0e080aa8d971e4c3654147837e051a0a1c1bf028505160df81448ed31e3c3b4480d906a20323f3c8910fcd0a464138290903b209c40e47c7904e1f1a3e0c8270f811efe44287be90bb229c42e4809914e2022337c8bf0cdd21e645f8878909322fc4244821917e208243ec8d510f9216e46a885a80a7236c029488d913e22c23dec89f0f79222e45b88968f5b) (q (ReplayFast.packedGroup 6 0xa8e15180c08f9716940ac47b38cf6196a3d1c185002203f23cdc57308451e6633081de8f2f195c34347958ba2117a3c5c26f22fd1dee24b8bc68eef08a41da822a8e171b4c36146d18be617e428846cf810201ec14e80be8d9b19040c3852b020a03fc1aa91388d8b197424c869d8da61ac2329c48d08b9193e108831503e900b60168d028c9700b46174645805a2d6a2e6c02d0b99135601684d48c7b00b48b64633805a45f2308c02d23090fa6016865285e300b41f442ef85e20f541774243848608a223ec69d0d3608bc231847c8a8b0f9c546446f960626b406a89fe88cf058c50b43e5959a2b3c39b8aca87b70ff411ec83f1165068616686f881e343f44594073946e13e201bc9b107f500b68c4802c806308bc114402da36a193c32287cd07ca1f3453e802d154a29f401691bb19ea0684039802d14fa333c11e803118de18cc3e680370f361e643ca868703f22b1441c87f90cd634a436882f5239a07b2039c1a114fa00b48dd8cf500e600c463787cd07da19141ed8b1d01e208bc5608081000e030c0c640f194fa00b401b879b0f321a1c58e81f9156632c2039c63314fa00b48f7807314fa00b400a8011002633d46248cb101e206841fc83e190821fd48db41a1806e1e6c3cc84250d0903c601b879b0f321b32039ca7d005a18cc8da8ab9002a1b12018c03101e21e643cb87cd021206840398b75006e0f82078c1a100e608f4078803102121f3401b879b0f321a4c5b883e18f661e821e9c61707621dea0d0c0f108c600c4084823d005a1f343198037236a1e643cb864b0c8a18f41f08ab90d8a470c00a9139178610440d08139189214b464c85d91a4216f436741a18f361e643cb83d280e703c42318031021208f401687cd0c6600dc8da879b0f321e5c32583e10342153c0398ab90d8a470c690801522722f0c208852d189204e41e9c9bd0d262702039c23d01e201cc0d0870b0a8a153c37d86110c6611bc2338031021200b43cc878b07c20f4c55d8b890f4e1f2c46f87a30662299c1d8877c834314fc01687cd0eee150c56b81a1157634a256bcd2115ae34723bbc02d0a7e2c1c11e80f100e61844319846f08ce1e2c3d388df0eed2c1e5c78ad7171903c63e691b50c9e19141f280f095af1e643ca916895771f3401b91c68f67192c31e86e3238103c63d980f1006218cc11e802d236a1e6c3cc864f0c8a46ec24d8b571576091c8f740f18f9a46d4327864507ca03c2561c3ed21dd03c6018823d005a1f3401b879b0f321e5c5ab8b5d0d2a1ecc65886870d0a03c40fc8425156633d23d9c03102121f341f680370f320f841e987cb0cb61b741988b1921aa1eca560c23d005a2fac11a8cb0939b145c449498193ae042c4c0497b939a04344bd46ef85ea14fc46a40318f9a0fb401b803122aa00b43778632954b03c455c46ef80a23262018c031005a1bbc53ed0d50c66307c0288c7a947b288453e81611665282617681e48f9f0b4458347a38c7a0f4c0d94707816200fa377c6fd1a51174e51e8afe80631f343278645236a08f401883e581e2126a11ed1b5005a349c3e68037047a471c68c423d847a1f348da83e5195613cc0168d27006e1e6c3cc864b0c8a0f841ed91a12362337c17582d10d0a03c420d8ced0a66145c57d423da36a0f9465584f3047a348c0168d270f321e541f083db2362337c17582d10e0e1c0458543e5a36a00b46938b1d183e331a11ec02d236a349c3d187cc806301cc018402d8f9a00dc3cd87990d0a1a1c22183e507c2282411e8b1d005a174c3b0864f0c8a46d43e680f1093618cc23580310f321e5c3e745d38f9a03c43358cb8805b2c7411e864f0c8a46d43e680f1093600dc3cd87990d0a110c34387350c661e5c325863d005a33c40d087610ba614cc67585bb16a62dec5bf8b6b0d2e1bbc561891d160d00b631987cd01e200dc3cd87990d0a1a1c0fc84250c9e19148da849b047a11ac016864f0c8a46d43e680f1093600dc3cd87990d0a110c39a86330f2e18f45df81a10ec2174c5dc85bb16a500b62358ac510721eb4017802d0ec21e6c3cc879716b22d741a4859109ba0a3c396843d12be230211ecaa515ae072c31991b51a3216ec32287350c7a174c3e680f119da193c24d879b0f2e192c299851716962dac5b4846d08ca47b411e824715812b5e3cc879b006e1a1c1f286850f9a110c1f08a08954b46d43e681a11a4643543358cc693d32a9427a47cf8dfa2d723e4c2ff05551ee641f83fa8c67435431947a3806e1cae36e87a08c6718cc66184cb23411bfe2b9832e8da31e643ca91708d9b07e434343e79682058451840378f361e548c486bf006e0f9c2658633981e013464343e7a31200dc3cd87950d7e193c31e84cf232e330a076c56b0a2500de3cd87950d8209d401b87cf009e308a01bc6332312193c3228735006e453c009824717a608aa01bd0d50f9a18cc3ca879b0d7e19543cc83e507c20f4c01b8001001246e411180ed16aa1b3419783e702611b363cd87950d8209d401b87c90c66004400089e90caa1b4436682c88da319141ed8225031a01fa366c3e10c6600dc00891d081db0f9486a83e10c6600dc00482230f361e543e686bf0f3203b41f3c41b0d1903b631980370022000432f89e90e6a43548c486550f321e5432586450c7a0f841ed83d30e3e0cd429e82f30a1e) (ReplayFast.packedGroup 6 0x840228b90a31b07240e181c5038e24a44bf898d1556076a421d18d10852aae0438b7b17892a8e06a80d3006d26760ed8b7b12a32f143d5c04d17a1076e4ab8bdf00020f7c0e481c307b20f8c1e881c717b2076c0228b910f562f2400b8bd703f6254451c899d135e2a8c0f682f5021604b45e64aa3838a071c3fd87f7107e1fac1fd81d30a2a0b3408049af8392070c8f747ab838e255c5ef864d0c8e03443d581db0392071c0228b9117b2255c06880010c9a070c32380d502722f3409789af00422aac33685350ad62f8a4d7c64d0392191c4b3c53d12cd25760e481c7154626bc010895c8f5714f429089b483b72f6400083df03860f640e391e117921eac17a812d179a0bfc1828bdd17d21b8416381db05e51eae0fc81c90386071c8f68929131a1eac8f7c2590112025c5e247ab92ae2f7c1ef83d907c60f443d58b91001a2f5c0f687fb0fee20fc3f583fb01b2074a3d5c02f0f5607b28f6c1f912ae2f7c000864d07be070c1ec864707c60f440e380d501a600dc5eb800d03b62e4457581390a662f34097856b23d719b45f151e187be0f8c00b800b0445269e00f895717be0f7c0e481c507c6071c49a897f0042278c4d38259171e0bd40f7822317b2005c0ed81ed179227dc3fd80d70f712e3e0e381c512fe070c4e88001025a280c0858bcc934f07140e189d10392269c49a495780020f7c0e481c3038a0f8c0e3801b001e005400c8bc91722255c49a89d112fe04e40108bcd13c604b411181ef134f025c8f589ee92af003c00a8b9107a20f8c1ef83d900362f5c4ab81f903f6269c5ec4957801e00545c880191792006c00083df0392070c1ec83e3038e478409c80d3179a04b45c782e912ae294454d822303de025c56491eb81122f125c7c001038e070c00a8bcd025a2e3c191866b17d14786007801500360f7c0e481c307c6071c494899d131a088c0438b5d1789269e00a801b0032079c000864d23c2197c34581f523d6269c1908bee934f2f241e883e307be0f645eb81c705d22f7416789a6a3d72f2400083df03920f6409c80d300422e3c1748956a3c32f241ef83d9038e267409c80d3171e0ba454d517b87be070c0e283d907c60f448bd801b002a2f5c1118b9117b207ec4f18a3902be2f428bdc3df038607141ec83e307a245ec65b8bab0026327c11181fb13c628e40af8c7e80b307240e2805900ba24d28e8c48f0d661d2c22f51cd8dca0dcc3ab51c786a60d2c0fa51c585c6060a8e1c5bf09f52516221841e92572514085892aa377010c01e859509de0fa28dcc29f052a026a476c28f09ba10f22bfc34b06a623b22bdc57f0c7215ea8dac3f107da16542ba456787da0fbc27084ce82570334373812b059644d41db81b50ace46d2095c6e7019a0ef409581b5236b187c28951b18b7e13e28d7c59b0b261082129c65505720792128c25304a20bc28d1c4f72343440c1fd5197898e1172192c32503ed464e2a684f6a31314841fd80df230b1f04420517d89de02fa8b8c603031945b6105800d0cc231340f191bd22d307d41dd834b0059453e33381e2a283091c11550ef878a18ac0da479984c208943cc4cdf845608b4122823f04d60bc23ccc20d045208ac684879904d60d2c66f4cb1848e32c286ac2490cca1ac2694c66122a932c6114822b0eee32c2355c5ff0d55349e28b8b6a9a47091c12484a49a4318743a887889a3b0f0c1dc822c9a330eec1d9822c9a2b1dcc3ac4d038036199c66346ab8d561dc467ac397045533c61df8788913f117400d8667113e117c89f859b0c3617c427083e899db1174230841f0846135630c84d499d7092433286b4998718948984cb18026091c8e58cb11986079266fc39105e1336e3b086f8999f09641144cc7845608a40f081e519720e446634cc38722330a663c3b519870a541784cb983ca0d4c0f04219801a08640f14cb1848e004c8e5835303c932be31281b4995700341058c98994f17e41f44c9983c20e640f144a38ae604c224fc4a30c86127a647c39500f120162438804990f10ac1fc4c7b827200ba5f3c26d17ce03da63bc22d072608a2637c26f0451312610981f289ab165426a4c2f893a1ac2611c24d183f0dd41154c1b849e1ff403f807d072a00440c64c0f890a10e41f44beb845a2f9e0f9822907660d345e34bd3845a2f1c114412b877a04ac31281b6862709bc5e98be7076e06dc11481f703e60c4c5e34be784de08b25e9c6290c561b1a5e3c29b07260bc25e1c52107f52efe106868a97731f044384b7f8392071c5bf4b8f97b22e245e64b8d98f205dc6164b7f801a2dfa5c4c1c3038e47aa5bfc20b00792dee0e481c316b92dc600b81c5038e03148a04b6b96ae0ff25afc37d0bad2d76136809696b7118c1fe4b5996aa2ffc0268c7c96af440c27c4b5584ea07240e180969697118c03d4b37803203fa592c1c5038e031407f4b1d8dce143a58cc6af0d620e74585c5ff0edd2c1e13781f695af18940d84acf8b262b3631083e895831e0438f4abb8dca0b2255cc3b70c3e06ca552c6e5058d29f60588009109601ec533c39f0319285e06089e7852e08a238bc71717dd27062c984fd0af126f6065856d0dbe143a4d8c623077e1c743c44955845a08a41c9829d04ad1f36243845c8d570e84355877080cf16941ae815c80cb0194031806712a901964f380651269))) (q (ReplayFast.packedGroup 6 0xba2421c8430831480e22f84df08c14806007840aa3ff03840b482aca3fb14648fdc3fb107a21b48f051f98c561e228fbc27104c60bc2563c015158d47d642088710a32478422a83fca3e70b3c8f8c1d5055a47be11791ed86c208aa5d6c43922dd2b3e26f86e30da21b8c5d68acf0a2147ae29288bca3c3146427c51d58ad2108a207c3eb081d47263de87f0a31b16ec8b9c4f9224344843a14aa78f9a186c22f47f784e202c4178814f00791f9e1d4836f0fce069202cc6470c7e1fdc27980590ba927de21d865f0d11016655380590392071407191c880b346348b98413154e1164326863f03920714328864712a201ec004844f00b227dc209842b172a01344ce51c9898e25428c6c4c7154d45ce55384c7154e45cc8bdc4bf180945ce553804d097e320237fc3df03860f440e3812d0dfe04ba668c01101fd016602c802e9837145c8d09180975730740268c908f57011c3d54aa7975607240e1809912a32a9c4a84bd79a0a19ac65d4baf8cda19a46644bab88ba118c0e481c501c6269c5d54b9188ba118c0e481c317222d3c04c8bab8c8e1fdc326863f0ca216a469389f697231fdc279863f0c8e1b742eb4b8f85a22c8e3b0886e95930cac0964aab8a9a0bfc46a49298a9a0bfc87a47f7931a1fdc50189288fef1fdc553c049008e2fd23fbc7f712a1269e0e481c3013124a63fb81c90386269c026804912522f124d3c7f70392070c5e88c81008e2fd45ae89a6947319b466240598392071402c896500ae286a494cb5d125117a60e481c30bd1280e0e481c3098202623fbc98d07de1fdc0048a391646263451c85d1038a07243fb800900f208bc5aa890d038e2d64501804d17ee30841b688b7059a0b3c5f680c701f9280e0e281c90fee002403c822f121a071c6398a0303a22a8e0fc803c9407280c0e481c50fee002403d8463038e1fcc41f83f9084a00fa3fbc7f714732d544f749b78ec2148416d86f8912f19ac66247f7940626dc5aa898d0c7e0f442e887f7009a12fc21185690f123074363826f0cd62fea3fbc98d0ba2280c4db87f7191a28e425f8c79039207144868ba118e60fbc31f83d907a211742318897045e08ac1bf86e70846107c32d85690f122a6e33986be912f18fc1e889af16e610943f7841d111615a434f8789112d28e64c68a03136e294451c8c6e94a312fc22e4a3987de11648ea4a0396aa26340e481c501c6193431f86510c8e27de601804d18fd26de5aa89b713df30444f1c04d191126de5aa89b70c9a26340e481c501c6194422787f700aa17444f7804d182e2e54610842b13c527be2e8864d039207140718651089e01546468c97133a278e017807b00f2118c11783f91076222c3b086a2936f30140268c80936b33fc21589af83f62aca4d3c66d18f12676640842b174122de45b82ac931b2d544c68c0b009a32124c6c051009e2fd24bfc42b005d259e13a809692af2e740fd8c4e8fd3070c0e380cb0fd1250663c89358cda3202494d1eb17b107be3f087d681af193431f86510c8e300c28c8c1081ab32043348c90805f19340e481c50c8e071c4ab80d7002200bc49a892903de03544b347dda39232520f7c1c50386035c00881c9005e25044bf8934805f000406b80130022002401787dd131a2e6401083df038607141f181c713a2278c111899d03de04b4501810b184926760e281c313a2072404b899d13dd263606b8011001200bc5cc87dd00420f7c00983e3038625fc51c82230392070c4c689a396ba2fb24c6c04d185125fe0af8c288fbb070c0e281c712fe26340af87dc933b02245f647f78392191c2478c1a8fbb035c008802f185117a62638098805f035c00489570c9a18fc0e481c30ca2191c0e387f7131a021c017917b16ba300a017c1c703861fdc4c681c512fe035c0af801318e6071c0e187f7131a07144bf80d702be00245d081c703861fdc4c681c512fe057c04381c917ea26742f483fb10721eb401781fb16ba31e22f4c1c90386071c3fb898d038a25fc0af808717ea025c04c85e90fba06041c5822513451f760e387dd0f4a179c35d89b6933b035c00880010a42193432381c7136a0fec42087c101be0b34167917318f91fde00081c7038626744ab80d700122eac09c8c5b025a008400980110fee193431f83df03920f64328864722f62e2466882e9059e294454d808703de025c601499d81ae000400980110012267401089af174a07240e189f7134d26be00080d700260044004899d004226bc4fbc04d174126be0e481c3172a026433684cb175d269e5ae8b94933b1fdc1ef81c3038a0f8c0e38aa313a2278c111899d03de04b4501810b010e1f4c5f8499d838a070c4e887f707be07241ec809713de02245ca813917e22e245ff82e9059e27da3fbc3df0392070c0e283e3038e2e8c09c8021189e04b43fb89d113c6088c0f78097133a27ba3fbc1c703862e8c09c8c4f025a00841ef81c907c6034c3fb8a9b14a2088c0f78097159226760448bf68fef071c0e1812d07be0f641f182e917120ac41118aa71472058463940d78386035c0e2899d13a1035e0e481c501ae267449a41db8f72206a06bd1ed231a255c5ef83df07b20f8c1e889af23c22aac5ec81db171e269c17a8b9103da00343fb80d717ad47b65e4800b172226744d340d7a1be1fac1fd80d703a547860e481c703f2) (q (ReplayFast.packedGroup 6 0x1e9c42784d105022ce435d8aca833307244b181c314e206e435c86b715962ce4140861509a220ca079c1c7015a26cc0578b3f040a071450881c912c6070c53881b907b2191c2d8828f0b220d241c780f3033e06740cc83c914f2467c1b240f3871e17bc26e828f0b220d2441986350336065c41785e702ee03ca057c205015a071c4d981c5142207244b181c314e2029c32683df03720f6432380af068a0cfc5548b0f0cfe119c59e84d709ba1dcc399868307ce1bec59885ef0b1e0f4a102c0ad038629c40e283d90c8e1e3c2d840af815a184c2dc8545038e26cc0e28a110392258c0e18a71014e06e41ec864707c60f244158c9514f20dac8d987ff1662154c55480210ee60f9c33e85ef07fe081459e81cb09ba1a540578ab500aa095a2a9c0ad0c2616e42a285528c27070c53881c507620eb426b8467161d16e60e280ad1422070c53883d90c8e0e3c2d8c77307cd154e0e389b3038a28440e4896303720f241b5868316610dae8cf8a790b1e0daa2a2c1c912c60a2c1478aa90cfe2cf2257c64d07be1c4c39944678c9a1c545f743e58c7e0f7c1e88789065e1b943ad436b8046136c0a38177015d02b60b280ac8613008414587dd028d02b60e280ad1462097632383d90ee502b60e181c513b20ea40e489370a8a1d7c1c280ad145e0d242c883090eb20974140828f13e21ae4516425d8ebe1d641a4878f038a072449b81c313b206e4427882910ca22ac4078887224a28b435b86b9144e27c430a808b095e19b412e4309838a070c053863f07a23494184878909ae070c0e289d90c2e1e3c0e4893703720dac516828f09ba1d9c419436b838607144ec86170f1e072449b81b90efa237c470884f05021d9c4f887a70d76134451343098f1e07140e48937014e070c0dc86fb0e5a22e446288d9109e0a0414789f1145a1ae43bc84d6815b1d7c2a280ad0eb2029c69281c5039224dc0e18309145a1a4c34a8a3d13d60dac5e080230042287434189e486d707243288647038e0dac341844b222600f21b5c1c907b20f8c0e38045007e08744504309838a072449b81c70cfe19f44f2804500422f02056c64d07be1ccc0e181c513b2151405381c70e2a1c4c503813302161e0463640a78c7e070c0e283d90c8e0f440e387350ee202b43c483090e2a1c4c09980a708ce15141b5816107ce28ac1f28a0686d7070c0e381330c8e0f6439a8771151a298c543810f06d5119e0e181c70266191c1ec87350ee229c45a08b3b161e0f96088836b8ec2319a053c7350c7e0f443c486fb0c8e0f643b881c30372071c2d885bf0b720dac1f284670f1e029c0b1861314ba29bc2c2883110f2154a053c78f0386071c09981c9037207144e789331402283c085833f075a16142a98c6710f6445c3b291a710521ebc053814486d7070c0e286fc861302b432383d90e6a1dc40e181c506120dac37ec16f02d21cec4ef436b8e6a18fc1e887890df607240e286fd06d6184c0b1893309ba134450986b714190dae1b583e48dfb070c0e28a7502c62852233c1c3038a119a309c1c9038624fc26e84d114e61adc53643e5838607140e3897d02c6262a1b5c5b90b6206e421e43658bce05dc0a143098e6a18fc1e880ad0f121bec32383d90ee2070c0e283e506da0d941b586fd061228bc0b08a8a8613151437d81c9037207143c883490b221cb445c88c1118a207c4af884f118610f44c181610c2a184c0cc8937144e28ac18482810d7a1c744f649838392070c4a388ed05022a2435c8a44918707240e1888702c2251c47684d115121adc53f48878392071449b88ed09a228b435b8a268dfb191c1ec87350ee2070c0e286fd0ec628c237ec1610bde2a322a2c1c3038a071c4c98161130510f63c883490b22478c39643e58392070c0dc81c5038e29c44b18b41142226cc59f878f0bde0d242c8872d1182230c4af88ed167a1adc59c861509a21e9a056c64707b21cd43b881c9038606e40e281c709ae1e342a2923514e2258c5a08a111366185c2f7843d051e0a2c1408b3d15520f9433f86810d762cfc5988b390b22008c26d808b110e02b43d28177015110f60e28a110c8e0f6439a8771168217bc1c781c314e2185c1d881c7136607244b1878d037210f442788e10efe48dc59e86fd167e19f459884db0b1e20ca91bc1b9109e22ac0e488ed12c510f60e18a710c2e071c4d981c912c61e340dc834506922aa459f867f167a1374341843d166222a42c787a68617207c18545458386071439e87390a8948d60e181c50e6e119e2338a76a46707240e283d907c6095c00a807aa46332145e88471191947360738158841f0c8437087810e42083c91882c6841f1b8419087810e420d5c0fa83210dc21e04390923306f247343e986790cfe083c32d86bf05e245e41f783ed0ca2133a919c3210dc21c841659231800a07d433c865aa39b0dcc8e6839d058948be1a58334a45b152c5c2522b8ba21e5428585f9245346bc1f440d981b20ff2913c29304ad489674292238cda39fa910c41f0846109429f91a2a43f0314064862903660f2c1e683bd076e0bcc162521d80a2486e0278e6aa433145c28d8f02a42f0dc411552158c3215da909c1bf0376153408a52118c4a06ca603c0bd180e02fa907c29d01814836243845ea41709d411652098842138421152078b32167c28552058732) (ReplayFast.packedGroup 6 0xec606482c68757177431b85da84cf099c0fb43a9865607da1d3c6e106460b1a1c1c5f50edd0dae1cb87490edd0da627280bf034602f21b2c3d90c8e0cfe8a8877286130d24396428f8ae61082140c249044d09760b089fc846f0b443ce84f6840b070c0e38001025d075e32e86d30d0906e63c0875c834319ac6484045845a09d402287fd12a1067e3c4819b8da61b0207dc4c708c103ce5e880a3174102be3709150814f123c22f409d8ca2191c1f783eb093502360518bf4811731fc3268651133a113c017404581e603ec0e28045015e02740e483d90c8e08bc03f8bd1014e01845108a0b01161cd439d87711445022e04680fb038a0114057809d039208bc03f8bd1014e0184510860f1416323411b83d90c8e325c3f38d150116089c35e8a1e814f011407d81c9015e02744b0896b014e07241ec86470e6a1cec3b8896c814f011405383d90c8e067a079c1c5008a02bc64281c9033631cc48680f2833306645a9873d16c1067e64b87730eb5066e07d80a7038a011464680af013a02345c381c903720f6432381c703961dcc3ad8c970ec21a8c59a8a2312da26e455e889b113a0ea41c19233107e1fd463f83f9233607442c783450611066648287370e722cca0c8c26f03e505fe01e8ba081f707143288647015e128424d8015039201e41178045191a243463980a7013a0f640e387730eb6325c3b086a3113a22643fa888d233630a407d8b25018a14540d080fc81f731cc1ef81c9038a0f640e38c7d05d60b444ff8ae9135a256c1c181cf0df21bd401080fa814f071402280af013a321464683df03920f64328864707c60f4405386dd0dc21b7c3b88c9718fa322c3b085bb16a612844868c7305d61f3a079c04b17a1029e0228c91008a029a057c22d08c2011425f826f128102766428c8d03920714231923108d601fc486923318fd0236022808d013a1e0464880a7845a09bc05340ad869216448c840a78cd631e204ec0f3011b011464b8c8d0ec2070c0228c970c8e0f643b8808d014e18fc1ef83e307a22a3453b873d07062a643c4809d015a0e9c1d28369149629a463e86bd0e3a100c2308c8b0b763212056c1c30392066c4a6409d838e070c4cb833f069229a42338a96811b01140e181c907b2191c0468771192e02740bf8a8d14ee253439e8a990d721adc05780ad149505fe0468045192e1d84646409d94e62a2439d8a92811b070c04680f3013a1ae435e8a80813b03cc04681c3013a290c35b8a46813b03cc04680a7008a070c1ec8647013a0644057c1c30d6e0974542409d8f02070c5c3864d07be07240dc83d9038e1d7c2f7838f0eb61b9439980af0d6e29b44c7894315060e9c14083490dda0f2404e8a52815f0e3c2f783df0392070c0dc83d9038e2654539894915220e9c14083490dda0f2452d809d8fb205fa046c045015e03cc25381c90386066435c809d17ea09744a6808d149502b604e80ac8333191c1ec81c303231dcc54940af8ebe1d642538735008a070c32683df03921e04648875b0dca31f439980af17ea027435c827b18f20f941808a64815f070c02280a7170e07240c880af127e29cc04686b9148106460e481c3128e2a2435c868e815f0e3c2f783df038606e41ec81c70c1602bc0c884d1033e1ae44c38a490b221bb44088199147d067e1c785ef07be070c0dc83d9038e265454885910dda204452d8199a24e05fe17680d102fd06460e481c312761ae44a440af871e0f7c0e481c307b20e9c046894b0dda24f417680d103221f5c411836e814f01140e181c50392273c4ec892f014e276c12e89df0e76325c3ac86b90d6e02ba053c1c50386029c12e89de815f272404e89d3015b02345fa40a78d92070c0e289d9139e0114646864d07be1d7c39d8695192e271c3ac87810eb61954372873313ba1bb44e588a50d0d01160e481c3038a029c05680af02de05a4497804513b60a3c26e819f03ae135c1d5819883af067c0e280ad015e05bc0e481c302d224bc02289db09ba1e4c0dc83d90c8e081447688a90f4e17940eb4205838a070c0e389750b0a16444eb84af13b9067e0e280ad015e05a40b781c307b2191c0cf838503af1dcc4ef419f815e02b40b781690386071430684d70c16274c35e89c9074e071c4ba860913ae12bc4ee8349039224bc02289db0337137414781b92249011605680af02d205bc0e181c5008a183430584d70d6e274a022c0ad015e05bc0b4819f0336070c0e2825d13be17943c781c9125e071c4ba80a70c9a0f7c0dc87a70c6a20c440191a71092075c4e88023086a0fcc10289dd0cfe1ccc0228bc10f021d62102c1c3038e07144ba864d0c8e0d243758147165227520ebc19f0386071412e89df039224bc0e3897507be0f6433e868113ba27141a486ed00420a2c0eb89cb028e072c06882f2833f070c0e381c512ea163c2c889d10cfa27720cdc0af038602b40b78169038a09744ef83850f1e072449781c712ea029c0dc862d09a2136c4e989d10d6e1aec33e84d7139227741d582810692318a057c0ad038607140578167139d06663be8b2b11b903ce1ec86471a2902be0b680ad838607140568a7101e62cf405783b1075e135c35c8aca815f07140568a11038629c40798b3d04ba0f9c1c785ef038e26cc0578b3f0b220d2410281c912c6029c0dc819909ae185c3be88df11c2))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc87e83fd08aa13e24c9cc39107a21b4420881d08d613e42de8e6f131f0b44512898b83d20aaa3e4c2d10f9124fe3d388a5127d261e1b28715187225ae0288e788e2b20f443684f900a216ec73e43658e0e22941b240538e0e19546058ebb1d2e3b1c0298ec50ad21c5c75282d10a7610822a1c2ab03f647a440940538a86014c752454385a214ec1478e6105fe0aac464881b102620fc444896b07f914ee2128443006e07ec6a1405389e6302c38383f30caa014c29c80c50e2914e629d86410a71014e1d387070caa014c7258011018a0414163916b06221842029ce611812303416d8053108220f43e0886d01c213e40b38e7480a70b6c1fd83fd084a134c23a898310ce13e427b86090a7e150c3d7841d0992014c0b681b114a9260e16d87eb111225f68cd896b8d32332a4a4c9491d0d258e2b4897292c311ac69385bd1cd5237e32e88de92971dd43a24905855220f246fc67511be488c33689049047208c38ac2c70e2a45aa3e2c2ff05a204dc3e242a98caa206444682a8920b3a6474d8e970cae241439ec70708d6195461c883b108220f4445881d111a1cf474f8781114a0d9474882d105531be437b875f0e521d5c390836105ea0aa239ecbfb0caa26dc3b08e430d461be4063822f05a208ac3bb873d1d2125260288e6a91bf237c45287072446197432a866d127d1c4e44687f086cb1e0432b865506fa1c4c1b28756927f145c74b8bfb1d3630e4420883d103a21b43898e9105a20aac27b82f50a7e16e2389d12d06fa09cc38982c491bf197433687a691873a942358ea8906339842358e648f4f3a5c74f8e9b0b761ade2358d268ceb230c35b87a7129620c416889490caa24fc3c088a511be1ffc3f38ebd0b9212fc4a2877308ba44a46a284630cea19c40fd8a9f23ce2a8249fc7a710621adc49f894b12920b444ad86550a2a14844a1896108c21174329848312c61dec2e58e4907d215644b94963928633b475e4961896612fc75e8e49018e00444b98511020a1564319495b929a12fc22e894508c60ff4512883d03f622346a38cdb1a952536761847d1d7d252e753877b1d45252674a877b1d31230e33688c29287071c0e2810117d9250632a86bf0ce21c8249dc2f50e4524de29f893385ea1ca439148c38f4e1adc32b86551cfe3a643ff88c3120b14848d58e428fff1e043ff48c39d220b4449f8e9f1d3611f63b086f9116622bc45a883f111623343fa83fd08fa1a5c0ea47a78d6e24cc49d8781126e1e9c28b87e70b92230c1b085a9120924ee49986b7126e24fc3d38517127524fe24787fd078e45fc12783b506fe1aec1cb86b2927724ec2d4845f08c2118c25f83fd1d863afc41e82d10ec22234665493b89f2219c86f83fd08c6117425f8ec3171e3afa49bcbff0d9a3a8a39ccbfb0e711f9e05387e692671adc336887a920b0b4487f48df8ffa0f1c8bf824f0d76474246ec8a50caa1f9c2d485c909f2230c438836106f6207415782f105ea1cc439047e78caa1f9c22f48d9885607ec01b48c58d7a1c9a43dc7070caa39fc748851705a221ec168851710f239b2461c65504561ff45a348ab845e236a452c24b183d228624683e8913b08ac12582f122f2191c44cc5d70089221e168887890f73a7c3c0887b0b721c8429f872909ee03c437b487b85a22fec17a8d1911920aac117881b183e43f417884f7062e153472c487986da16fc87f4833852e01e2418ce850ef63a22411c0c5019a207e2908e4c86d3195c22e836900fd1ffe2e88795014e1f9e2468c128fbb12fc1e347d781fa450c08247cf88ba118423185a916d51f2e45883fc8f4f3a143cec4bf0efb117423084630b52349a3bdc4bf23a91de62d487788e731b3474a4737897e488235bc7070d6e1cdc39c477988c6117a3b8c0e123361d960ba822f01011d667688c210e2d1ce63368739180a12fc5c884608e731c1c32a87390d9a0ddc1b88ebd05e203343ac473d86e21d9239bc6fd09e61dc433687370a2e1cf23b8c4bf08c2194c366863f0bad1d96178875986220b1a39ecc050cba3afc3b0873906c239cc2df912123611ce63838655045a08ac162827304961c4a37ec6550f020df43ab822b0ffa1bf239bcc210d9a3b0a35bc3a70caa396473f8bfb0d6e3a6438bc0cd095e0b1c38ac37706e21c4e18882f08e0f090413282288d6f2fec3668e950caa1adc74f865d0f020df43ab822b0dfb1d742fa8a328d9b12fc67646b78a2e153427b865d10d6219c74d888b119a1fac86f88890ec20fec1fe86f308fa109434b87290d922e2c0e840ad837e02b234ac3ef22a506661b08198887b06fc21e4437886e303a349c0110d990f4e26f83d28d1f121c5534635a41e285a316cbeb03ed081e13082068c27002438343098b220c22307c59f2399183637391768c17111c8f542538002094a076c0cb01d9179e5f387d28bcb18644e045dd81922e22189c1c30625176e3308bbe8b731b7489545b18dba2b021d3c0c9074d168e1e291f88b0b2dfc8b644f18b2e1c5a151c4f10545154e331877a8a8b033458e44dd86ba1f2a26dc3b91a4100ee2d1803a89b31b9c62244d78cce44fa257c6e717b5119e30184d8886b0fbc32d440386b205621ffc6d30d0d0f9e18f83e7238e0ec21f3c31f01920ec4165839105e50f9616881d287a7190c32484e10a6e102a1e4c37123ed) (ReplayFast.packedGroup 6 0x28f60618b20946716043f9881b10bb28740e9473d8cd2197439e8a3105a2160440d88b305561bdc17a872910ba28b632a87230e42164c5164a319186396c517c47307f91cf6334865d0b021fcc40d88b30e7a0b4487181d303aa1bdc66582ab070a0a14394879105ea0e9405689a9145e2176769885d0c0d28be32a87230e421664516c6230aed1cf639e8ea4863f031450a82c71da63b2418f8c391cce11ce41e886d232506ee4ed865d03763afc51584731d4528ae168873f07fa21044eec7f50f1f20748f8473f88c6117c2d484f910de219c34c91d68c0f0b4427b82370b6b219c3f590df03aa1a641fe44738022181a0ddc669002247641f986550376271429985930b3e1674303847305a216043f9881b1166074c0ea82ab055a1bdc665828505ea0e941c287910e4602b442e89aa8b0320fc87e89dc88e7197432a8e5b1d523aac2a691930b621c8c38f886910d6219c756876b05ea1dd48af88cd21be1d8408b83fd16ea1cfc23984750b6a10f20ddc01123b219540dd853f142e153420b8a151caa396c1688aeb10f219dc2d88e68837700448ec81e709ee219c43887eb21be20741fe83fb08c610ac22f845d0c3606c4303858105a208dc15582ad03a6075452a878f074a0e1419e8285037620b2303c657223116061f989d918d104ee02989db07e614e409d86550cba16047258e491c9e19a461c8e51108220f43fa886d232638f41f3832b1c8a07d40fc83e48b03197432a82db0b020f9c3038ebb1d7e3a8c2358a27144a204c50ec1f91a7e0aaa303c2db0cd2277c3fa881d236e07e40fa82f5065628aa2c0c2db0cba19542c08ebb1d7e397c2358aad144e232c4208813142e1f0450f80df1d46043c155458185b6277c3fa919b045e16044ef87c101c205d406f8669119613dc23185ed10ce01fc86f888907f61bdc20a84d3087a2bdc30384e5099d04ee02989db0caa197409d83e7143a39243348e5104de0ea250ec1e705b6287451690df144e0fec20b8ebe945b204c43384f90b52117c23183fd144a20f40fc888d03ea1bdc17a832b0e0228ae1558eaa943b0b6c46584f708c6219c22f87bb0fd6437c44489830b52038406f91b723360fec66586f7183230547548027068a0a141c5910111aa0e94416413b8276392471e854d09ee219c86f83fd07f6118c212842b08ba287469c413b87e614e409d4a1d8012084c0f980430d761374346413b8cba195416d813b0a7e285c50e85811cbe287c7518a2710260aac17a810f0e4613744d44a27a1be260c1fe4a2390ce21c43f58a21903a47ca50fc321058a2b6489a811114a9287675f854d1cc9285e42e8e5f0a9e3b0242ec6690a9a399a2c0c2db13be153420b87c123fa03840b38e5482770b6c32e8451119613dc57d846310ce15ec22f87bb21be22244c186fb242a038406f83fb0dee3afc73285810bda04ec213872d08f621744604a15818a284e19082c693b7276c7438e890cba25864b08e8a94231d841b6917293b72fdc36689da941f0a3c1958b82941b084c02149db93b63a12505c65506561e040fa8a078cf21c824edc9db1d110ec618f83b094031de41fe49db8cd2276c74649fd8f021f9a4edc9db107a21b413784f70752153472b49f186c216fc4f6c76122e527ae32a82d315f60aac20b82f515d6279633b872293bf21c442089dd89ee105c1fd49db87f610ac69e89d984de31224ebc6572355275606682c693a710ac1fd49cf86fa1ff22afc4410abe10824e4c7290ded271e40e8b48938b17c42fc845e938300448a3465388d6115a029c0530ca626ce4d989b99d92014473d49b38cd6261e74b80511cd922467258c391c9d1f767648ecf09ee219c86f8c390cba3b4a329c98700a61f74448866b0ca5250e28a85211285194e28a89930caa2fec74a85170a4212fc74c8e430ca611844b985cb136522464c98c1d1d82224428b84bf1d9e194c2b189b38aae0fa23eec98700a61ce43ee853f0cd622464c98c1d1d8212fc3298461083a110433983e90c3a1afa3eec739112219ac4c98c1d1d8212fc3ee865308c23b4c2e585d107d226cc76a48918cd63b0476784bf08c211742d48463112213d24d9c76b0aae44743b08b64930f014c4c3499d8b3226524cbc0cb018e38f24cac0110205264e259848308b9261e33688c492c70df4257493f8cae068a46fc22f199d23163348e9c904719ac74647c58ba21e54567846080a7197402947598be20fa238bc8410eb119d6212828e86cb110c210405391be19d432a87071292014c28b83650a2a1954290894310461c5c32a87c50caa23142b4897300a238fa462c0511ced1f167518ebd1c9226f4063801112e6397c081853f0f891c5e74a8e9912c6390a1b2c5151d763b14290856912e6392a029c053127e0d9438b80ed1d9a3afc7548569130e0b442b4865521c61f2415583611cca0bd411688c52339261e40d883f0eb343741fd40ed9872210440e846b0eb2263c32a8bff1d4e3a8c72d919d137a03b406584c90c9645623acc81d0f921cf60288e6e8e2f3a6439e8e9a86cb1c1c32a83650eb2261c7668c170e2d261e32a846b18721d8441d883d1116233444686a30de608bc394822b06c21d0c3a085c10eea39dc86d8e72927f1c1c32a8987127e264c75f8ea905a22654732828f084a110c01b81fb1a8d26563e4881b08ab)) (q (ReplayFast.packedGroup 6 0x18ce06380110a56061c08244db8022031c3b284db0aae158c2b58569018e18ca3b2c1c7038a03f2319cbe517e61a4c1f444db818e19544b984232412144c29591af0c3618cc1f481c701f901fe32e807e84c3210441e881d111a0aac49986f680ff014c1d8813b07e619544eb8a6504c221043fa881d14da294426d876503f207cc0fa8a1f03aa08bc03f89e12412126c2fc85f30a1527865368bef077615ac19883dd14e2107c4a2843f14de02fc3688601000201e203fc22f143e07cc5368a650caa2784211836524122a0403f8a83852e02fa540c6330a1617f429e49e1845e29b40fa8bef03e60eec2b5833107ba29c420f89450ce610fc53780bf00fe17f43018b0315e22bfc4ac869913c129c620d8bf88ecb287c0e944db87e6299432a80cd058e0c343b284db0da219ec24d84df083d1d961f98a6d0eca15143068a698be214f23b2c0cd0cae001c0048655058e12bc1d9830d1502191c328876494a30fcc32a8a6914a2120c246853d14de108c22c850a94df15ac2b183e9183a2fc45c08bfe94db155c220842094d30fcc32a80cd14a2120c36887650a8a46bc29e476587e6158c2ab853d07d20164288426194ca0ff41fd8463084a108420f856b04c212fc461883112d60c0c3b2496b9da630e47644765943e29a432b8a7f14de29c43b286f901be001c4b580270012351a130c3fb084a107c25f8a6d04c12a065f28b9b017e0bc43088a8084c3195406682c706320c3413084ae95030e4c03f4a6d981630e460b4a658caa15a421084230cee19ec38f8a638d7a07ca4ebcbf70d9a2522217c3fb108220741378229045a08bc1b0842f055e07e417a81f087630ec44eb813a876319745318053076204ea4b5c2ab117e206c34c8c4289b71b44536849a87630ec426d8a1f14ca294c540896b1d7619a47644a819d4619a47554a7f83a629e68ee87f094b7229452d4765800229c453480e10eca22fa53bc6d509ce1a32537c8b3116a20fc40e8a6e94eb17d43b54a7382ea0202538c7bd0f7e20f440d8a6f87fa0aac4614a659736193c583832714c929a67278e4512d6392a532ca1f13620bc46058c1712d62ffa4d8c26f18ed136e32a80cd095e0f9c16381bb1426291416d84da84c30dc4532826105e1136e18c830d019a19545cd861105e20dcc1c98a6f00fe29a40048213016e29c426d860d010626c454d804289b7195c26d86bf0ce6301c8ad815894e3133c30d86210c1929be1f984630da2289424d81f914db192436a84e7172529a605f851f0c7613943c486be94c7014c09d865d14c60ec2532c371045209041784a6394c6284c5074a6394c6287c327865504de1ffc0f981f7129a07e41098327006e2f4c2158b9494c719540dd8a13019a0b1c18c830d095e0dc452dcb9b05e1294e75f86691da5291672486691ca1284e60e866918090ec632a8e850cd23a3432e8e8b03763a044eb83b093b7195c00343b18caa390416983b11d0e30e4420883d103a223415586f90dee0bd43b0872914823a3a1d8ce4105a619543ff8e8f0ec21be445a881d055a0db473541bb819a284a09dc053027619740dd89db14a6291476283f31d9a0ec475382d112d5294e7268a451d8a197416d8ecd149311ac51281f90321291660886cc943b210442ec7f5103a2172507c26f0c59267621291a092d730e42358841143a2892448c6bb0d6506ee39b89db07e619740dd83b11122210441e881d10da13e427b853f084219ec0fa82f516923a942de8e6e91230ff41fd88c3084a108429f860712d63b1a1d8c0110caa031450a83b1058e0c344488443088244ec4ca80fd1307061c29948918842107c31085790b2626720ddc73713b60fcc29c81bb143e22444c18841107a1fd440e886d111a074c37b81f903ea0bd427b82ab0e02396c5078eaa9307287c32e83fd07f6230c41884250abe283c5cf84210e6614fc58086071c9e3b4c38188d49123287c32e8891108220f43fa881d10da22340e981d509ee1be40fc822f0a7e07d421082f50ce60aac2e98ea89123260c4484a1f85a20b6c72241bb8cba19541f38a1f037620c47328e3d07fa2894513883d03f2219c44681f5148a1bda50fc65d0caa292416d8983108220f43e0886d01be13dc09c853f0a9e287c1b28d4893070b6c1fe83fb084a108429f84f710ce1eec4c180df0012292e10990e89493392c7278c39107a21b427c85bd1c7d291e168885c948b19541f383211cce1c0427b49838f760b6c06f89830272351a521c32b03ea19e43914a2d96ae0fea50ec81d143923763c088dc8377195416882db1c8a0f9c71e413b80a6276c32a813b1d7a19a4767865d1d9a06ec7628c3910821fd45168a151d4e0b44137803103a928b65218e4c83773af432e8ecd0cd23b3c1f98655148a004450a91d91d4e0b440dd89c50a66164c2ce85b1145a3b4417a876105560c4e56986f88377195475e86691d9e2854753801123b20b440dd8e7710822074871816b06262952522cebd0cba3b343348ecf07e6393429c82db14861fcc3f8883f111a06ec4db8a0b1da1290e8cd831f845e31ba0ddcebd07fa0fec2318425082e10ac22f8afb1a8a485400482130b32010a09dc05313b604ec0dd831e94831e04390431f8cba0c7c75d8ebf187220f443684f9147f16f4739473d86c2438a18fc6550cba19a418f86570e7a) (q (ReplayFast.packedGroup 6 0x25ac17983df06ae0d2c165872306c20df436687a70cd63b3c7698ec91daa1d848c64715830e1b3a03ac0e90cae2c8403a453b8caa0ddc16581c1877608b203ac831038214fc07483f3059a195429c881f05de25ac17983df06a60d5c1a582cb06fa1db43d3866b0fba15742b783ab0cae001c0048be507d201c41148a71083e109429d83fb006e1c540fd8d4480e301c403a86048f4f1e9c74c496b86e22aa2418c0e90cae2c84522865505de0bcc1a582cb06fa12fc1cdc46108ba186441340e9873603a40628001059a20c4210842324120d9421284410d9e083c23182eb07ba0f7c461822f12c2462c0e04961897a2282418c39b01d2031406180e500020b3429f8961038220c40ea81d3045e07e41148079129a0a5c46148318fe220c440c8a970a2e3a643e48e62918701e4586808090631fcc3f8883f21fa20641fe84f71062230c3e48e9892c3291417583df0d990e6e166881f05de0ad41cd8421084610941fd88410fea08ac11781d5097e25224a6c0010886010a1cdc2ef056a207c115822d045e0e64179835306ae29c420f842507f648844208e891c9a1fd48cd413b85d60e6c07f40ed80a604ec076489d86aa166489c42b3838a072403c413b913a0044159813a841f0e6c1cc8a8d041d227617789b104de0bcc0f8c211061a07c2159c90513b5083e1eb839b073202fc03c413b82763044507413b8a2e197415982cd02763a1475d8a491d7d04ee15982cd027607048ed820f1d9a2924762420f841e28cc518420f8cd21954062889d1cca39847338c390642083c41d82cb1cd223341b085bb1569070674489611d0d04ee159865505de0f9c0e082cd02763b34762846b0cd2289476781f904de0c840f8413b8caa0bbc1f382cd06d204ec44e8e651cc239a44a1c5bb1645227633486552326160443387f31166437c0ea81d30dee0fec4b5822f03f21ca421283210e4208a435c868c86d30bbc15a91c704560e6417941c19d123a1c7458e411cae11ac0e042b38cba0b3432b83691d0a30144a682b30022001c00880e501d22b041eb83990722020403c8943090612342e780bf07d211345064369913a00441b48657114a001c560c0c5238e0baa44ec36905671954159813b914a04ea1b4c657113a2c841b44a458732285e1c8822a86d3227432a82ef07ce19a4560865507ae0e6c1cc839106d20b2c23183211d9e291450b88ca9583471c179489da38e2272159d1c700020bbc17982b307ae0e6c1cc81f5010201e41098483017d227656080c505d60f2c1eb839111392b0617782f3056a2aa61cc822a88fb464c21591a082770bbc179837d061a0b2a076c053027603b423e887b0cda2aa255ac7610e852aa623e898694df0754515c6a311161fba23ec9050caa145428785110c32171423e8e95180a19ac5378ec088fb241428a86550a1e144430c85c50cda2fec3348a6f1d3903b6029813b120a13cc166847d1d0a3a54515865d1d763a1475f8c390cd6210441e8ec10fea22340ea86f901da08bc3b0822b06fa3b0a515cc05059a1f1432e894c88fb014c23e92230cba0b343368a2a94830bbc179837d06961362515ce9b1d2e30e43348841107a3a743fa888d03aa1be4117876104563a7c1be878105523a4223ec13b0cba014c16692230cda11f474d4905819a031c177447d8caa19a474e87ff08fa3a7a09dc13b1532145c3368e988dfb1954520413b8cba014c37e922502760b3451589051d2a3afc7518ebb187211ac4208a25154320744c549058cda19a474d87a71d2e3a4474e8781120a30e2515caa110f73aec0288e728dfb1bf4029922502762aa443d8ebf14563a8a43dc66d0cd221ec74e4aa9859a19545608e95180a2ad45544ac1859a1954336858117f63a6c4598ab50df21d8474f4abda1e613da55ac0c505be0df4896822b059628fe1dd802c8dfb014c17786fd244a04ec55a8aa11d7e3aec5138867147e4782550c6550cda19a43d38e9d06fa1e0468046fd80a60bbc91282cd0df9294e21580368dfb2ad4550813b0dfa294c39f83fd107a223437b87011d3a2a9e3368ec08dfb2a9c37e894c954f19b42c08e9b11661bf44db8e9e95432a9c55a866d1d7a2a8475f4ab59c8619b47244aa98cda2532553ce991d36390c550c73f1195250e32a845f0eb612345fe413b9d3219b475e405380a6250c09d44998022126454fc18701012a6e0088185049601e254cc5171d792a5e28b8ea6952314847244a5b8c9e296c54887769527193c5454a91845e092c12088bf05e20bd413581f6951b02042758078951726c4137870703ee08b4543c3b305e1228624188a094df15644c983e894cf084c0fa4a5989061174272807b14ce01f24a1c943141d293e283855908be123454049f58a42390240fc517103d272e1d98a6e84bb1954543416f93ea05bc4e5816914b105be0b7825c93eb27d45738163149d2a261ca818c89b72b942858afd02de136a542c74b15091ace3598081072e45c2543c557235e143a542c3970edd2a0623092031599076e0ed82ac94df0ed40fb4a698556043c06f4a658c6e18e429e4a578c86192429e4a518f021d524d2cadb149a04344d249d78c3e06c24d5c9d714ae042c4d549e185b639224ebc111021e2622499c50f14d2144a26dcad714a90ec60ab89a8836f0f040db413b8276014c1d884db00fd) (ReplayFast.packedGroup 6 0x219c3dd87eb21be2d6c3b849dba05a01447d949b9a16a26ce0288fea92fb3ccc6cb8f93213604e416d851b159a037c3de87bf0cba1fc4459897d216d247641980c9018a276c20041fd858a20cc06480c5123a10040fe80cd019203144dc4933845e29c215ac42b178507f606280c9058a20cc48e8401019203140fe82b512662c7415a80c915d2197c0288f5105b6146c21588d9006e2a5c7a64933926626cc32f80510c723bc24d9c0511a9924ce57f865f0cba28c215ac0c9018a0ad46ae8ee105b6146c499865f1f1924ce21588d9006e2a5c7ba42b5818a0ad46ab86390cbe3caa31cc42b0a2e0b6215acaff056911ce215851905b311cc1fd42b58a9a35a45d982db0a362bec8c9813710d2219c8af87bb0fd6222407091b723361bdc0af81f9045e1ca408c822b04520bd415a835f079107f606480c5149218e40fe82d780a23d2a0fec54d03fa3bac2de84fb10ce437c32f921913a63c0a0fec54d027224cc255805118ea31c428d84f710d2219c3d6915f0f76045408b80df03260eb417a82d705b202640d287d301421f847d6802903fa20a2499c54d1266197c56946399e0e3d947da854d0272146c27b886910ce457c3dd811502be0372200c9b30c6e18ec31c8a7d0806100432e849a880702c40008402923b247441980c9018a03344ed89b993722c945958b3500a23d5a59ac0c5019a2cd40288ef6966b197c32e8139019a01447fd8fe108d62b32599d19b166308bc57b4b2b9e7a3e7416d81391652197c8524b2988564622592c0cd1b3a01446b54af786fa08aa4edc655243e276a48ec65d123924ce21585191085247649984a71066195490f89db0cbe03240628a3115ee24747a880511f192476215891d1dc22c760288ed6923b1464421854b0cda24740288b0f9896179c7a6491d9f4224747ba4af795ee2bfc586cf2b00a23bc257fc13915f7146c16d91931772037a57bc54d0856145c4214a3194623574574c0511ab528c65188ae79b1a01446b24a318a9a28c46b68d4d19c635a2518ca3100a2355a518c51900a228c46cf4ae593b618a40d983b7012a08b2499c9331066197c8118ad380a23ec2201c61308060102499c8330caa487c06283f32432129c064893315a52b6e0628001049e1ff48bf83710126020a569c9db149124ce21588430cda19a42a68932949335d40288d5e93b702c44b348338192031406688331492276c79a8f95098e474c230845d213a2aa42318d99159f04e4566c2db0a42037c560d18507f9276e52480cd0caa131c230845d13b612341cd85d70c3e1874405809900de08ac15d8727019a19a45604acb8bee01ea560c66d20e52aa605889b30c3e02624edc45d13b6118254bc1f907192a5628d845f0b5213e443387bb0fd61dc600082db0ee1292632f865d149220cc0628a33213e3ca416d851b098e118422e85a910de1d844ed90a2929314644a44a8da34a0c22524c8331466197c0628a490cda19a4787891d1e61276e2e789da94e309d41144a49898e11842d4865f019219b428d84f910ce1eec3f5800105b6466c8db80e101be08bc0fc8175071a01e47b880b1027235ea522c16701c1276e06489da94830c845334a33898e1df2518d193144e219a419c0cd106626e481749db86fa44b4138822b036601bc04c49b9819a19b4334900f123a41024d9c0b121b202644b7c3c10365256e28c87ce906720cc0628f050a36197c8108949898e1f3a419c65f106619b43349009123a40a2419c0c50cbe4864064866d0cd224cc8c9886721be20ca499cf5f1ed6247619087d290670ff42319196858b20cc162865f1d620144738483380aa03b20f8c26f03e22a2a162c2c518de033406280c900aa03b4419805501da20c632f8e82858b2474062805501da000416283d510610b163ee82c4923b033406280c900aa03b49128833845e197c7578e471d6639742a68a94858b015407680c500020b14418c08300da02042448eaf05e719b474942c580ee0bcc41880e303920a74162483185e601540768c0104820b1632a883305e207041624077831a01dc418483386ee0bc2036c18d00da20c62fb845e903f164c29a47dd8496485a3d3c6370c8215da041c07900fa18040c6407580a603b404180748ef7186c8ac420f928a084c0f981f509e229c2041c083238e195c003801105de25ac1794083a38e00043bd82f301060d94107477b8002195c560896f0ef5020e00091c70caa0bbc1f382f301061dee107821312991ce641f90fd0a3f31641fd436986d22914560407581da014c32e807481f315ac210407580ea241432a80f90a2a143c2b489b3120a195428785570ac615ac28885c5127e227421f83d9038a0f7c66882f2887f22841f484b108b903e63bd866b00ea241432a82cd0e72252449f877b0fba15a428787a7002203e421f8241106608a221fc2cd118608bc48e81d50fe6147c41f872907fa10fc5a547dd9d923524769846b03f628923d3c90507e6195412e89330ad226e23bdc075120a1ce44a482cd0cae3a6c74b8c39108220f43fa888d03aa1be4117876104563a7c1c88b2114811ce603a82cd0ef6104c39c84bf08c217444ad473988261ce23bdce7f0cd61dec746468d8a7e0d92074c5171d8901d60748657164201d228fc7f1111a1bda21fc51f017e10fc346407580ea0bbc40f80e90caa)))) (q (q (ReplayFast.packedGroup 6 0x76a359c001091e0f1c12787fd22fe1aec3594b8385a228823a8c533020101de3a88077009a32245458b758cda3f1a5b6c04d1ded2d9645a89b696c30b3c0e94b53809a31fc5458b418cda3f02510c7f3103647c2505ca8b04de26c41e881dc923b0004246845f0bee020246ec7f514411d46209805304f6104c029897d098e09d42468461013e187c2eb427b898e482c13a84610ea21b1a03bc6610cbe01dc13d8b530cd219b406488dd123a146c54a82db091e3f8c83f9059216221e450590b291bb030c27980c90a720bbc348870716822a5416d851b16c22d9482d9045196e23725b2ca8b141633ba5b0c6910d562c0c3b0905d19e62a2a5a9c65f0cda030c61a8a8b1e1d2d2e3368f70968f0e2c0c04b41993e2a2c8044b3d90361fcc8f94a939db203147b04a8b951609bc5d3427b8cc209ea527ca4f08c109ee549841312fa122402982c50cda01dc263846104f616a47b890452012153416884fb0f1f219c43887eb0f1d2cae5b68814952701dc3368669009a197c7e08c7f15263f9258ec0b100792966058807880ef198403b4a2f8ec2332a1fbcf0101863d8203bc07707ee117c2098a590cda19a402680591f5a2a4c7dd407787ee2a5403b442f81a22c7203bc41314b201dc21780c501922d02217c41314b20134334866d07ee117c28b85810fe6206c217407787ee104c52c8a2f018a01dc0e480c50cda01340f88eec945f15341fb845f0b52104c52c866d0cd213ec43388710fd62074026842f80b210bc7df8a931fb110be16891f087ef104c52c83f308c6123c21780c5019228bc90c83f707fa20f443688cb2326478429f854b1e9616fc7b58b3d1ed90fde1f992191db215348c9886910ce457c86f83f7190e10943368b2a945f03240628b470a320ff4420883d009a1fd44468a2f1eb22cc64db919b16623d725a3cb351683013476b4b358a9a2732217c463082629641f984f3085e2cd4068851911960bbc29c83fd0a7e152c420804d103a3ebc59fc9eb1f752cd62098a59085e2cd40268b3a967b16c43c086710fce116435f4b3b9e962ce60618eea966b104c52c842f08c60134594c66d0a9a000428b84f710da21a441e915f07ee10942158fad1652357a595c0011dfe353c594c21303ea283417a8b25826e045a217cb290cda19a4217851913be1fd440e804d23e63efc7ec8c7d152510be334866d164a105c026842f01863d347ad8c4b152510be28b8eef085e3bb2594c54d164b118c4e64b1d89e6033a57cc31503ed2bbe77c80c31eb12ba609b80de95a73dbc0618f0c95672dec2f34aa99e2e030c7bc4a899e46030c7c34a599466014a527d20b04ea2ae404f427b84f630f41c64a4982722ca2516c521159525f68cb8052923b197c32e90268c0f145c30348318a2e28b234dc03f007a10940fc8ab280a7014c02a869a8ba321a487a8449a2be0bce0b5811880a70bcc06380530cbe136a029c2f300aa03b402982c5106211242e8865f18020b44334866d1d6e296c74945d18ba212242478eb91ce23ad438ac36d0b7e438c367c8d115691746063800108be117430d85d70c861c52224c65f1d410bce02a80ed00a61954036848905e6112426d87ff0ba1112602a80ed00a601b42448e83058a287c7238ea1091a0bbc279851b0a722922179c05501da014c03684891d060b1450f848f1d6a123423180011d721d84537822f04561ddc544837f07ae230a036c00108ba01dc27280bf0d9e0f5c0364151865607d203bc00100fa01ec1cf807680a7014c17991970162030c224891d08c2071c0a8897c85e70154179869b81da197c75742f380a6031c0618055149e118c244848f091a120c26d80ed1cba3ad42a682f31806130c23085a90c3a173c27d86bf1d7221ac364876111161a6a179c00102a2113450682f2949f014c061845f018e16a432f82c500aa136c0768e831d423974168854d09f621c4336881d1d260aac1098d3e90670b6c28d89b8882b0b4c06f4053858a015408d80531d0a301472480ed1d5e122420a8a951d79046e32a80b11066046c067891d038e112423084c5240e2282224c4591551014e32f8052882b474c244845f0c360004224405380a6136c065841489b7015403a8eb2882b0b140298a59143e0bbc02a80cf01da3a847388c010caa197475a84db0a2a2b4c20a850b149e17463348eb6882b3ad460085cb0ba211644508eb914ea11343b08aef082a2be2569c45f0f2a16a475c836d156a0ab4468c81d11a1136e7388e5d00021954574848d15a6136c27f853d14ca166c2cf81b1008626ac57fc1f914fd136e26d8afd226a05b452a4ad39d6a17445694ae99d6a117c3ca8ad38a023ae453a8acb8ec22c0a52cc05500023a245fb80ed1d06122422f85cb089317142808a5907d211249004053858a015427980cf023603b4029865f1c8d014e02a82c509e6033c08d80ed00a6197c27980cf0236287c17785391d42146c54a848d149339c443c8eb9114a288c0c684f902ce27ea08dc0b1106624740e3811b029a02644bec4c51141247600091ce906702c4000845f159629f2029c2ef00aa014c41842c5858a07f448e883301920314066865f12f928c651b91b69373037c8e491b692fb26e44ed897d1462292454bc0511de529260288fdd1ea604e4566865d08d63fb2518cd8b1aaa359c28d85bd23c2) (q (ReplayFast.packedGroup 6 0xb4c177818b183e37f423b817713f1307e16985210d2201745c187bf0cda43ac4be8e06880303b4348897d183d03b6524805d01da307c62182a701a20bbc29080ed00aa017446e8b83108201345dc866d00fe0ad48348d7f0196100260fc05d183e310e336900c983f01745c18bb9183e031c3369068983f01743368f1281db01542098ab3009a03b2200c05d0801306678380c7206d30565599068949319845244c0988ee224a594cfb500963792524c05d14923ed4594852105a630e4420883d103a223415586f90dee19a417a87610e523eec37e8fbc965301747da846b16763bac0638b291f6d2b9613a86c694930b4402e8b830f7e20fc5dc8a49009e30e4290866d1106210a524c0011fe6032c0638f551dea29242908d6907f6037c3368425026e28347e2440195ca100203bc8dd23e90176330805d00ee3024024804d0cda2efa604c05d00ee37943368c0897d70d849054b3fa03603247b34501809a37c21f3c3e70186032479043e79f0a0314771405fa12603247d2405d967e017c06580cd07ce01740248f4e80bb017c06380cb167e0f9c02e80490cbe3d4202ec2d113ba288442087bf00ba012476b405f967e017c1f3850100922f9e7ab80c91fa92db677b80c31ead140659f83e700be2e0c5b68501107e1efc59f8b7517cd2db606180491ead140602f8b6d0a012cfe1f3805f00ee2cfc5f580cb019a37725f5ce170192378a59fc3e700ee2cfc0658dd7009a19b45f54b3f85a20f9c02f8077167e378c4ee865d018622d471c8df11ba226dc0268e3b04f636e25efc62903650f9e1f38bdf0092011c32f8bf38cda30325efc3e717bd2f9e336805f0cbe33a45079056967f197c70f4a899cf22acc7e443e780be0f9c5448b3f018e2f9c3df883f00922dd44764be780921fcc59f80c7019a017c47682d517bb19747eb4b3f80be2f743f98b3e97bb1efc41f804916ea2f5677b80c51fa92dd616d805c967f19740248fd51ff6031416a88ec95130f9c54480c705a22e0c3df883f0092011c02e8e3f15662c3e3368eec95130f9c02f8049008e39dc5598b748a0319b4280405d8a42038402e83fc8a0339345598f1487cf140403b805f15f62a24066804d0cda0f9a544c07700be2bec0268a8895f737a40668df08a031974084805f00ee2e0c41f89eb009a2bec0e58905018e20fc3df82d1161e148407083fd02be059423188b708be08bc280822b15722952587c04d00ee19b45f34afb80be01dc544cdb9156619b470449eb85a237c46f989dd018e22d46e189b70a4237dc1fe895f88c61e52476cef7019a3bba441c0c7110339dc5598fc6908738fc5598eec80bf197c02f80770cda210c0248b909087197c5f9405f89e6017a41cc5172325017e4f5805e8b0316040648b0f1ca916067df8ab31cdd15060c58c1487cf38045598db0828737240648dc080bf01dc336805f01a2031406181430cba145c1f38c57141e2b4a1f3c54d112611dc0248fd682872f745078e0080bf19b402f85810cc219740a1851913be1f043fa83e7167e0b6c8cd805b01c10f9e02f85810cc219740a1851913be1fd44ad8049008e307c16ac2352335050e33686550efa050c78b8a8907ce3b920a1cbb911361fcc28b866d08a211dc44983fd0a82151c20b88390f5a01240238d27183208d4351869f03aa07443b38761051a0b542e188831102234c8d3895f0406050c476802a8b0319a4336807717aa072c32e8c450a2e277c2c082db0f821fd445980e101be1be437b81d503a617bc1c7830906920a1445d88c1224e20040c082030856059c8fe405f8cda1534421865d139a118c23b845d167e145c2c087f3008e017c8cd8c4290871534336807700022f540e5865d0a2e1f3c8c984a710ce210c212842b188a2bec51381371a6a28347054c4592fa371a621c4c71c9d30f63dd8812983f131c7354c19898e390260bc2d3182b05dc4fd418b83160e541cf822a981f34641a8832c939322244e44c0d9f822acc7384c098092011c603cfad156639aa5dfcdad156637e24f5c66d177e198432f89eb193e283c80449eb977e19b403b8b3f0cc22f5423b89eb0186145c449854d189e283c7af49eb8cbe14e44f54b3f8cba19848088ca9141d27ae330865f2432160440d82a705de19a4449853f0a9a01244f58b3f167127ae153866105de19a47b589eb1db12f563308bd5141e37e2602c26f045207640f94bdf80ee197c5ef8a0f0cda380a601c1f9039d2ff687282ac97f3146c8c94bbf977e197c5c180490cda01dc5dc8bf397be283c7014beb9b522acc6ed4be79b4e2acc6e34bdb85ea2c1a5e0c51b01c2059c27c4bbf8cbe19b45c18b911773145c2c047b98f722e0a500c51911ba288c4208a0123c12e4663f8a0f1f812d4e28c88dd13bd282e28c89de92fb09bc4d8822903e60a6c12b40778cbe01da0edc52103b501de330897d16a6198403b8a0b12fa2e4433680cd172701347df4b918cda2e444bec41300a625f45384b919416031c3598b9117262e9e0268fac972714845c188dd107e013445a83fd1f9226dc23187951f99282e06680cb0caa2a2c1378a0b07a20f7c0fb87ff06612e460268eec92fb104c029897d098e09d4037809a971f0f1c053824f0ffa45fc30d86bb123a47442eb4b8b81923e3a5c4ca9b23ed2e1e2318c4280ef198403b41db85a6) (ReplayFast.packedGroup 6 0x10cc4fe8b2f08ee042428b92211bd201345f38e6980ea369a6f4c4bf1ca1370e64e86cd20312cbe59780c5086627f4084851707fa224c910883d0a7e21b421084f9088216a46e1804d17ce3a945ff8961009236c26e1c0c51ca231f426089611cde011c6f44b2f886627f4084851707fa224c910883d0a7e21b421084f9088216a4597804d17ce2fb472589610092369a597ce51185213044b08e3f008e370a4fec433021201744fe8477165e03147e88cb5a10201345278ea2965f017478e8ef31b9a01341624a5b809a3a8a4fec05d0866296c0628fd12102145c1fe8893107a153c436908709f246c42d49089009227f47094a5b80ba195478e8ef30a2e3ccc1fe8bf3107a226c43684f9236216a479d884995ee0df43ad822f165d1f6e26592208867198452d846b0fb6145c449853f0096213421947db94b6017428b805118723ecc41f8b828867013c61c8075107e2e0c6d6413d830204e409e87db109210ca534c8cb07fa21043e0881d14d12586230896108bd296e3308cb514b639a402e902d02122f9c777c04d1d0d3b962608a0319d93b8e25f86cd08ba191c32881c5039224342524edd90e2210428f4ed98a321ce276ac0d1019d3b462638e849d0712fc4ad406d92c201b2734c79d00ba0424719ca4f1c2f01347424a5b8a2e017430382d10a7e153c43c8b83107e2fcc1fe83fb08ee10942108cf92172389c85d89dd14b622d482f8ccb05fe1a644644cb5996a349402e8ce6971701745c54ce79f6631cc3664cb58a2e0174303853f170620fc5f983fb084a10847f44bf3907e43f43bcc3fd0ef213e24bec875196a25f25f3c4cb2416213413a809f076e48420c4c1890201293e2638a4e97173c1461586cc967f1104544c55d084121fe4e292288a6b27148d7853487cf0f9c0668b8a8577195415d405d8cc201722efc5df019a031479e45dfa116031c78f446f967e032c0668f6087cf3dfc065907c85af0f9c06685de83fb21fc777405d85ae0174028866d009e03b632e8a8880bb017407682d708de2f9c20980490cba07f47194be780ba307a237c65d21190b5e02e846f17ce03245f982d71ec9338e28d84f885771e042dc82bb0eb92fce5f9805117e62f9c06280cd08de3edc775854d0cbe338c7d84bf397ce0334237805d206e15347da80c51e0e104c32f9023119611dc0fe8dfc97cf017423780ed203201447d7446f8cbe11ba5dccf830196422a580cf8301863c7a43fc0c31e9d160605890d9012e08b43148547876e06ca237c0ed00ba11bc2a3858100a23f3c0648f508b033e34064907a8a8f151c02885808ecf2f9c06580cd1e9d1606076866d009e16022a3c05d0826151c3b380cd018a03247ce8ee10a2e0b6c4fc81fd1bc11d9e3488e168a8f33cc667851705b6289c43386691772277c27c84f711661f042a389b70df21bdc06f876710fe170a2efc3e70196031c76e446f99ce11bc5f941fd809a07f2237cce701da104c2358b3500a211bc027804b058a2bea237cce708d62cd434880ed00ba000472f80d105b6148456682ef187204dc420804b0f821fd457d80e123361dc40ba822f046601e4275849b0bbe17e42ff818108de1f6c2e9914d0ce219a41848b009cbf2f5472ec0c71ddd396e0008e151b122d147524e519fa6031477a4e399fe603347e94ce78d2201743368e17019a03146af8e471c72339c43a90549c8f341c43a90689c73017428b919310ce289c0268d549abf357c7e24e178cda03b402e8cd710ea4122705cfb701963d2a6eecc2b10e9376e1bd822c9b930dec1964dc18cba197c7974c8d991a032c0618f14991b3ddc0638eda90ff323443f4d7b9e9a030c7764bf380a2013c5f94d4f96560aba41ac54d1069303677680c71f8d03b66a780511a9e19b4076804f0cbe30326afcc8510e935567898ab31c95353e32f80ed00ba3f7c076805d0cda013482a8ab31d61353682a8fdf156601347584875951625f22f5c5eb10e93116330865d1889351e81b80cb1ec9348669080c31a6b19847b24d258cc23ed2690c6611e0d319e32e8a8c9887310c0658c6699e73fcc0658f5498eb06f40df80da828b0c248d4814498d3197463a4b6d98d2031c5b64cef99de031c0618f9c99df3cf40658ee099a33bd40638ff2991f323c0414ccf9dea030c7aa4ca99952031c0618f6699533b640658f0898eb31d406380c31f4931d67a280cb1dc931c613a917e951b3fec0658f5881db197463a80ed151a31c2622d03f01963da2546cc75188a14841678b8311ba1efc41f88b501c2037c1fe86f90dee17bc1c7846d00a206043348a8c991b453418447b98a421ee2645c0e102ca0ab263acc4501da0174631852105a623745c188410f7e0ad41fd80df084a04dc32e805d0002367c506866d20d531c633080511f71318e32e8661207131160768c4518c531a65b680cb1dad318e02e8c6918c6031c32e80511ff5318e02e8c6318d32b040638c678cba431a622c0ed188a319c0618c6900a231b632e8f5898d3145c8c98051009e43f45c1866d0cc2301a633cc4518c7014462cc65d1df1312678380c31ec93116330805d1582030c28b8c43232643f45c1865d2071310e32e8f9e983f19747fa4ac18cba3cfa524c51723c903b652480510cc203b24fcc47708032b0487540ed94921a441f982a700ba03b424f840101a2))) (q (ReplayFast.packedGroup 6 0x3054762495f80ee014c15380cd02361e2c0e5805d058a220e0248e288f1701747f5878b1ced046e026811b00a6033415380771912013c7bc411b80a6033403b805d009a3faa029c1cb0212014c441895f018e046c4f58a8b15220b6c290804900a23c0c7728e1514fa26e46c44a7d81622a8c2318a7d0c82110c2014a9193d6046c4af80c71106014c0288a909517220c0288a8a880311b42004aa38a420b6c0008acd144a04dc5514a919c8a3b9478f4a8b93d6046c0e5888300a62a2c77280491e052a2e752904919ae179a4f5c04d1105046e4af80c71106014c02e815b1e3a14840248e13009a014475190811566046c8238d87137307ec09c89b892bf220c029807702120174067908301a201340288ea71dca177a441c053039601dc084805d1cbe034416d852105de3f4444181e71faa257c2b484ff1fb20ccc1828ad892bf1084212803703f60d946b1488380a6136a3c5cee51c71136e63e8a0f1f7d04f632e8fc881db1fd440e8a4680a704f416881cb00ee0fcc0008b830f7e014c076804d0f160bfc3e488c910260124028822f0fd608a40e981f903f6136c063884315821ee4290865d084a037c8748d9e8f1703b4026805317061efc16881cb0f16031c4828051108635543dc8521084a038421081670a0e13fc57e48438092072c48280c717061efc1688ee500ea39a44a887b90a4233b421280e1097a12c4210816710fe141c57e478b81da0134421805281db014c5c187bf027a0b4403b83f3000203b417f87c91192204c11787eb0452074c0fc81fb0f16220c0638c590f72148432e842501be43a46b64883839644fc60f804b09b51e2e027913f183d03b6029813d01da011c027913f1f8a37bc3c58ff480a704f40e58883009a257c17f88c9009201441178a7100a5257e026865d2269220e09e805d085f19747f6420f8cba42f209ec42f03960fcc03b90db1082083c17f88c9045e08d4114813d09b6031c13a913f1105136e13a84da827b10bc03b804f009a04f423ad13f19a1083e217810908ea013442180c70092257c0638b830f7e436c45a8841085e0b440e58ab31cd2220c290820f13c304e406f495f97ce0b440e58e430a4227e403a8dae9107072c73480750a4230e46db420f818e072c7348075136e2f146df8d2b041e4462421c1cb00ee0fcc024805109b63b9460a44db89b636e223ac07712be220c421813d97061efc86d88b510820b4402e87b90a420ff407080df0df2134c23b8475071e04f24afc42f009e1a440e5913f1abd10be4f581cb00ee10bc17f88c9045e08d4114895f00a209d4029495f80ba09d4739442fa1b622d4420805d085e2acc4f08e72885f017483080c7225614844db8c3907fa419c4af842e93c30b440e5805d1d2a3af41b480c722562a444fc807f13c127ae348807700ba195486d8841116a0134023804f1fd22a2c33589eb1fd63fbc06387ff22992a2e86d88410d2201744f58fc319022a2a8a6cef3136e3fc2029c05d1d76014c6da4a17a38e0ba49028a16a287118c1fc513f8d9a12fc89dc05908c129ce2318a72a26b01748318ab31d7d44ae02e8f1115663922892c4bf084544862128a34a233108c9048655097a48aa766d0c71dca3b32820cf3d1dca39327bcc6cd1c7101de32e807695b72b6c9104f719db22cf25dfc3610ffa37e215dc075177d03a62fa85d480ef19847b885171dba01dc06280e9057601447dc90db1fad3dc607482bb00ba3de203bcf7101d20aec03b8517244201442658e7880ef3dc415d805d206201dc820908480ef017415d8f3700ee03a2889c3e9220315bc82ec4c908453de60288fec9ee3013c074c6611ef241743ce80e921ca3a1a074cf7920ba1e7407480c521ca392c73a85191dba0b6c3e090eb1ee103a607490e58a2e1f6a074c4f31d4a03a476e82d10fea20740e982ab0f9207e417a81f51d2d437628b8edd21b70b444ee50b385b643aa849c1c707b207141ef82eb020141fe0268fb4a0bb417415d804d183d41763ce8f789f1f0bfc8314f79857601747bc8f6105763e3c32e9041858a01747f69027809238aa7c7c517057601747c7865d21093e3e32e82bb00ba2ccc8184f798576197402e804d1fd93d8632e90b69e63011c6fd4b3397e62e0a4f4c0491b6d212632a8848886727a422b442f80ba3aec559905e85773cc42198519021210bc599846b155a224c420883d0a7e153c3fa886d00a247842d485bb1ec22f9c73d82bb1cf93d8602e8ff10cc22bdc7978fb2966719840848b331e623d847b6804917ce3dc603a8db69edb2f9c73a4f61821210cc5998f31085e198402e8fe9058a3d3e0248e269e63198479884331db222cc28c8edd0fea2ccc2798109009a013c76a8fb5233626dc1178af71ff13cc6599805d009e01347f449e193c239ca797c22f23352cce5998e8308652cce3308433021210bc599851900ba01341628a4f13c3034474289e113f236d2599c51900ba3ecc5f98f010fe62ccc7f84f2387421d5a780c51917e622cc4db44338cc210ca4fecfd1018a3bca2e4c0b100f510fe4b085cf0b9210fa219c43313fa3c040628f230212013c0288be71cdd3c8e02e8f0980a23f42780c9fd1e020424027805117ce38fa780c05d152d2cbe107836493fb3c04062843313fa2cbc23b81090a2e48846f4804d17ce3c0e03a8db09e03) (q (ReplayFast.packedGroup 6 0x33c32e86611f2e3d8c167852100a227e47c98ddf21b607c445a866b136e3e643ff8f9a80bf014c036805f00ee07f60fe80c9018a3b5a03bc077018a017c02980c9184a01441c2407780da014c02f82d70a2e014491084bf1601017e029805f00ee03246368077019201b4029805f0ece0d9c03f8ed90fea22cc598407780be01b45ee806d00a6017c3b3851909e603441b381cb07e60bbc29c82db144e219c03f8ed909ee1fd4459853f2336332c210822f0ce6174a02fc05f00a2013489f807688df1e6c0ec809507510dbe2b9884c80ef0324036811b1d49017e03b836f019a01b402980510092013402f851908de3b947328b8f1b5111be029806d019a017c7308f9f15b6378202fc05f02ee2e3c6f143f78fea01fa03bc36700a60fdc028804d08de3b9403b446f8a32072c16d89f900ea36a21fbc36f019a014c63286cd00da014c028817686df034406784f300da014c62b80510d9a05da1b3c05306ce01b43308a9301920fda1b3c06d00a60d9c064836f0ece31f428c92210d9a132c7e9843f809e39ba1b7c66100da0d9c06480511b850d9e029836700da014c290836f00a21cdc69a436f8cc211ba0bbcf83019a3e72036c17706de01b43308b3900a610fa1b7c36f00a601b40bb843fa1ba2db21c2c6cd1dc10dbe029806d06cf19847a5417786ce3dc4036805318ce03441f98177019614e41b382cf0a420a9c0e582ef00da1ee446e8425116a108414786f702523ff43818ad882ef14841b3806d00a62e0c41f8c3919e605dc7ab436998961b321b3c06d00a60d9c28c807f1db2207445982d3162a1bdc17a872906d20dbc21f87030a690dbe32e86611ed10da61b3807f103a2c5416982ad074a3b644598ccb0a321f0407085ef070a01b43b0836906de012c41287d9030114d63308fba887f19542b9872286d30d9c28c922100da12fc692436780da014c3308e0a80db0144036412780021ff41278126833b00041239141024f0d84156881b0f7e20fc0708a7307f901b60ce85170e6e0674093806d00a619540028369151e0d9a1b4c0011f3e476479f419d824e01b40298c68824f049c036807f11ba3a0c631412780da10fc06882a700a60fcc29082d3188a072c86d8b830f720bbc42088b50f7e10940bb83fd0dee31d487580df01c2108429a80cf09a617b423d87910b220da4093885b14aa0674408443f80a6310a185c30b07510766195857303b20a3a036c43f1dca01b4029879d009a210a43ac4fb22060fe2421c9972082030c731443f80da014c21f81cb1a4110fe036805319de0d9e86e8c4886933c4c0618f748237132c13a884d024e027a03bcbe71cc101b634883f300ee046c771852105a627e406882a700a60fcc17781f106ce033c29a855f087e0d245978a5500da01fc3e0881d01c20584156406d9dca32940368dfe887f326c8078df910f210fc80a43679dca032c7af8c4f1bb22cbc536806d80da33b21a4cee5038633b431684bd22610c2e1958573051e12f489881d983ea00ec099417787fa0fec231842502ee117a08dc07700a6148416989f902360c2c065834900fe207458a82ad05ea0d84115914103b207d47034349980a41a2185cc051ee907c6169852100a6436c5c18841116a1efc1fe86f70df2037c2c883490d32466c46d87f10e06206439690e311720d9c185411b80ee1a44029811b03e201fc46e900d194621d20f8c6911c8d046e34880cb1eea318443a40778cc244fc15380d100ee033c029852105a6046c6a387b9084a19ac14790c882373b6403f881b0f82322a03fc5191db901de33080cb00a601dc772804d1086395a03bc2a701a20bbc169852113f2032c0298de1009a2f9c03f40538cc201dc029805d1f66014402e805300ee3ecc0848e33205901de03b811b00a619840278051180d01de03b866100a60424028804f17ce39aa03bc66103e2031c029807711022e2c60c48818cc2014c4af805303e203343308dc305fe14841698b15102a206c8af87bf107e03841fd815f084a314408c487f82123b5241bc521162a20dc61c41f180a601dc3308fb700a207c2359ce77019a39ba2a0c4210d061c8a15dc65d206105de28384208237198408d805300ba402c8068fad1dca013473f411b8cc2150415d811b018e03340298ab31102301c7458e871d022fdc72086b3142e33b44fa8dad031612f425882d302ee21fc4fd488180a641fc0638053009a3ee435980471bc9150615d805d0a8219947f6804d22691506029805d19423ecc2f38e16857719842a0811b019a014c44085211372301c5598e8105a627e415d49b980a601344afd13f1f692206348811b018e014c6ee45418cc21a44029805d194221d208dc541110201dc08d8109009e2f9c74c4881980a014c03b878b994a283a2a0c11b00a601dc33081f1994a1b3481b411b80a601dc02e8661205d014e3c5807700a6046c0f88541018a0334153810900a2012c5ea8e7715f60b6c2908a7d137235aa3c5c07700a6046c0f880cd00a222022a0c0c5019a072c02e82c51fd63cd471482db0a4210020f8c07700a60334062811b12be410429082db054e1e2c0e5810903e201241b48ec51c6229f44dc8d9c86d33b9403a8db883e303344f580c507e6033429c9041054e1e2c7728e9906d207c476686b30a8236e20f8c0cd182227e40f88db893d7) (ReplayFast.packedGroup 6 0x289e28c8053000248842658e75008e14d46f749b99fa603247aa443f83321b3c0d88051087e26e44ce8a2701863d0c2df836d13db145c4f649b9887e014c4dc4a2780a6000429a80491bc126e60028a27018645544dc4a278cd6289a4cecb0101920314770443f8a320144910843f152a14643358a970192423c848828f133a46c254bc4cb009a398254ac43f00a2014c335800514fb289c0649155211d289e8aa8fa09423132c765485789963b2221fc07f103a1f0428c82d3191506660cc81b10d9e04245088a7d144e19ac2798053000a046c32d8857018a10fa42bcefb0dc2033a0ccc6cf036204245088a7d0cd60bfc54982a708d6079c279869100a600041f983ab03320ccc80285350b76127c58b419989e60eac235869100a6001400083f3023614d432d849f152a16ec42b8b1706c21c641158199048a1db254ac04f1cf92a4e029800522aa3244658811b1bea011c73d4a919fb6031477e4a2794fa11ac02980050a322ab4027883b107a214c43684330b7648843358a27151e07c489784cb1d552a3e08d8e7c95171b74370909094fb042402980010a6a3db40238dee944f0bfc03f881d1629284636781b1144e0144029851714fa01240008a8b018a14d470a8e370b7e2842545cc3f1962373a53ec10909e6014c06880cf009219ac002865b0dc2094c1238e34944f1b3c0288a2694e719ac8474a2780a600148aa866b1443342c65889f9809238d24cbc24703c91b3e0d886cf09e6265c25f89eb8736108a4cbc0530d9e001432d86dd0cd632b436646cf932e1b3c624805116751b3e36789ea90af0abc87a881b0a7e215c8b384228d9f265c367805113f11b3e0d8805300a20bfc002866b2076455481e85bf06da1b3c1574a17919a2ad24fccf07018a40624cbd13f132d27d61698a68932f265c4f5cfb5009e046c7354997a27e06c428c80512442132c77741b1a27e265c0d842b980a2177a0d8c2b9036213762d38cd081cb087422180e509ba25324cbc1b10a05039610e818301ca2532281c051009a046c76242b9a27e0ae40d88503117333cc2d3c04f023639da281c5030362014c0288d071962012471845038572140c70542b98362169c89f8053000a000443f912f0756196c15c82530582078c122823f045a011410d827305e11f9e08480ce8d67046c02786b28b4f06c42d39037009e046c74444dd89ba1a2a0d8c053091a06c2105ccab22c6082c8de81f503c60a4c1dd91c705e106c60d880c700a6000445c8eeb18521cfc60687e70cd63bea45cc1b1018e22e43ff80511e26265c4dcc66b1e81265e2b4884d12bf013472548b980a23c1a0d8c05303621236002848c906f0f441ef83308363033406581b1106e216e7e9804f17ce1aca41bc0cb036220dc7058cf30ffe3d3442d8569110319ac7ad485b909a013c72a483783621f9c44087ff1136216c065805f106d226e7fb866b1f8922060d887e71f6a3eec42dc303106d210e21184838996013475241b183621f9c42187ff09060144065866b1ee9120e06584829093142432d48438362140e0288d4683631f9c0d8884300a219ac3ff80cb17ce140a421c05101962f9c412c04d1d911ffe10681908a07013474b41b18196031c029800517ce196c28485030842108c02883650882132474381571aea14840d88195027226423f3c053000a1d9a3becc9905d91d9e36f865a8e7f313410681e322d207822e9c2d319b5169e65286cc8a6b32c412382b288df013c74c411b82362f9a185c46f06161e6a0ecc1d9075211bc3cd8629226104a60948b06891b196c2849124890701447d0440180a607c6002915480db32c470c405f9eb60bfc7e5405380ba014c02f806d041e07c406180c91e3a198478284011e6610be28b8b32880301b402e81f10186017c54b41f180ba014c02f806d041e3b7c0628f811ea619847b1851700a207c45c1420f841e030c0658f34841f3e540638ede80db017c029805d00da0aa4107842e86cf11b41fe42a981923d4a107c05d00be01b47e886611f660b3c02e805300be01b40c58a21140220fc5568fe883e32fcc7c9418b9ea6032c7f5406d80be014c02e806d0192062c32e8f968317014c03680c900ba017c0668f950a3201447c986611ec63c0416d8a2717e63e6c433889b23c21cfc2d4884880db034402f805300ba0fcc0368f8119a6032c84185190cba198429c82ef210a405c02882db144e42044fc88670efa3c045f98e1323c213dc84487f311662a5439f85a90a7e466c37c86f70906123456687e7045e1ca409b919502d3174c33985a680db017c02e806d019605a40c5820f033b0b4c2908a2114461efc52291e082d3032c0ce81f10a320b3c5108a230f7e4784070816921c6289c40941f1859e017c02e852121b62e0c0f889f9108222d43df866b1c520ff44db90bf08c643043c0877105521fc20cec66101960d9c0ce851905a621e402e805f206a0e16026827b1d09067602e805f0cc201da0c5c05d00be01b406583850a32062c33282d3033a409a0c5c05d00be01b406583850802146406883f320622e3c17785391bf6062c60b44018a32017c02e85350cca42dc1698401033a38aa29ac05f00ba40c481682d30802049c6fd4385a05e199485e436780ba017c817852105a627e40ce8e2880ef0144816406d81a2017c029805d0caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40f468885a688eb11d47a148318252030c35980531062216c4218fb5190a169a42dc0c300a62cec61485a69063014c7de8c970b4d1ace28b883110b621e416986b290b711d486748319fea400c4188aee90871464418c5bb23f51ace0288f3e8d2f04a402985091f4a3d9c63285a780020924663450980a6001428481b10a2e488402684cb00a23982284d13f054e3b5466785172442013c2658c58891b16fc41844758a2e4684524430b87a2191c1ec837f1131076606181d8857316f4837419985a621e2094c0530332123415c81290332014c00281b10d9a12fc0648a9319b106660cc81290a12033423a904914e614240cc80cd02520c2c2b4884289070b6c5914199890611d42848053000a0664834866b223643220ccc4830572066403f87f5000a014c32d82c11e5e08aa241c50902520c2c15c908b09062a4a284c051061511d6094830b00a6169c50780c900a2335a094c00500a604a40cc82b9059e196c4ee8509108210842128bc285af14643bc4129a27e04a416b847506160144864866b20d111d609482b901a20c2c15380cf03320b3c0298005051e0144212915508ea432c1b682ad1026177e44489b688eb066415c82cf0616146403f803710f220744c5906e82530a9c02981290616314450780511a0d0c2e029830b091a11d2185c30b019a032c279885b0616033406582b903320b3c2ef86b30666220402f88bf0556206c41f822f0332072c02980050cb608a428484230842241435d842515be1a5c1fc488191023d32359c00500a61d9c185405f8606017a2efc30b0196177a23ad13f061711d418586b31fe521560008b1c90a329e45b0430b8572034418586ab82120a9c06744758616215423a8053000a196c4288fc50d561b8445cc66b1fed1aae0cc82b90a320c2c23a885510a23f1408d8e75008e014c03f87f50f820fcc70a80050cb603440e586910cd63fdc8aa8a8b0a720bbc16d87610ee21aac581485182360ae4029800508d6013c42888cb151e153c89791551d55215618581090bbf014c2d3cb070f420afc2d34475857214640cc82cf18a229a4231847708d601fc16780010f821fd440e80e103aa0aac0ba822f05fe0204703430b91720ae40cc8053000a146416b89b908d62ab4465883d10a22234513915517ce1c0416d86f685af0ae403f819911ba0ae623a82d7018e033461886cd08ea0b5c06384f3057223b216bc47500a600145e2830b05ae042402881b10bbd0c2e1858053000a2e0c63a430b88ea2f1442a811b061531f682480c51e2531d65e2847510aa44fc4ce430b809a31b2094c00503620c2c0944c6d9d4a03147254bc5a27e11d47288717809e046c38b495f978a3efa38bce6f018a38fa23ac053000a196c38b8509018e11d4246884d0f3b01444af471788ea1e7438b8c6980a6001408481b10a05319e028871b809a3b122d3cb0704de20dc38d871903e61b04340842088eb014c002865b0f3a1c5c0cc84750dbe318c18188c9045e19ac114826f181911d638b84750e2e169a631cffd018e3bea62ac4c108451e7638b879d227e33ba094c4bf0252108a551caa3018e032c7734aa39f4e030c7a3479d8e2e01445b64129825220da38bc1990f3a315438b4433821210ca3cec7170cd61e72550cf7d01863c6a3cecaa110aa1e741a4caa306912a8638b866b1541316672a80c31c7d2a8638b8199154231562a78606954331446bd4837941e20dc583487581863bf238bc0530e2e21d442a84f30efe046c412477f800a06c4061877e90eb1c5c43a8717009e046c73d4875a27e3fda38bc199154221d442a8053000a196c36e81990a2e0b44910871710f241bc260804d1d3d21d60cc88751543145c16886070a7e108421283fb006e2a84420487580a6001432d86dd10ea214489f8fc518a3145c38b48758a2e1c5c7e648518b76214238bc19905a2181c42e853f0e2d21562de885188d621d4253845710a2215486f886d07f2315427d4875883e108c212853f10e90c2e061830a98933bfc0618f5e988733246214c45988a03240628ee6988b3c940618f88988732c47064c199eea03248244c17a09e031478c4ad395a603240628eda982b32fc6588e06980f3d040618fa0980b3c640618f7a80db33840364be79eb603247ec4bdd9eb6030c77d4bc5818a3bb25c7cefb018a3f625c5cf0b01863daa5c1c10903612dfe897915520392ce65fd8cb11b5d066689f8198961309145844b31974a32c46964afb808e379a21fc0511e9906660cc8a95087d2a8e57d80c318c2283a54aca9515452c5e0258de69603153c55e8be095471ffc5514afb987e283a56dccd7141d2a8e02980010a6a046c70380471d2d2a5e1bf804484172dfc1054a958ffe25f24fac51913e925f602980010a6a046c470c04f009636ba367c0471c0d10fe0cc869100020fcc21f897d1f5910fe02881991946283c80641998d9e10fc0cc477f988e1b320d3c77f034e16244704a938a324882513cf5d01923f6a21fc69107e63b8a219c005036312fc36684230cb60e6c31f864d2381066636781b1033210fc2198ccf144e030c3358efb0f36132c0278e3e944f06c428b8199087e06c43678433199e11ac61c92211076129c335885308ae2a4c2dd8f5c88671464513846b155a013c41d883d10a621b421985bb244219ac54984cb1cf9) (ReplayFast.packedGroup 6 0x94e3358fac847300140298179019206c4029817903b6001412482530cb5076e094836902523fd402788988287014c0a184330236076c0bc80c50f39076e08f817900a600140648717036239420a1c11f02f2076c02980050cb60b043fe80c503fa01240a141db818a04a477c804d0236393a0bcc4b901a21f9c08f81db02f208e44f584bf0473046c02680511d4905e625c80d10a321dfc08f805307e614e428f807f0f8205e4772874b009a3a048598db082f30014029807f0fea1f0406882ef0e6a146432d812900a2406416d91b7233643ac0708285045e0e2c0bc8239045620243a488d70ed22c0a26dd0070ee238020edc11f03b62f9c33584da89731cdc0848053000a06c428184b9023e013408d8ea48e6f140c08f88310d9a2672281c0510973076c08f8b8f03fa042441b866b12bd076e029800522aa047c4dc865b0dc22a340ed80d10a32147c067828f00fe10943e083fb107a21b48f091b10b5216f4545901f014e0b6c8758e1a83b72a3402980051372196c3709155023e0fcc54787370212033c28185090d9a014c002865b0dc245548488517091a4884212804d08423a94024855d0ade12e470a81db07d11cde28b87371339140e2d3863f0a052a3e0288a8d9372047c5478aa300a6001432d86e1151a034428f807f0fea1f045498519097e3f1480c82db236e037c0fc81fb026e25346c44aa3823e2a3c02980050cb61b8489f8ada951f014c00289b90cb61b8408f8a8d01a2147c28c9155151e16ec8f088670f761fac027804b1a4e118c08d8e810ee236c2547caa3010a2a3a551c04f1d592a3628b92210e2e37a24dcc053000a446c3bfc11f02521dfc08f8129009e046c75448ab853e02fa418cc310186315a3bfccdd0d9a423208fc9b9023d049e3698688823f049c3bf811f023644fc3c58e99009e41a23c5cb0704de0bd445582288eff014c094811f157a1e2c0298129023e2af441880011a2e1cfc81f474b849e1ff4053848f0e961ad2093c053024e047c5518a8d0cd6046c3bf8c6695472ab4546ca8d1546047c6344abd998a41c42d3900e951b049c08f82a7151a3032556c11f024e19ac6314aa3823e049c5518aad023e049c1538a8d906e2a345074aad8cd63232546c0c31881049606882a7019e14641f982d3162a14e4177881b15b21efc87e812501c247840b18a549317262c5b04a11869a0cba08fc11f137319ac4dc80511372049c08d913f104926e6093811b227e39ec0278ff6823f047c50889b91ee2326c08d86cd1cfe013c8064a7996b61ad2534c54f0a2e2af45c049b994d2284408f812714f226e45464a95809e39b2546cfcb0236013474e4a7982523eb480990110a9e145c27b8871103a2f845df804d2442224c73f84c108da4032534ca11023629a40268d7a94d3390c0618e58942329a450844dd86da46c4438881d09b929a603f881d17b62c52508c8ed024e047c1538837141e030c6154a098606153c87649b98a2e12645c0487590ea3d72476c51701da3b7208fc11f054e014c1f988ed086925f658488a305e123b636684bf1dc60f441ec8461049208ac3a9837e9133046c73c411f952a049c08f88990cd6014c68585a6913304a433590cc908704e408b411f80a2049c3ff897d025219ac421900081cb03941b2821d023e2532421c6d300a60fcc00085a70492210a443c00121cd21761e883d906fe08aa421c6470ca20acc6174367859e2172093c12702120a9c76a8366876314841d8451f8002147a418c24918dd1ee60fc873d826e2532362c24f0d890ec60688109003e04e41d8451f8b4e09241ec83df14111426326850886cf049c0848053000a06c41b345098c8e14cc84945038b4e147c32385d688eb17d4356436788ea0d9c28144dd97b60aba23ac4dd06cf049c0848053000a06c41b3850908e9147e2d383d10002169c5848a968a13014c002865b0dba145c910804d00a2132c0298a111816216c2d38e868933207476e447580a600140938109036204a41b4c05102360134763436780a6001409381090362014c094811b0a2e3b7440e83671cea32147fa80471bde169c3fe873d1f690d9e025804f1b5639e45fa85a70ffa1cf473541db849e12620ecc5170a3d049e0ec8127051e10943cd80c308ea076c25f87b900a23cf20ecc127051e10940ec847503b62db47e382cf0a4200dc0fd84431ad5049e23a8053000a049c02881b11f39049e23a812706d23e72093c47502523e940ed8b6d0a420b444ee812710820d9c6f1447583b6014c002865b0dba20c428480c3051e216c21284751dca3dc44214475854e072c17783f30a720eac23a82cf0a3201fc57e87c1103a47fa440c2d10f1e292242dc517110d20c602980050cb61b740ed888101860a3c0ec84251062216c212851705a200dc0fd84431ae120c677688311f9922067ae885ba27e3dc4359cccf0b76145c168878f09f11a5e167851910f1076e0948053000a1a5c061828f084a1acc32d86dd10b622041b6889900a6076c62085a7195122660ed8f449103014c8218d1f0b4e434a42dc0531c162a3464485a68d671a5c14784250f36014c002865b0dba12fc3594843809a394a418c51905a601fc1fd881d107a0ab4436888d23c21cec66546b3818604a435988311086216c28c819890b7014c0288c3f0b4e3c1a421c05300a2)) (q (ReplayFast.packedGroup 6 0x302470247639a0a40cc451820719be0dec4be44738a2e014c002807722aa050c1c4ca6905a227744388389149242e20fec05100ee050c029800503fa10f68aa82398cd642e20fec04d0212050c0df866b149e3b020dfc40100ef01dc0df81431fe2014c0fe8fbd000219b43b88fcc83fb050c03b81bf03fa3fc443a8519144e19b44ef83671f9907f60df81fd047210f480f8077037e07f411c8ce50286422402980010e7e19b47e6443d83fa06fc11c8143211201dc54884730a32153433689df2326224c3e087f510ce118c86f843c83fb07f433681bf00ee014c0008fcd0ec63ef43b8cc970e7d1d8e0df81fd00ee19b40768fcc83fb050c0df80771fe106fe0a1823900ee07f47e8866d10623efa0dec1bd037e03722f6c6691ef507f63b885ed0ec607f428c80770472014c00087b509b63ed4642873f101319b47e247b58cda1ed23b1c1fd059e1d8c2f647718bda1dc40fe895b00ee08e402980010cda131c4188fad1cda14d457d47b590623eb442e8fc88ee328040fe45ed83fa01dc0a187710bda3fa23b8c1430a32014c2dd84db23c2288c40445ed80ee050c029895b1402131c2f686b3808e39ca2f6cc811f6632c46f645498b261c8a13bc32704ee07da26dc5bb0f6910f61fd84250396000416d877116ea037c6978a4b09b50a4628c82d311aa27d458a85491036204c3df883f1112038406f83fb0dee17b4269843c84bf3f2c4438fba83fb01dc0fe86b305222cec42787ff1af507f611c88310d660a440fe825f00ee014c000884f1f5a3f2459a853508ee379a359c0770472097c336883112bd07f612f8053047201dc0fe866d106221747d641fd852201dc0fe825f00a6145c41c8b3510ce118c3f590df07f61094369868923061ac2148c07705221aca076c83901da21c2148c29104bd21663348fca909f19b412f482f9fde19ac4438fc2901f0abc406cbf31035097e0a180770f1a27f412f8fb3028601dc02980010a6a1e340848ded008e012c7398a4f1fd11e3677980c31ea51ace21786b284bf050c03b878d04be3f0a3dacb5718711e3603b81430a2e1f2440d8bf308aa3fa223dc04d1d85109e39487208153235c7474077847220c4054807700a611ec80a8ccd009232c47074389908221c43bc40a9815201dc11c83890152109c03b847b16a62a823b1c51913ba277a23dc66d0151109e03b823905220e263369050852320e4168878e815301dc0a18053015240d40008535009238ba054c077028602a47cd80c31e7601dc11c814321120b3c4ee88711082292416b90ba815301dc0a180a904be419a054c0770472050c84480a900ee08e40a190890a2e1f24524881b17e642ea054c2ff10e2207402682af17d63b0a03bc25f015201dc11c829100a6000433680491c0214d480342918b7e072c14883890a324784433866d0f761fac86f804907fa118c26d43898cda2b4a148c10900a201343369049149e3a4212fc239106102a611c8831015108ee6219012840341b45278e9c81530db403b85bf10b602a428b91b110f221ac16988cd0472014c55a866d1552217462440a98b7e153427d886b119a0db43a18763156a21c440e82ad07121ed43c6886922be484c05282fd05f224a42468b3500a2013431c8427009211ec42c886110be203c469882f101a213c454825f040202a411d86cb0521226613a84c7155e1d122c0c0b11712160203bc0770472050c44c883113623c7406189ec951719ac84349ed8286014465a49b18b7e050c1b689b1018627b479b49b99a0a32c471649b186da16fc0a18517236226764358871119a20741578ab51f1e3e5a418cb07136209bc418822c91af09b463b88d69133145c02991b110ce437c4448898923b40cc55f83030149235e07b87d310630ecc1bf4697809a2a6203bc99d047220c428c814311ae14642df91e110ce437c1fe814300a630e423b908119f2389c34b8cb100ed20c628c85bf23c2219c86f83fd08c608e4279895b08be186c2eb86470a3216fc8f0886721be0ff40a18053106232c446b84770332384a46bc199210920c628c85bf23c2219c86f83fd028626e423b8831123a08bc46b8199202d235e2df91e110ce1fac46b81d493d701346da49b9a10a1a5c818499d80a616fc8f088671112437c28c889987f60ff421284631131235e068815a91331b4c34286ad0e521d7c379485d8b4e092442e48378da61ab2418ce130d2e37ea404cc811fda169c7d9479da0c632ec2d3900a8ed31b8421a423980a6001488d82388e9716fc2de90ba847308e402982be8e6f012471642bf800a2c1c15f865a897316fc85d42398472050c06284b90e2f19ac3368f38897308e40a180c5054e3c443348c16847308e425c866b028619b428fcfef00a242e225cc23909723f2c281c05120d912e60a18053000a19a432d8fc3058210ce0268369a4163a5211cc053000a196c160823906d2482c0a1866d03b50da6335823980a6001432d82c104723f2c026920b1d3908e6064895b09e6014c002865b058208b435e80c507e614e415f8519028615ec11c86691ee508e62a78b1f0e122d9a0edcfef009a3b020a1c4f3028505e6024804d1b79050e029800502f203240d88179000a014c0a1823903b6196c160822b045e1ff41b4807f0fea013408d919b00a23a1a1b4c07f045608bc3fa919b1651) (q (ReplayFast.packedGroup 6 0x145c5998384867b0fbc8aa414385a213e42da886e824b1bec0a181250cc219741b390bb1a1e344c81e90cf05a2145c20087f3103607540e987c9055608cc118833d0cde0bf464a43678cc20d9c81a851705a201344ee8ec310e2131c1cd41258286049485d85170802206c26e906f04de2c1c62682f5169240f226ec2ff055e1f241558b1506c240f41668f43002e079490582471d9611ce0238e36880343f427b853f109a01347654125824a0d9e28b84bf06cd0e6e27c85a908c10d9e279846108ba0e6c2d48463083a13e42128af510cd049628b8367024a419a1b3c36706c2482c23d436785fe203a0a1c1430cc20d9c23984dd0ec50d9e32e866106ce12fc2e8841f084619ec29f807686cf19541b685bf02120a9c200877906ce470c17f853f055e205c46687450eea1c9c607871e8287050c3c5479d832a23aa3c5c1b10f16137628b84dc8f17145c1b685bf23620134438881d055e0bfc74b84cb109a107c29f842518351d8e28b87db0d2d06c61b684730a2e46c443c8871059a0b4c40e8f33055e060c17f820d20bd050e0a184f302120fbc0d845d189e6174428b869786da46c40268871103a0abc17f885b1cfd050e2798143080208341c6869710f20134166818305a639220a1c3ef06da16fc0a1865b0ec61de428b91b08ef304244ce47638da61c023a1c0491c091c06124822b0d621abc245836a82870db42df84f306ce0bfc157881b102e43f446691b1009a226454c4125824a050a2e8c4c107363152239c85b2059100615388d710b6385a1b3c85b20150b5e15682a991a21d0a0dfc3ef000d049615382d711ae01343fa881d23e63a3c610862d0c9e04920a1c2a711ae0fbc036804d1d86394c8858edd21b602a2092c79919bd01de69f80a480db0494036807702860aa203bc1bf08020a9c092806d00ee014c000866d0cd22f747e580d10a32277c1b384731f7510060a1812508023ecc02987010ba23f0a380c00119021cfa2e8c143024a06fc2aac66b1fdd10060a1812500da1e341678519037e3fbc3358fc306ce21c445a84f70e021bda076c555019203b2154c2a900ee10043348be68b5f3efc0648f4c85530aa47e84555800211ce2aa80ec824b11cc092806d00ee050c02980510a6a00143348a7c8a6b42040648f9288e700140298077225e14d403b895b024a11cc029804d0cd21d8a29ac06d024a14d4239c07700a60014897814300da04942398f8119a609bc5cf85af03e511ce002805300ee049423985d08ec700148aa876288e719a48aa84728ba30014029814300ee04948aa912f0ba2411a3b1c4c71d5514d602980050a6a01da2dbc4c71d4514d68aa85348b5f0c945e942d790e2210416b45358cd2311212fc5351c4d08ee3368c14833b455485c4125824a0a9c279825f01a2033c02980010aaa01dc0928049033a072c029800522aa08ea2aac73f041a2e7c1ec82ed03c50676092819d0092014c0a180010a6a2f8c39f419d824a072c0a18053033a01243358762833b04940a18053009206fc4dc4125824a06742aa807700a600143349155009a404c65685e71d1904962aa8779024a097c0a182cf13ba21c48f085bd0f16417a092c1430aaa402c12f84f3160e0bd409245558cda15520cec19d04bd1556028877904be1464036814319f633dc81682cf13ba21c442091e109ee0ff41fd85b70b5e134c2c187af222e19ac2aa477984be050c4ad8a01009a3b4212fc25f0cd21de4036800500a601dc8aa8051180d1de612f8669085e097c03680770ef2014c002800122aa19b460280ed0e7e030c623474d88c21d3435f477980a600148aa8b8a8ee32dec13680f7071a08a41bd8211178d1cde3af87708b0321c442085170ef1097e0a1806d0e6e1e742c087ff04bd16060a1806d037e19ac2c0479d9ec6030c7824771845e1ad239bc14300da10bc44087368b0316047cc47379f26030c799458181863ce212fcf7301863c42076c005225e221a036c58101da01b403b8053000a19a48aa912f1fb103b62c0866d0cd206fc153806d0212014c12f80ed1f951746335912f210d16062c0807700a60014897814300da3f422c0c581054e01dc03681090286014c7d9800522aa20ba2c0c07700a600148aa806d028629a47f7435f84420d7a036c51700d9112684780c51e8110ce2a68303040205c40b68b2b17c108062a685d109f507f6224886880db07f410085812326219c86f83fb085601b40fe800500a601dc8aa8109054e013421988871aee201c746406d83fa160403b8053000a19a48aa8b7f225e0124036423b8cd219b411d4581840207f42a68051021201dc02984f32326224c433846321be013402483fb084a10ac39b8771000a44bc0678b591d4a396c6c48e150fa60d342c04771800a014c03b915508be19a402c912f0bce3aaa39bc1fd01da0802219d19310d2457c2a68432840308040fe8669037e01dc029800508e719b4897904e840307f42a684f710d2457c100843396020c0c1794201837e07f40268051021219b410042bf99621cda0fec47303fa01dc0a1805308660afc1378cd3160e08b40f9837b069a2f4a219c0770286411c1be84328ec7402c65d8cb11c0911ce08484f3054e033c0fe8473037e145c03b814300a600043b8826f0ec608b41b08b008ee3050c029800120161e7483285350a9e) (ReplayFast.packedGroup 6 0x1a6a4eac9b9158e2eb41f449b98a5e14c41f449b18dc20b1a4d2c5f90a6d267632f868a8ff71b9c06683b70ff524de3dd89e092531674399491d8b422fba2e3c76d0ee6171c2fd883091db16642cf850e81eb167c07a487d8dc228521b9c373157512e643e8fe9097242d243ec811218217047f548118b7a16ec7f845c3902221f42e148df8cca078246bc29500790cd6196916b0669063e1cf806b11ae190c0c748d780d6163210ac23f042a078212fc66104bd048e1a7812291a70d2c54348a386962bdc51f912c8333146c0cc432586220b7c163427984f20c9203bc3ed0cc20d9403b870f0cb517f607e81030bfa063a44cc11b000d224e33590d082471664091488793562692440c5f10c3a0fa207ac0f502b105e6139817890eb21d444085bd0b7e42a2440d0af0b82429243acfe71fc216ec7ef486190c23ef47db85bb1f6921868ae85c10b7e40da42fc37704d608b242ec01b229d213e835905508ee381a15cc2b920ea3f1c2e0906885730ae42df85bb1f890ae615c8fcc90631b9c06685108ee327143b8482f819a15b41918134905b09d404f480f89b248bc257480d901a415c28d8f0e901b148428b8f14900f15ec2bc8595083d0a7614e806b04ad1fee1de82ca8fef091411547b5812e2f7c04d47af8dce27523ccc6e10595119e23386030ffa063a3c5c65d0da61ac435683a10bf61dba3bcc65f22a91dc62c98a808ec717c42c9861907d11b36366916e8e7f109434546cd8822135428846978a2e468a349d16f081a164c65346738e261bd2337c7850e41193e244840c8c5b08748e245e7859a43fa15fc66d227e19ac15f82ff0a2e0a445f987fb10360aac15782cd06c208b48a0920b04b207b40fc81830ba339240238dcc857f19b415f800b19cd01d602a807486cf2cfc1b345b987de44322d3c3ef225d147e06386928a07005c58444dd8cca169a0ddc6df03750ffe32e83fe850f003c143449980122d12219c0090fed0e6e0e381c501fe30b21c4c46100b21b32179c66b1c5909de8c1884a81ef02c442684cb01324364312896e81531f4c1c680f701520ecc59641fd898611820bcc26505e103a60748756824b10948a140a984da2dec57c827680ef0874221868a8017002c0928051086607f41538077009a3b243b888d680ef002c092843303fa01dc054804d0ee218e46a440a980160a9c27986e909ba02a203bc3ef0016049421981fd00da084c1c68007001205e2005c0770016049402881fd05e608341c6863906c701346a142f380ee002c09280510cda153441c863910e22ec45da8d7505a20bca03bc9d903f9002e1f781fd024a15340058585041a34a41c68639009a01dc6a5400b83fa04940058ab306c5002e1f781fd024a01b4109838d000e0024005804d0a2e464c02488711b4e23746d640a983fa04942a682a711ae02a417a8a6706c718e4217804d1a7902a6153804d014a10bc054433d8cd2360a17ec66920250be62768595089d0bce3e387f5103a074c0ea823b055a0a1417c82fd06c620b2100c54d05fe08040b8816d1a9d07f609281fd067a01442a688390c7221a443882f31afd0cf60fe81250cda145c31c8049166635cc3308b3085e7457c40e82ff04770bcc15741fd824a01440fe8049047600240058e071556373a11dc12503fa0124028854d00da145c41c886910ce21c4026915f21be436c1fd8425067a001c32b823b201a37f417f8b250c250cf63368e9683fb049403683ef000e0034004800b0092145c5998df9155637120d8c6610e7d04960fe81250a9e0c0c28b8b011dba05ac3e38118824b04940d88ab3067a01340288ec8867b07f40d88125009a3b9460e88ed0c5a05e47468799228107f619e854f0606145c58081fd09ed0cf6092851f0a2e06c40928b33009a40cc19e8ec086d307b446f8b72857f145c40687c8836306c428b812506d2153c5348b0109ee224c026836110d2457c15f838907361984024805118290e6e9058e7e87133b941158e7f0492198459c84771d350da61b4838900a240ec3308a20871301347728e8d183a1984658817886d3145c59985030a2e12643e441b18a2e04940d8851f0a9e2c0427b804d06c221a48af8369057f05ac5be41b1836204941c484f3021215ec28b82a706660afc2a783031602224c1b0846308be173c8ab816b14c10afe0928d052066198415f43898a2e0e220d8c1b1024a16e4028851707da13cc15386e90ba244cc81d839b2079174621a8ee5009a198434b8e8e8b73049428b805110b629a459990d08b6b0fb486b439b86da2c020d8c39b00a206c21cdc12509e60a9c374842f0736137633084348737042448e9034836306c485d433d841a0e320a1d1390c82063a092c051024a0cf40a190dd07361cac3308ca3009a179c743439ba1ba1cac330900d009237f417f83ed0df601b41488b211e0d0d9e5f2911284bf087400681e28287049419e8109054e33e412f86611ec240b428b8607028614fc2d483670bce0e6a1b3c6dd0f0216c42dc875d0e62372212fc125067a0d9c81691550006012412f4367824a0cf467c83670c9e09dc1cd44018a2e0b4437b84f7126e0aaa13bc38d04da09dc5e94367824a0cf41b3839b809a3aea1b3c125067a417c17f893311910cf61b3833d097e44a4339841e820b0b340824385907e29e21b3c33d0cc2)))) (q (q (ReplayFast.packedGroup 6 0xbc06bc2e9004217745eb402f80aa008406481c3038e0fb44ae812f000e00bc20d89a71756008406483ed000e00540e381c3025e14fc3f480d7080e322206bc1c703860084064812f00aa0fb4003802f0836269c00a853f0fd217741ef83d907c60f4406b866b2295035e06b866b196d035e06c804d01ad03661fd883d10da13dc06c4407985231fc28c91a280c3070c0e38021019204b409787e907da07243288647134e025c20d802f140625e415e822500c2196c203849c861732945b88c4082ff00840bf82e9804203244ae402180420ba41f784a119a613f4065805d061619a48aa8ce089fb00842508cd30386071c334866d19c22b2465944a185d212fc89d82e8889f07240e2800900f50ba60108cd716aa013c5ff417f8bba2eba032c64d0ca2104c227897e80c307240e28065143625940308ab680430164174802101960fc415383d907a201141bf86e30a2213f40bf864d07be0f6432384a10cb513f601080cb0dc614441f8864d07b2191c1f1865b22a2198429e8b2104ae31ba250c66105d61d9429e439b859e2142174c0210196070c0e382e9073613f4097439b808a0a9c1ec80210cbe0fc41e8910d06fd0ba601080cb054e0f641e882e9008a1444371837e85d3008406581c3038e04bc2828b4e851307140e3852d166d0816243828882ff008406582a707be070c1e881c7040a04b42b6832e81db2334031c3611569008603182a7004203b451c817f06150a1e28b8a5280c703b401082a700c6001402e80f3a2aa0c2a031c0ed054e070c0e380630fa204bc096871d061603cc14380190a110a1e3238287185103ce010806301da070c0e3812d065603ca143c051187e01640248c13014e2f22079c66d073603cc616417f8386071c34d832b025a01748aa40ed8042104c153864d0c7e070c0e385750942081409982f5050e030c02e80ed02fe01b40bf86470c9a14dc31f82e9055e2c541b08c35008a458420842e99036204c87e87eb04de07cc11481f9045e3134377417f8cd2346a076c1c3039202644f782a70042104c25081c70386193431f857502660a1c185805d01860bd434d806d0dfe03b422e84610cb616a43a9853310e22074155817f05d208aa37fc0210826071c0e1864d0c7e15d409982870c8e030c17a85d5008a0d84157881b21fa14cc3348c910b7a342a377c1cf185648b4656453389f613e42a5851b188d1286326863f07be070c1e881c70aea0cbc09942878c9a18fc0e181c7190505fe61a82cf193d008629982a7038a071c01080c30a12006407f80f38eca145416681c3038e04b409782f50a7e43b2010c533054e19340e481c30c8e14dc0108c3b185203cc37f804d134503ce000806d186a023621d88bc80c7070c0e3812d0dde04ba010c2a707b20f7c17686470c9a14dc299863f0392071c44b8c8105a6146c4ac89a900c631cc04685d5008a0d84156881b102643f43f584f703a614fc0fc8021040a05fa046c1c9038a071c2178a0318fe2fd414380e301e5018e0e48959038a27ec3288647038e24345e8806100c62ac45788d2304920a1c2508ba11406023244bc53305a60a9c1ec83df05da191c32685370a36070c0e289fb14aa058c0b090fe8a6733fc44b81c90386278c5ae8c108a1319343238533038a071c07f80170a110c2e31f830a912f26bc44b8d1a935f0a9c37f811f19d2266621d828e92f318fc32385d5008925760e181c7100904364ab8b13021a297a4abc10f021629ea4a7c66d18b92016191812c8ea31b8c8a8474d8cd63072354c0030cb51a6e326863f0386071c1f6800507e204b4097832b0ae90ba61ec83e31009021e61f80511851007611784630392070c328864707e6348c3a8801d00da1a6c04380cb01922edc6528c89136a2d7406cc04d1821021e117869b07e619341ef865107c60f443a6822312f20cb40438ba3189e32743548c9b05fe280c2278ca108562572043c3e307be088c0e483d91332031c1748087173a314c4ab8c57184a26bc06c82cf0046253a4ccc06d136a2eda043c3df07b20f8c1e882e913322e648a58c31135e021c21589de93330f7c1e8832d038607145678ba9174a0b3c17f8ba1149a057c4f940d9838a071c0fd8b7312ee26643f9883f01b126d60368cc519b2047c4da497987c60f7c111806d038a071c06280cd176e32946208cc518ca322409c81fb2292057c4bb474d80da07240e18b5d0e9a03344f7474d8392070c5ae86a90e9a24965f8804d18951d360e481c316ba2d64043c06d07be070c0e283d9038e021c5ca8bf51822031c1748bed02720b3c4c4815f12f1021e0368087018e278a043c3df0392070c1ec81c705d201345d08c2902720b3c492808713111aa65fb804d18e51a6e00081c90386071c01f869b18e61aa45ae804d17ed1aa664d844313b100763a883ef003a1aa402282250392070c0038009012e2542354c75107de001c00e875108b20fcc32886471a460f641f1800904ae1aa435384350c7e191c1e8874d0d7e175c36f8788803b1d4402c801c8ea30fcc328864719fa126a00ec3ef14d6007215bc6dd14a100761f986510c8e348c1ec83e304ae1aa402283f307b20f440df801d13ea0dfc21a864d038a191c0e382b70dce1d424fac04506fa10d4371850893db07240e3803e93bf280c61d49d98cda328234dc1c9038e) (q (ReplayFast.packedGroup 6 0x17bc1c781808c830dfc1da82288a171db41d08cf487870f0c3c442a38a52102c28588310c8618dc20d865f158e10445e5800f0dc61b7c22f84cf04ea0a8a2bec66d1fd90a8e321841b0c6e19042be84cf0f560a8c06086c1079e1e223d5c751012d1ea60248e068817102c20480010caa1442285c50b0a1a19545dd47998cbe43ec4fb835b16a22d8a3c9c59503411dee1cb817e825f00143148621025d1a1632b86890d0a0a541ad817e8ee30e4c378c37b02fd1bae37588f90dda2452375c6f10dd623f23b2c447117916961ae85a5227118ae31581b28e8f17e427381a0817b13ac05e433f867e1d1c1c1476387220ed40bf46bf8da61afa3accbe514da06842b1905c8ea306a404a822d18ee0dfa093c65d024d1d362d084e103411bfe2b784228c47188431186c68a973dcc7bd854b1eed0a363c9828d10511bbe33690be8d9b11040d044b7896e068234dc66d1f311a4e68681d48ca30b44793464d88860a3a325c66d097114b61eb83dd05d9007606380190a5a0072323c05d0cb519168ce856b057a179231ec32b0ae618f231fc1d70ace1c2a31ec423084207dc0fa86830d7a1c9225fc4bf037d06e636e81b88c1f137c222840c8bd3188420684df0af11796287877b0a250ace32f840d09220aca2eec3d506a617f22e6cfc10cd63f9200ec01d0a1d163635e8a06803b00743664179803a05e22bcc01d0d2515d600e89b88a7b00744ea4533803a1dc2284c01d1145141600e876289fb00744694367803a0d9a26ec01d12f906c600e81b089ab007450744bf803a1372250c01d1961113e00e8960886f00743e24433803a22821e4c01d0791094600e8250883b00748dd4407803a47da1f4c01d08650f8e00e84d487bf00745e943d9803a2f1a1e8c01d1a050bc600e889e85d3007421b402d803a00b215ec01d0c950ace00e8644851300742e641c7803a18f20e1c01d2329068600e83e882ff0074178416d803a17c41f488810c361c7c33b841c82c30074211861b2412143c12e8758823b15b452140f394ce283408e834f0c1d03561918798817b01bc907409d817a16344f3408b825e0d3c0ae40878dc62d3a022c53f16c500864c08a04803b021c00e8b551426013400e808701a9007600e8021003600541e8808b0c7e0f64323809d06fe01142ec822d0456489c25f87cc813b027400e4021811600741ec83d10042011404e837e8043021c00e802116c61794046408b810e18fc010864d01e615e404540f38dce2d3c00e40e38dc22d3a043c01d07d6021c88d865f0039021e00e865f010d022e5b1801c810f00741f5863f07b2191c1e880f30dbe10d48aa85d9152d01ee2b48b6280cb1b4c357405986d61aba00ec07b00b2007407d8950803b019402c807b02c20a2400e8055057a0acc3d4808a80cb016403d816105120074024804d010e0af415980e3172a1184032917a81c717a403d408782fe01ee03d808705d201641ef82890c8e19440b0849d034201ec326853d08c6038c0e181c70a4204e456689bb132205b463943df974201445d9407b8c8e19440b0849d0512004403d42e98ca2191c0b0849d057a0a2663f804d16aa30020e4c3f10ea1071609c8195131105864c6805908bd038e01081c903860ba463080e3179a0164023846117e22d74260816081c700841748c610392071402a80e318b601ec1448c5d1406249203dc1c9038a01ea15ec009057a113a185c3eb22790ba60108b55009e2fc203dc07b057b0074159428980422f3462d800900ca2e720d0c1c9038a24320b3c425081d058e11788b682c3253c62940d98492237a06bc2ff05a229fa04ec3ed0042193431f865f16c64554887857880c31b941be82ca805f0df426c402586fa482a010c0210192070c0e38805004a00bc212806119222ef44f6800900922fa2030c66b004a00bc21280210bba2e9463c89ed00120362012c02f0042177431f81c90386071432381c7013a31e40308025004e035c49089230fd2059c0b1816119762e34496892708562f641be8cb701c61762030c0210bba027463c81c9038a018465b8051197e038c0bfc5e912a1018604e80210bba01840178c79019210ac65d83ed164203620b3c02f004203242ee87e905120682030c02f07c600842ee83df003e059c111817f013a31e45c68bd9057a008c03042bd805e05fc01085dd18f218fc0e481c3038a191c0e3898502c605844cf899b06fa175c2ec87e901c6068665d842b196d059e01085dd013a31e40e481c5121a03660248bd8813b027449a802f084a0a3c0d0409d803e00bc0e181c7013a1fa406b816702fe0364011815f130905fe0e481c5038e24c4011897682cf070c0e38021019204b43f483ed0bba18fc1ef864707c6088c330912f0bae011415e865a81b302743f480d70386071c01080c9025a0fb400f85dd0c7e0f7c0e4864707c603640af89390446072c5b88661225e175c022894705620af449e843501a630fc2de830a81b307240e181c702be248a06bc02f004218fc0e481c3038a191c0e38025004e2484491816302c224b45af8926813b19b406b406180b207240e2893102ce254a017c021019207240e2802f00c2004403d82b3049e027459040618f5607240e18967004203242ee8bfb12ba1d32017c02f12a203641f6802f00420324030800681b305fc06b402f82fe) (ReplayFast.packedGroup 6 0x9ac108817f049605ae0c288c282bf2074028816b055e31f44058c6c812b19a404a40c18002118430f89d715721a54138822c812b1534434915f0326046417a8109005619b404a81f707821f4c0d740958a9a21a48af819302320bd4084805d018202547e58e0d00a2474c8364095878a104c27981670dba13cc04a815e82cf1c9c39087a712ee18942cb81a082bf001402e915510e220740af8051009e2b94736415f81a23f1463e906f182a0db4871900c818301b427980051f82416c028905522aa0256230845d0c3e209a015c8690a9a457c02e802b0326046408a8139012a057c26a80c1021213cc024804b0d56257c1828e51171e1da406740c18cda371a04ac54d10d2457c015819302320bd40848629018202540fb40c190d219b42a6866922be00ac0c981150272042402e84f30181057e03688690a9a457c01581930232045426a815f23a604e402e816700a22c3a0b3c0051e260bfc1828f1f223611220afc13902bd02862b8910680571354015806d0142057e3368f0e814300ac2a6806d09e60284336880c81bb19a482d40a190d2457c09c811510ce1eec06e815f168100ae43488450a9a042443387bb22be1eb402e84f3000200ac20c8669084a19b48b7840d0a2a118c05080c1027203744f0811502be0604023816683033f1400280010c9e196c70686e105a638020b3c2cd003e015c01481f910ba3f2c002911b02ce287c73f416784ea025c05e82288183001478c911b019d02864358853000a012c028804f08ae16ac2dd85b301423c64055d1551f99028643387bb10d2457c09c80dd13c2045c08a8387075a06940f7818080571534434915f0f5a0174253830700960144229804f095212ac336842d0272045c08a83ad034a1f8c3f287e1224e1e94050842518f600ac14580aa814304e443387bb000245bc206851501ba27840de833b070e0e3c0c086311052028404c8e6c814309fc09c88670f7621ac44588690f5a007c05084eb017a00a40608167050a07fc14685530d424042216c82d1c850c1e33684a70a9a13cc1838f1323a6371c0248eec860f0424434915f0f5a04e408b81150c2a023c18384ad085a13440154307875a219c3dd886310ca20842c481a502be033c06d82a7067619a418340ad8f2202b2339c2d10ce6073a2aec55d03411076110841c8603137c361414585fe0c040a249a392ea056c80b455189d610322a5c54b0aa241942a690728aa3153c2a89060933f1a6c7bd497b9e9a0c047ad497585a20b4c782410f821e3a62086c02702190446758806d1d89043e7368e911cb2002c7494021804225ec088810f12e90c4e18982ac92bb0b4411a88b6837706ec190895c92d70d2c158896b02f208b24b1c02f0a12258a4cdc3ed22351f3600491468d1f0b4418990e2840b121c33182050b361042270c663090e1f3434784e0932320fc87e81d88a271b7c289473790de1cdc03944e1938646fc270857480e701cc8cd498d88da349a4c4c69303aa105c3f990fd230126167a683ef00a23dd24c0c275045202f404d497f81621ed21f0c3e1056905561ac815492730fac00c8939105d25be25e84b1003215d441782e9082117a621d85e8875f02644b7809a83c30fc43b341ad899a06b413e809e81230ebc04841df83c2077c00b852c92fb257416349798b2a165c0eb49778c7619242bb49678cc2443a4b2c47f0341237e8a282e311be2a924b0c61b0c3e027a2bcc5730dbe15e24aec94f09b125662588b78929f0e444e58267129d254e32f801c8f9711dc11a87ca8a53158c29481a090df146c16d886e92a3031400c866705c6237c16344838a36120a4a7d1c702fd15c627084ef013115862b08571034122163af886d10321b743c082b70eae16a41b0888509f112d625a845c8bd3197c21085e9083d15e606581b7a24a191204ac095036d13a627485788567005415949478196156c0a68130928b0524096493d803606c249cc05d000d12de26484b6926b006489b492580da2492049c4e5012524c60069146925b0b8c8b54927a2be2c92492c3ed22150b9e173817e92470fc432d49218c92459248ac6e5112924362b488fd8a26143c21192090c3617c48d781a080cf15cc191872300ce128a27ec39109f91f7e11f8d1d02fd1cce2d0873287bf0a541ee83cf07bd1c1632f800f06ca2dbc3ef89450b2617e4310860f03411a5e28b869705a20fec76e883d103a223415587050ded237e1d981e503c60d341ec45498b3a1522469ca1d178522f6244919691470aac61e89e081e70fac225800f16de03cc00348a1892e041a44ac37d11030b2444082ca82cf006c333889503c20b340fc89e118f614540b3489f96c62ddc21d8621105d225e36f85110a1e17142ac81a08127024c54143d3814e0f1c30d848f002a081433183d30506166c4b881a091030d2c116822b1a3200b2428c0c906360ddc161440f802e140c0f181e5053605fa07ac85d008603d420740d984920364115822903ca32e414a8762906332e40bc8228905f0064206916f09be15d2402c7f303a504ee09d81028fd311dc11a8a6e8fa311dc11a918a8f8b0b44817411d8caa0472321c6431f4215ac85c46438ad215b47c941618caa0584289462b8c1a14cc4184617825620ba23cc29722f90f161e2862a834f0e441d984788123185c04881a6871f))) (q (ReplayFast.packedGroup 6 0xa9c0ad810900022d2445f8a7f102a08bc11a81f922be38740138d8b0126126442a80b1089a05641ea808281270af47ee4027821207ec09c9053022602a40ca8eae804705c414680c700a6195400280230cee1ecc2218027012614fc20d8389169220548af8ae710862c32049c13f0846014c0b880c7051a008c22186550cee00143d98027088204240ab8661120a0a9c16888c9045e024c19988870c52151c11540938caa014c0b880230cee00143d98027051a031c22188c9045e04fc2118109054e197400081f503e60eec049833107aa020c0a08deb009a02a46d941418212014c11a8fe3009a02a475a413f8846014c0b880c7051a008c22186550cee00143d980270e461c7c1df8a6302120a9c19683d5027e014c32e82d114fe07ec6c882d100a600044648a7f045e08d40fd8d310106024c114413f8cba014c0009059119208bc11a82291c06024c041402785ea0bfc18181f5222a416a011c17102120a9c02984210ad2009c18180231fca02a40268eb6804f05c41468053018e108429f81cf05a213fc2838557083e198448284f3169220548af81ed1b82354c7788c371866045c08c88c914fe04fc0a08027032e0a14119882b15da2bac43985e10a4507b65a488130fd620548af865d00a6000446d822f1086364416a82291a62024c03e844f00f2137c43b41cf82e2108427f85070ad20a34330890509e604241538053165e0ccc011801f00a601741688ad915ba2b540e785870bc2148c2f5843080470bfc01141cf884214fc5a481ed073505c602981710cc2073c17a82ff201207dc02e902103ea19ec20f86550606163481441718416073c18182ff05ea014c02e817104b31354829417185a2014c0b88fc100a2013414b417193ba21c4029865503ea07dc0fc86790cf6074c20f84210fe214fc40c84fb055a05c47f286bd0e41082e0e7830305fe0bd4029805d0caa427482b90ad03ea07dc33c867b0e421af420f41ed83f22054493894c839f0a3413682a70212033c1058053064a07b412c8229045a08bc1b082af102a204c8af87eb039e0cfc29f836506750cfe08c833f032a350219fc117026e300c4a641cf9aca073c1b281f90a7e1cf408b41ed80a60cfc59783650a7e0e3c7e08b49102a457c3fc81ec871f0d9429f8b2f00a60e3c8af87f9009a3a4c0f6c1ed0f72045a1c7c81516910cfe0298d65067701346a04325854e0424067811b04150c1e1db809684171974029805d213e3f746c5805300ba0b444648a7f045e08d40fc82291c3a082c15ec04d1d5d082e10580b1153509b6146805300ba0af47ee82d1119229fc117804d03f608a4757826d20a50af614682bd00a2014c16888c914fe08bc02781fb045239c41368fc0857b014c26a82bd1f820b442a142bd89aa0b440298a7f009a07ec14bce931dca4152145cfb100a20a2a146c0530cc23ec4146805120450a36029805d227e4082145d13f204503a6880878101d206e213fc6410455099e2e281a0848b253c165423b85260a5c0414223845a229420340f5801e03d210ac5f5067d05b632a816c84230fac3bc420b84c60fa202fc05f12f5080612287de80cf032403341ff802214f202fc10900bd030606180c080e7146c03941ef819619120dec4c71059028600b80a0834b031449640d98cca03620c9c65f113d0606002864682eb197c30741738cc643da0b2c0c50649057e00a864e822b003410a410f86e21fda086c00d0415039633080e48203032c15e40d58b361d1a05fc5f5150902f606480d48143081c26e403989de00e44554095801a06fa015c0010bd10086434884500da15340158021094e1064212866d012a028426a8fc51f82013c49c84cd1cd902864348845094e19b42a68419084a01b4028804d1a9a24e426684d51d2d0256212810900ba01b404a804d018a13cc26184c7105e13540874095884a017426a84c3105e3f02010c095017a028402680bd10d2457c2a680950042045c17a802b018a042427980bf04022c1c527810f23a636ba05fc8690a9a01b400f802b018a02548af8021022a064c05e866d034902f6434915f0a9a025401081150326060408b409580560314434854d22be007c02e806d00aa0124023804b017a3f4c7ef8e75012a064c08c82f505fe1f4c7e240bd8cda011c02480550056042400f806d017a030402e809509aa39b204ac001012902f67e08e710182202a010c15f0042028633680a123a613546f340a180da2e42010c66d0041025604f8099014215448784021809a057c04a802b018a007c02e806d034a008421a40238606416a010c15f08c216a422e8095026e00ac06288710a9a042440e886b0faa007c02e841309e600040de82f5021600840b982ad02ea0b34080891f02ca29744ab810d0ea6008c51d882712560a7c31d80bf017a202c0f2864107aa088a0b2c9770a09008608582f5026e007c1b08165045602f4447892f0042008c1f189d0837b21c440e886922be08ea0d2c45d037a474c23f81a4837b41144058ea0834b18d404c8db082bf025401580d110e221a42a6915f034a046433681bd009a057a0dec4d51f8a013c0de41a5812a060601582f5030206940278b070cda06f64168e6c834b0bd40628fd305fe2c1c7e2418180560bd404a801f00a201340c0866d105a3a5a0c0c001101607dc13381f51b6e) (q (ReplayFast.packedGroup 6 0x1cb429086f6811f0ec40db83211fa63fcc2b68f5501163fa4159853f1ad210ac16882ab14fe20540fc884522be106408c808f0311158e04585eb1fd10ec60db82b3061a3f4c1688b4314fd0ace15981b706330bd468442b386323f7c1598ff71fe60e3636f8b4e86333ed417a830d1fa606dc0458fe914ce35a421582d10cd23fdc1c68319183e1f446f785631fe615b47aa8559036e299c6b483b100463fcc36f85110aca15b40db8a670c6626542ec85a50df90ec61d88ef4871b0c347e98ff30ada15947da82d101163fa46b4842b036e22741778319183e1f446f7851f071a158e28a8b43006d0e361778fb51fa60b443e88def00223fcc48286df0a2204ec2ec83570df90c660f08ff2861b3fcc0668579036d0ace04585b2836f022c4048fe8824737bc0238e74821b0334373856b036d022e7f9808b1fa604347ef85710ac60acc6f78047088239d2086cff301163f4c71c810d1f8a048c7da81b1841a06c40098def008e06261c68e74824715e4186831905ea15c42b1853f0dce29b40f78f5517362f940bf8b2f034235a409181891dea0b6c290884313c21eec3e145798dce25f2086cff301163f4c45c85690ae1022e0458fb5021a3f7c0b0c01b0bd104360458fb50cc23fcc2bc8f5502c23f140868d09036235a417a801704f33bd4169827882c33fcc0b08ff301163ed433089228af319842b581ef0abe108c36f85791f8a08346848c4d17de1aec343457983de058636f88b881173fcc04585691fee15ac7aa83030cd605847e2408b9fe60d946b482d116c63f7c0458ff70af23d542958fc50842170421288d319a114ae0fd82ff14fd022e0458ff284f31484451408b8cd63f145b18fdf0eb2022c7aa830302c30c7c464408ba0ba21340b087a114da0d940658279036a159c045852b0b5616f42fa88371fe917ae3348ff68bc319b47f445c793c23d522dec6e3075604a42e085bd1fed170636f890c8b7b19ac26a8fc48b6719a47f4421985ca08622cdc59f0b3600fa2d5c56b019614322cec6190f25166633689a28b2b19b4840458d8c3a1afa299c6df0a2214cc28944af8c4e12ba0f6c2d103d9022e2b580cb0115162636f88970b9614422c3c75f0d590a8e1b682ac82e7198c0b9920d05461ac21c1c6b10d5a0a8e1d0838284bb097415145718dce033447e455189961b1c2d1809e89ff032c888443988ba071c22f440988ba117c259826684bb149421c84ff04ba1022151c9590aa2099c25e82a28117022c09a45678be617e4286455d8342165c2ce862e83671fec0d945578dce033444044b19e6e1d8479d445b8ed242fa20dc52509fe1432205c45b0ac6155c27784b1083614a4133840a88b72de42b1855709de116a2a8c95908b7099c22d454386da046a29ec013037d14de01188488a47217c0bf451d9f3e1d847d142b388760aca283c17f02f21b6436145058ade157227fc001004645ba277c48512c90a8e15181a089bf0924588401d8dbe007226ec84322122e12268d2090d9a1082262c66b1f5512be38c8cf0895b0b2c1c882c6895719ac76744a98cc21282245c66b1f4d099e2e582668903122c24081a088af19ac7e044538cd63f1a227c1fb03a511262248179089b1cc411083fe8893066c3c287870ace18fc0bf835b024d110621d8a34840b121c102920d082225c429b443189e20d443998420885b11ac351442991a20aba1f4c5171f290efe8b789a508190de6372837909b212bc1df8d0087c740647da903700163d921d6c46b21c2194a131c26304e200b43b1822a871f01346d742f380a2013c6d542e185c219b417942e19c1a19a470241218242025a0b0c02302c10626170852b03110e261b88243848605fa198c4c706610dce61c846b11610cfe06685c7073a0dca19dc0230ad20582198c27504521a9436143258a3a10a41fd4315801206fa122c245058d0b5e1da877a85ab0fb48c342c586a61d8a15dc24b04550a7e2ca8576852f0c5468441cf879e073a146c65d0d3909b60118655069e0d54163426b8cc20aea105c37702ca05fa0fbd20308be122c0d041f3804644140af91d3138a166c26281a082e305c40118001083e1bfc17481a112e2116a0f6c36d0ec2170416b41cf853e1ed20e2d1b7146e2e120b8c4391511056e2cc861280bb017484a85c1211501762de85bf2121014e1b0895c8047197c011815b009a008c0ad805300ba3f740278170832f44fc8294171a27e3f7a0b4c8cd0e81055636386230e3a201a08dc2cf17fa2d82013ca3119c5008e08d805300ba008c33090208047014c02e8fdd0396014c02e80850046055416280491c39008e0118109004d008e029805d00463e2a0adc0531ce20174757913f00a23ac20aac05302aa3a840268fce82b3014483d415580a6017408d907882830b6c8db87f3027f1efc87e8bc081d30df432a80e8822719dc2d840a98002323a013c2a70cba1984029805d0caa3e2c84f80cb01860b4484e8fdd05de14e4794851b0332428c4ee8871116a338c27b86f70df216a42de853f0e521d7c84d87550eb6118422f862706c225748718e1d1036204c21987bf0fd610540ea8137045e05a2011c2a70cc2014c02e810902e2031c482828d0046056c7ee8f29004e0bd417f905314ce07d40fb80a91b1605541358eaf035e0712013c05300ba3f7432e909f1e52) (ReplayFast.packedGroup 6 0x6c60d88fc9025200742358fcd0f5e136437382cd06e21db43b08a6f0fd22c6c1178de70da21c1c24d82290ec60b141ab8a7680bf3eb40d88fc9025200742358fcd04263efc02f919d09fe15ac3148751036a13441e583cd0ec20b442b3876d05d62bca109c7af09b20b341b087090e061d8437a820d8e8206de46688ae83630fc48a886e71f7e06c40a3815c83630b447a6805f1702206c53f88c9024b20fc0fc822f024e0494146414787e24544373919d09fe051c314913109fe168c0cd4147a33a1d4427f406787e2454403386e7077628440a34191819a032c199418987e21b9c8a8414d9eb21f247eb4123823e3f52080c66d1fd500be01781010b9a0bd400e81231f76053480085171872210440e818916923f620a6cfcb003a05340fa412385ea007412981230cd6145c61c8841103a06245a48fbe831301b437281d88247094c0c4812307da4544372866b1f7e06dc0ab4101805e06c47e58ffd0392064408081f58cda3fba0c8c191066506c601781b1031107661be8509059106de0fc8146836306c4199810108a506c61f686e522a219ac7e3810103230df41bc880e805f00bc0c88fef034b19b47e54191805e0626335815d8cd23f0a030c4250e52075a017c01d005e05747dd8fcb1fca01b428b814d200211ac61c8841103a01844c78fd8829b0fb48a8814d241606060278e7a82bb115c00e802f02ba094c036866b1f92018423585171f7e0ff430388410e1a271a0aec3ed22a21b94129866b1f7e1a5c0ab81f902b90536369865d0e9e1d243db819a81430184011912e805f00740508fbb1fca3ff40e48101200204a48878f5b1f9600bc7ec82d10a5635bc025893f1be9028622b80a1003a094c091812908d601843358fc71f7e040402f8b49103620fc1fc804f2242261a091c66b1f9102860e4845280cf066c257870a806304b46618130803b00740d88066803b048c05083eb1f6a019c00e865f03023fa40c48ff522aa3fe43b0814d1fa60b4413783a91eaa153411b85150a363bd44df8463006229ba0a6c067064205320c4cfb50142048c32f83eb2236196c7e982d1029a0bd43888a7f03f20ffa0c0c06701e635a400e8b630c7a064c29f8f551dea0b6c5c2851b02a324dc43341239f6a3fdc05085b30cbe019c00e8b630876064c29f8ef5038a07e40fa84310d1502867da80671fbe02840a88ff502463d54195814c8247048c7f4801d0a2e019c2a6847d0c0e35a45208fd28247048c0fc818082a3019c00e815103f206047f482131ad20f841438ef5059a0b4443e8fd28303019c00e806d02ae3f4c370832104890546033801d02a23d5428b81231fd20b640aec425024d048e00e806703ea264419087f31036291c7e940a19f6a3fdc05085b302ba1fcc00e83ed0302146477a801d00da019c5598b210245060639c801c82bb019c18f81d082af145c1688739100905365838066828f049c48e83fe814307e40c8806780ce028400d8fc50cda17a47f441198dc225440d24117801e2d34021814d077d02867e280a1022e3d547e28fb51ad204647e9811d85a214aa08cc89b01c6019a08bcfc51136019c4cc85e08143019c38285e0811f0b8c428840e80ef0f241bb838880cf3f14033889b011e01dc2f0408f9f6a17847ef801d0a2e023c77a89910fe622cc8db919b05b6332c37b81f90e520d94221853f0d16232c34c8c1e811f007403685b480cf3f7c7e2889b00ce023c2f0811707da0074036899110362c54050411787da007428b806d05ea0bfc7aa84a31dba04dc3e084150143442c77a408f803a019c44d8d691fbe3f147da81fb0a2e0b44143852b006e3fa433a8f5480cf226c7ef8d691f8a00747e986e1011e3ed403383231eaa18e433087a11fd1019e6b4808f1f6a007403689b105c6178400e8ef500da26c416685170dc235a40338f5513c21ef43dd883d10ce0762047c01d0dc201b4047831d06460c447aa86391fd20fb48a88ff512d645ac00e851706fa0dc47fc817f0ec21c1c3e58dee811f007428b86e100da26c4166844f0fe61fc487e888d0dee1ca44538722811717fc24e401d803a022c2c281b6811700740db893d1ad23f7c7f98563036e022c7aa8117003a0c6413c8563036e007468483270cc20282045c6df07e2047432d401d803a3fcc2b186df011606047f4401d811e022c7f4801d1fbe03cc404401d82323fcc00e85630a261b7c28785f107e6299452b91590aba16c208ccff3011e0fc486b408f9fe6158c36f808b1fd206042b18d69022e0a9c7f986df1f6a00740458fe90a1e145408c8ef5059e051c7ef852505de19b47e2808f1eaa055c45182f513560f14393408f973e0cac04741478856274c46c803710823f140fc87c102a2171a08cc563022e3fcc36f8fb5003a022c7f489531fbe0b4413089d2822f158c08c8fd2811f032c1f881f50262057401d915b083500760a38ff30ac606dc047808b041a161433082971a1213c408b801b003a1df442e41478ac604660db83210619045e106868705f2176a047cfb5056606dc29f8ff30762158c2b686df06423d547e9808f1fbe03cc4a98d691dea210c8af88151629023e1d881b706423f4c7f9856d1eaa022c7f486fb0566079c29f808f003e0b4446482ab14fe0a1440a881b1026457c41f8889022e0c941a28203100620048cf88c1028e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f46f38b210e6e3bb2038c0271f5a3f0400e80671f9a00bc7e386df03b23f2423580e91f861d840388fbf05a229bc3f4822f1bce043428a85211dda303400889730a2215942ec86d1153d043661c823d0df101c600e846b07e20334027804b1cda379c0d18d61190e20ec44589330d45019e017802700ce08447e04067804e00bc36e8fad003a019c036851702fa3efc0da8fc91872210441e881d10da0552033c0271f5a00bc00e8fc707e2258c7df82d122aa013c736878104ea1b041148671045e0cdc37e402780ce00bc00e810d0cda045c108814d032200744cc8705087600ac0ae85bb009e012c0fa8027146a34ea013c2d103f6009c295807083eb28d4737415d9fb63d7408e8d70829b3ecc21d8a352435045e033865f07d6446c0174113818624d2086c0670cbe0fac017866d071a3edc7f589990e0a3d5c6b5911b023a3f52050c44b022d01c676b89c11bad019e050811309e600bc00e80671f6221d47f3810d1f9e0574168814d1ea21f242958071103505361b7804f1ce104367f38fb102ba1b841f691511fc61d844378ef102ca031488d823701ef012c6f54071a1fa04346b240678142044c017801d046201c407b85bb00ce19b47e882d10a2e349c26d90ff08da3fb41b087fd1bd9019e00e85bb00ce07d428b84db233243cc0a641f58f3615cc14784a706ca10941d68fd702ae35b2033c01d0b76349c231846d00ce0a3412782f281ef07d428b8fdb05a2013c02584551cfa37dc3f9881b06de03dc227825284df0b44136c51721fd055e0fd815680e313cc1d5801d04da09bc038851709b615f2038c26f0b761adc37083ed0cb601b42798d2708da37cc027823700ea142c0b2889904ea14e41b38071045109be80181f508d62734027853f109a39f2136c65d0dc21e8400e866d009e012c7398c711bd9098628c84da846313cc00e88611a4e118c235846d1f7237940b6c24f0519044e050802f02263f847d8816d1f9e08c40ae4233859e0aaa118c6df03de15a47a88365023a35920b6c16d02b9060609485c0822700740508181005e08c47db81011ffe3fec1198fd508d60b443b08a6f045e08a413a811284673ffc1198f570dc23fec09483ed08d61d8432d82611ad6110c51a811284c31b840fd82451be208dc0b28acf1ded091611a8a2b03a108de38387dd0a7605fa119c6e1064615cc14789e5133508c60c080a1005e08c41198237003a15f4336824484a7356c3e48d62848b11ac7f88fd105a21d840278a6f126639ca11bc6df003a15f43368ff10ec2013c0258e731bda482c13a87070fba08a4105822f1de614841b942338dbe07bc2b4836502da03a47eb8f59023a35b20b6c5690dbe0fc4066860d0a8a17948ac911d0c7605b432d42319f72017c074c6df0ad204a40744181805e060400e41f58cda3fc20c0c181020207661f886df22a1060632e87a10dbe019c089c04f1ced03a62f291d4814300bc00e80e90302044c36e80a102ba1e840118fcf05a20fb4279804b1bd62c843e682ef0a723bc45cb8d6503f60e6c0e28a9d05ea14fc2a040a182ba1b741f687a10142008c0ec41b1859a0e9a0aac88d0801044e01780e903021b7400e81f5022619b47f6846b0a2e349c61c85a9108220f40dc881d10da22341be81b0822700bc279801d07da45543c0811302aa084e027804b00ea0bca0aac84d099609d40aa894083eb01b40dac6dd0cba45443548c230dba19743d087810da61afc0cd827504e6099449086850892463a0d8c4011fa1061e13b849883033ec400e805f0dba0fb48a88fb902fa3ebc28b846b139a30e429f883d0b62223444287290de505f603686dd112903a6017817d1fc23edc08086dd003a0fb48a88ffb02521cac0748fd505a2044c7ab852b009635ac49f8df0822715cc089828e82fb00bc0e4817d03020074336818703233f44168804f1ce6058e905827506c2058c11441878dba1e040bd4181805e0cec887417da21e0cec02f417b867e33520aec66d1fb9017e3368fb2805f017c7e5802f003a05740a3c43b036905162c8814480bf00bc00e866b03ea012c2f480151be900be2e6802f003a017c27983ab02f63eec80285bb028e1adc8004147a00a16ec348865d0da6145c693846308da1194234828d0f161cdc3568df504aa2da477d81470edd05ee017801d0cd619a47e1804f1cda09d42a841478d96061c4548a290fb205f2086c3650a7e45d2033c4cb04ea1c2a02fc02f00be3eec7e58ffd03ea00748028fcb1926019c800846b021a3f643b082d10fd229bc117823104661ddc285822b06fe0f541c8839513fe051c1978ae0828f0b4417b82fb03d205ec2908a24821b400423590050dce04343d08f5b0ec2051c17a81b1032235bc2218a35030106c6235884107f2013c2128a351cf506460fd87f50f3e0da20a3c6e7200204a43d784d9095a0b343b687e914de37d41178707127e08a416287631ade09b416f81fb134204e477d406787e23f2c00e915100ce1b9c0a38fd9009e012c7ad82d10a5639ec6fa80f71add017e3358fc7005e017c0ae80671f9206440d841b5946a2a520d8cfcd0ec200747d681b1107620f4445888d085a26dc11a8eed1382379a0d8c01d08d60fe421281b480bf19ac7e3815d005e3eb402f81b11f7e0074464822f0452013c13a8986836b00740278a35130d) (q (ReplayFast.packedGroup 6 0x1e8425084310dbe127c239842b0c86102c71a90cd1b42157c904919d014611dc3b080bb084212da205c0f907623e820c1c23d0cc2060c37387a083070424205825d047a1ffc33080f908460ec419984a10862127c21590d1211e38d486682ff0ec211dc0c144318cc21284216c6d3049243545f2808b81161aba215c66b0815108e205823d0cc203e43d086df05ed10864b68a750bf616aa205c0f9047a1ffc33084a10d9d09764b3823da27e097411e80f900f63b2426a82e98cd63a5a12ec23d00d2102c12e8421084612f4174441b8e2626da11ec0f9227e0e84758802709aa3a5c07c913f02be01d43d086df04790e8689f806886770b443b087e886170b3c15142458e661a1a10ac2d11dfd03e61d8841b009e03e433584a90427012c6de41ef8dbe44ca0c1c50b16350606172818281f303e420d8067009e443c335833b1d1903e607c80cd0b82106c33580f90dce2d3c0278eb704261e8207cc18103b203e20c0c0f9030246742af80cb0ad619741f686d3096e159c146878b0d5a0e8410a85aa8303060420d804f0cd6399a0c0c41b0616106c07c804f05fe19ac2168e8d08860b4457f812681f3091422880f908561b7c03d81ef1efe06047c3442b81f2106c185c04f061503e61f680f90dbe10aa07cc245009e106c411841b0cd6399c769856b01f20b441b28b63084a352475b8ac5235a113a122c24507631b7c1f6842a848b10c420d83ed06ca1c1421c83b105fe0c140d1901d2132425c70c876118d607a412244398862106c1f683650762068c335804f1d563a347698dbd046a2322218c41b0cd6013c21643e18f3202345b186d507c110b67558d49023a3a32173c2e703c910ae19d865a88370e243ff840c881f3a4c0268fc0881b1144027898681cb03944984403809a3f220bdc6e302f5048e0368122880310e42064173890e05ca105c3710415073e14a81ce84770f5c11d435986b217721fcc6550e010576331815c846f008c11b43e18a4a14a21d1c3a308cd0ec61f8853685e7012c17943ad819a39721cfc0c312890a761cf829c8683008c29d41658dc20592033c1cb00cd05161a08144875310ec32f84e9179d0e26228834480d30134013403387da22642658a3504ea1b0c04d822909da00cc034920e83eb00040fa437d8a2a2ba2054c0b1015100a609c802886d33cd408f8f2c83eb07d4201419d833a03340648f94833b420c0658f8080cf0da40334177977203240bb406780ce008c002805f033a19ac8879155219106760338023000a017c036866b033a4554853419d805619b4011800503390de63358ee686e71fd422740678cda019a1b5c6d704ad0c8e1678f3880cf017c013805100ce0c8c02f89152116420437187a1067629ca193c7cd064d0da602f834580a2009a191c32300cf019c19fc275241608a41b08337845e0cae16888b68647017c013832300a22454195432380be009c028805f004e0c8c48a8595028201240fd8e150f9a3622195c59507da2c84193c0491c29088e45286f104450c8e48a8f1e864319b479a431f8cda2a2a18ec04b1b710c6628c82cf08aa1fcc40d898a861b19b485a42b3907e43f41fe83fb09ee13e430485e30b06134c2e1406780be019c01341b98dba1e0479181b883e322940dc4087804607c2033c08700ce008c88740678cda021c02f805100ce008c0028001056617a421e42b3804600148aa82f680cf001403690b5023e04a48458067218d021e028805f056601340438eb102be01d4887430b8cd63aaa17dc17905f3376c0bf41b98f021b740dc87570bea1dca17bc66b214d0ace33682b2858b09040bf42b380be319c02682b300be014475d89150f9a3a946a182d103f619ac0e98ec90fe61b745a789911d610af600a85e88567017c0af423d8cd63b220afc051009a27a202fc05f047a10dc02f41478cbe111c0af405f80be051c89f82878cda40ba108c66d2105051e336814700be045c108423d804616e2108d13f1fd5017e108823d227e017a108c211052e0a1a0e3c015038e057a14bc8bd03210a1e11e866d050e09dc2178254850f0a9c89f8296842319b411e828705663b9433582111fdd0ace3368287047a3b945198fdc852f3f740368296850f19b411e8286852f24547e84287a27e09e63598dec84ef44fc7e84255a27e3f72129c4c71302465a11ec27b0cda051c0268204846344fc81741f38cbe07ca102d13f1d0907d6058859a828f19b40a341f392de2dda0a3d13f028d05f624484b503e5055600881be828f051c0aa827b02fa064415e842f14b5064600a848923a6117c32f81c70819055613d815482fb169c011891482bb13841024155809227aa0a6c0c3149d051e08b913f009a09ec75e413d8cd642fa08bc5b9004610da086c02d0459009e26a8026820b0b5c03240ed8cd23bca074c6691acd019e3729150805f118c1464027803a009c0338071005e3f342dd83eb1f5a051c7e180e91f921d844378eed0032013c73690f91e9a15348ba886b01da482a074c65f0616012c6f38015092e093c3fe82830d6a17ec1b5402f80e2009c017838d1f8d01c60138fad1f8200740338fcd00e216ec03680e91f86145c69384db08c611b47e4813d1bce1b4c3c5828d0e6e1ab411782551dda1dbc301898900220412074c06d1f9a16ec1f685171a4e136c231846d1f92) (ReplayFast.packedGroup 6 0xfac32f911b0cd60d1485c803300d23b22264c67d0e4908e6336823889871da47164493809638aa1cfc17f03520e7a223c66b0cda430a214c2e3018a130a15fc48f02aa046421481c384ea05d615f866300321c2c0cd84cd02ea111c0e1448f80660552214c66d2061046608c8429091e124a261c951059112560258e288927070434886670a061db40c084930226064c24a84070cda0eac25c832d8ec2079c56881eb164e0cb41d9920a81eb087422580f4892b064c336887a8927064c33690bb00a23fc20e0c6670a06006417181e5047e031442e825d06b205fc1bb81c10585124633586ee88df19ac55340a18cce0874050442982aa00641f5842908ab43e4527442983260a1c0c9846f0cda00640c9815507d643e432f84550b763d8c17e920b22360d8480b8ab505fe10a217ec1e70cd60bf4819446f8cda40b222ac66d2069046608c84550dd22d3a22ac0c512690466042815508aa013c0c9811908de123c186446f810a055434886670a06060400c84a102f2123c00e85bf06da11bc11f817f0f0e1b1c36084e3099e096c26b89c30d0214542f381e282330464247859488df199c4184455809e1154336846e891f0604333850302f20bc41e8847f0402130c363446fa1760bc4244846e88ab06043338019011a14bc29884548903199c25044558a0605e425b883104021b1a224c66b0cda4312105c07b0891048e03d8122838f1b84105417192b205c20bec17d038d01c60e5807081f30fc407c43af80120eba1d6c07b0efd0e861d68bd484631354807420588a202920c0c21b0301047e03d811e80c718ac2ab85a900c505560aa84d51cfe19b40aa921d040a3a1a0aac45502aa013c81b84f70461055626a8155174d0afe33182be82ab055402f806882ab013c0aa436789e2446a05dcad701750afe24985311385055627b81550cd60afc1d09035205a408480b903307de01b428b911b0dc209ac7d989f111010afe33583eb057e44fc80c81ff20750afe1f59017206607fe32f911a82ab07fc33584f702aa40b481e9023207601b41f68367132222cc0238dfd0d8a2c8481c83c31e0d055689f82a709ee115481a90210a2e0afc7b18f31014e40c4285876102aa14e41778975160507fe33584f7090240b481d81ff0506123a0ffc9990cbe0a9c052850b091e00540468bcf092a1244282911f099212dc0ff859f05de132a240d13f09ee064479841f783ee13fa23ac0511f5907de26186d30cba0ffc09385a10e9a120423a81f689ff11842c6821488ff006423f84850aea1d940d0440587e21b7c32d84050b12192423f8408880b1494202840889f31004305847f09de099c0fe445580f6115427bc66d09aa2e9a278c165046d13a6385819b098634743c440598da619543fe824f0d8a016217ec66d05f91366633802689a701347f744d1809239c2265cd75207a3d9481c8f0702721d8416989ac897b130c27744b58a9a470a24bc04d008e37aa141c015092e1e2c1414447888e20ba257ce3522aa38da1d8c3b10a6505ce369817289570b4415144a59cc2002c758449d87e246aa24cce77009236e2045cbe50115123e0238dfc88fb013c85d4479a18201b4851447386d201b479442a98552438a237c0471c5d0556061815488db4554843446b88c6161c379446988da427a233cea700da3a820e3c02323a612240e3845e88cb3af40368eae88af011c0268dec88ab01347d94453808e1402224d0a5064e41f21f4c3e91f15110e028909a887b012401344398162002401e441b8836466a122c2450d11105628d841488630fc43d8442b848208a212bd22704ae08b41e7837e8843005424b8553049e45fc23c807c8817196400340af87de02ba0d9c9610366027a1f1c4870f290f4e27083d2878f145488243c38a36174a0aec00102b9029e05387fc848705e412140bf89021022053c3c7091e45fc053824f017e22421d8c2670a4e1622038c3b100e2012c027802b143211046de43b18cd601c426a843b0bd228d400a88e080e30ec40f3845100a201c21d8c3b109aa0c9c1e1803311c10f0e03d811f07da2c847b8804f0066390a1d8c4d50066013c749432780f6035c027832681af0f0c1d88451054e029403d8033009e35140fd84ab1332035c73143c3876200cc22882a7014a01ec1f6804f1a8a3acc08f866b1d9e0b4417b852b089e398c3f9828f107e2c842128bc31c990ec603d803309aa11ba045c6d301160a321b2c04f009636c2193c0331d110396203822c814b02940728026863b012c6fc42f7809e0c72052c70500a2029483d83b100da0c9a052c0510762102c05282f707c60fb48aa83650ae6002c42d8fa285ef014421080a507da01ec08f81a30cd627e2052c42108160ec402882f707da455485483c305fe1a3405242f780a20bdc210c42100a20fb403d811f03462cbc3d4442395c60ab21f1c0e500a201ec32683e28843014459790548817008c1f681a307c300cc0af43c38c9a3e321d8c05100f600cc38d43af8be617dc2e4407b806601ea07bc05101ed02ce25280b3075d0ba6024801c84bb004c4cb423d818e24d210ac70b07861afa0c1c2d3042903e6063910a817743bc0d783bd0e4d01ee89f80f900f602ec1d88ec8817701ec07c823d0ffe0ba203dc23d0176006c03d83e08177060c12e823d01ca198407c84130846))) (q (ReplayFast.packedGroup 6 0x420485c82d30116426c05183fd10821f04875801c8147118c23b90b704920a32045c1e321020b4c28d83eb003634a485d80d9216e1d84023831317d63aea017c1ef000619b471890b50066011c76240038952000c0198003009600bc1f6866b1a520302017c1e30006022c0518519005e0b4c05c80f704920cb207bc033009e36ea05cc51900a2136c6fb402f80660d92001c08b01461464036800b03de0fcc29c866d03c6079c017804b1c260b841698d290cc206d400181a6805f14640178811131900be71784db0b7638ac6938249005d028e0f780a300660bda051c66d0929022e254808b01ee092433281e30016006c26f8cb905da0e74032408b8116146c33581ef03c6002c08c82130a72127c10083ed040a19840ef8d290476364c01980b91d6e028c11f847112d108063368e1d04ba08044858d28842705841f5866722aa07ce0f3821282330464169808b0a3619b40f7800b03e614e424f822704b6012c710425b83c60814169851b128638946ca80330cc2077c2388eb90172028c4b44227a146250c84f41f382c219b424982d30a3619b44a1804b1c5d04660f182f30cda05840f9408b8cda19ac0f7825b044e199412481190116427208cc2490cca046426f42278cd619b412d82272156058485e425b86b242741f6825a86b30fac333915502c242fa113c1e30cda089c24f8e1f213a42bc2388205006619840ef87611b1e3acc05c80a30a1625b2113c1610cda089a196c22b06c20c4c156875f10362e1c67542f380963842135c00d01b107be0f181cb00f619ac33682f305a607bc196848106b21284135914118be0d84613432d865a07be03d83f103de08e21acc07b013e0972196c66103ce012c17dc07b07e21d9c17042f38cc203e2172c65509410b763b0827185a6148418941a7a2aa069c36e878111f20d84296842309fa109a11fd155216108ee8aa8e22840311c423441f386f6078e0f1913f0cc212843b4866d0cd6130c0248fee83c7002c009815f0016004c330810f0cda19ac0f382750066482c1148377047e05fc0f1800322360802009c013048e043c25083410452079411d81f284db192422283be84bb19ac33690a0843719ac336845a83c7198416e821b03c508f60258dcc82a3146c0a88bf88427012c170420185c2012c85c41f385ba05fa0dfc5210df106f68aa8fee835301b40c54171898205c40df4143898e085208ac0c7076103e603d83f10ece421a005c0f90015027e1f881ee811f01ec0f08f988017023c316800a811f002c062808e8017198433680190402002c08a8271013e050c7ee84a9241638741db81bd00a20ba20a1c00b04020454138809f0cda084c7f584a91105002e10080330016005c10080d90a0619b40f980192146427c0c084a904a609d443a81a907561db4196400b802e080406c866d0286002c2548253044f38a402590b4840312841008452842701b42da800a8403006410084a904790806492800a8183013c109409f8b6a029426080c1013d06a628180c304da06a20a1c3ad228d023e330801705c60794281826d011e050a0f2c66104b9002e0f981e50cd619b484386610302128428182271fde002c7cc804d1d82482c0d483b30401050e0a185fc835309fc11f81a884db005c172835903c506a6203817f03520bea0f5c1eb12050796330850300da005c136825d03c6079414d835902fe05e43c3822d07661b0433f840b0e4109b628181f3002e0b3417284a102f219b406c822d06c20bcc25c826d06f742040258e1285e719b41798277210a42242df851716450bce156881d0b01057e0af82f300390bee04f809709ca18d2113c17906fe05fc11f822685f31dbc3574281809a00720a1c1430fad07ce14081f305f219841f7866d0cd644fc23642f98cc219b433581f305f60fb48aa908f00a20be217dcf0921010be68aa8fd88503198414042e7a27e41ea140c017018a237a12dcd292159094689f90a4847b125c2688db2843319ac89f90a6822b140c08a821902fd0806281811504320e7a0f9c6610a06060415381df05f506e60238e2c834f1e0436e8d0103720792075c1810cc2005c13e826904a20b9a00cc0eb0032069c03383eb0cbe17a48aa82fc834f064c07581f30cce060428181df040205fc0d3837b047a05e4140423d86f61e0c13986c103821b5426786370c36345210bc0471d810806281818103be101c17c40a1814203d20f9c6e5085107060bc86c6834f199c281818105e2121c24283d1080208fc10085cf0ee23452089c66b0cda0ea2075c23d0226070408980eb0cce140c0c081df02fe101c00c85e907d643e49058b4f106208041d986c70dd21b04266882f053e132208cc6d3163103ae08986670a0606040e081df02fe046400c84a9169e05e437480eb0f0e066c36086c70daa133c12d862109ae1a0433e81e30e4a069c11641df847e085c0ef411982260bc42448019097e072c08c81f30cda38ac0238ebe88a7114c24c411387d6006408984550226064489f866d08fe12de02380491ce511fe4f58dec8803006432f847f08010ea60278ec0857f1c2c313819a82272d3c15f84cb0dd203ac1a2866d0996420485d82d102263e4c29587c91b2e204c2258b6f1112145437b86f90e521d840eb90b681d70064046852f0a6212dc88f856f0e1e0ea407544cb8cda) (q (ReplayFast.packedGroup 6 0x2f41f883eb07da0fbc1e6812104920d541a582df044a06bc29c83ab0cda12e447588e71206244c08583e882430f7405e83ef004e0fc4002865907da002416382c906220d3c1a682fb007a055411283ab024204b40e6866d0e95073647d88ef039a23ca096c3f107da1242090c3ed044a0fc4002824f053a03f424883eb07da09741f883eb0a720fbc1d583ed0cda12e428b8912821b001432c810d025a0c3c12482c6821b001432c812105960b2418d810d04550486004837706e205fc05a8241010608a40a488d6817b0fbc01384d5017a035602680ae817b02f417b83cf043e0ac409083dd079e02c40028009047e073c14a83d92372052404b884b0c52184c06a8102843f02f417b80050cb20b1c10f83d708720904058800914b203bc0414121887209a4058812112fd0bde002865905ee0b1c17dc2fb060f0d3c1a6843885f70ecc004861102fe0e4c52c42f781620e441248763060e05fa124c35506a610e205ec3ef004e01441f78027000a196416482cb09aa0fb412480bd03ed092626a834b009a02bc0588249049b0eec1de80968493098c4bf4243870e448a057c98704863a4c05782f684870a5c6d780491cd902be121824d1d3202bc74d86e10a2e01b41f983ef223644cc12481551b5e1f2c3b089151d3d0bde74882fb05ee055217dc661094205a217bc24d085e3a62121ce9d227e090a179cda9009639820ddc2f70376093403d82f30cda39ca179c6e7169e0bdc0dd824d000601ec1f8866d1d5e446c03a82f285ef1354126807b08dd0bce0248db4849b01ec74a824d11890ace8cd8154849b093404f8154849b0e3474981cb0dbe05a42068e9700ea10d2121c6691d290896001806702a9082670080471d2105860b0837e840f089422e86a70d8507f62e781fc83ef41b40d9c66920bd043e103810f0412148a099c0a5211104b61e680c9061e052c0988caf025901160d9844d026608b463b8044836713a4099822103ed04ce139865d04860934006822a81f7156c1878132801f003c30584ef020d03960268ff0813743f43df91e10a322914159404583360ee4121822107fe1cc40224077823209d407d84c7011606cc04d895500ee02fc187894680ef0bcc03b824d01c90bce11483c904550afe011800524160b0432d4235a0c608d470241ff9f8e013474c405f8006017a0cfc3750de1050e18b803081ff14e42bd880d0a96244206dc14f01fe0a7401e408d8cba078407d85cb0285015e0aa80332061011615f819e80531c141f9843b0642006401482f7065a266417981ff1e4e1944295402980521c1489f8da30e0a00ac0258ac31a6d00a6196899908760c840fd8029008a0712014c07b0e0a0fcc21d832105f636947d482db03f604e48db87ed0fe61eb43df802913c2036c28a8057011a005471d432da27e224c89f81ee8643000c51a815483ff0fb40ff42fb9e92006485742f79b2a00646ac42f39dd200647c842f18006408403390a285db19a4827427b8346365a132cf73227e3dd47b9804f0066396212fcf4d149e096e0268e58849301d4749423f87ae0a6c041423d80f60c9c834423b8ffa093c1b0868f21c61d7c1c2881a844f0f0c46e88b4842f0db42df82a884270db415441c781ba414a0b4c169030f2bec736416980920e3a0b2c66d0dc2019c0018027169e426c0b290b5097201b40248e27005a3ccc28c91e123fa2dac433842508c61fac0268ebb14e2061c1178b731b2d059633686e1169e426c03390bb0006009c1f880cd03c23d843b080491c4e0d9c11b8f3306221cc44db82cb0e4222bc1b0877502d100b63838165038e08ac116916b04e600b208ac6e10ed2008c44083710682059408a84b30a0d079e5388275098e079a100c45103df000c1a241e78e160dac36141e382aa01ec220902483bf008c066821a837b000c01341b5872a29620b0c27d060d041600182fc81ef008c0f040b383c2008c2024095a2521b54144400d84ca0412005c0fb098e10c48cb85cb0b8a02ca001c00d227e12a400680030016025407b81611e7e2b0421641618cc210b40258dd2812b002c0068003012a03dc0da8dcf008e05820dac6610cd6012c0058003001a0fb46e58dd50d6e013c8aa80330b76394a0b0c0331c9503de0b0800c812b002c006807b000637440258f3c801b19842508661001a13cc005800303c619b478e80f7036a06f42398094837b06d40d3800c836b000c005866d1b9a03dc0058003008e094c72441a789e6028610e825f089602841ab899c81ef002c001866d047a3cca006c00b00060c84005800303c21c5a001c00d0006028e25080230a790036001913f0006028c336800d09e6000c07b84b7023309ec8cb80fb098e17cc2eb861f105903de0f18003001a19b408c80f707de079c0d340f79c2603dc83c411980060034330866d0cd60fbc0f382f107a2118c1178119036a01247f681bd1fe20f0c3b088ad115d06d61f781a785c234a471781991bd9046633681e31c2601247e840f7808e16dc4ad400d8cda003405cc0b91c5103061ed81be817301247f5400d8cda19ac00181e70cc2027c17d800d042d006e0068661003613e2051c66107de196c36983f8801b094c006802e8117172c0fe402f8862293a001c4a9000619b4335802f01160ba433081e307da12bc70a81990039022e28d81e31c4e) (ReplayFast.packedGroup 6 0x10941fe8463016e1974146812703ae1b4c11781f90e521ab43af8672816f148416d83fd016e0ab41b083fb07e641ac4278669082e41b43039069007207c483740b78a42204c3f5888903a607540df86f703f21a6439483ff20d502d680680998952007a04bc03301a901e602480788123038c836819303650226071906c8107417c040c0c50cd200b48364079800e381a037c047015d01ae46e900c80bb00cc02a40318dc200c202ac281015d0106063806d20d100f61f98691109e1cd428a851720d201ec01e905f0cd241b436f89bd0a22143c30c80070a3e176201cc04105b640343308038808300d482a8521007a1d84348807b20be06fc459883f056a0ff46bf8007109d00f63b0803520aa0334063801d20923c4c1b68270807301ec82f866903c241b201ac035071a41b201ac07b036500c6334906c803f0ba4703400d9c0e011c01980ae800f00240038657094200d41ea83cd0082003404183f109aa00141f7802707560ae41bf920b045a00e40a588e70062007c1a588fa807302bc4c281af0f39007e006804107de0fc426a82b9075600d41ea83cd01060dfc4838381059a0fac3fe8339000a002402a801f026e00e447480fd01a6162c0ff8f0f1e363c4c26d8f1680730f5413f83cd06fe0fbc1f884d505720eac0c783a3007a24641ad86ed122d00d638383f109aa003402083ef05720eac013800900aa007c02e824b18ee020411582d702aa0e541c8891900f223a447d81cd0bde00e401a890911ce163c1a1824280bb05fc0bc822d01de01ac1dc88eb03821b04271884709aa00141f683ef015e133c0ca8621026a2612020c00d09aa010405783ef00d10106006805d0082025c0378221087101be1f884d507d60fb40a780fe808301740a5804080bb043421582228083020c21c804107be088c18b806e801b020c02e800d0112482c383819f05f6052c0378040811309d405887ab21b102061ea810d18ed01f6538920b04960582037c4390c2619643c086830e41010605884d5000a10e4309806f236a04c4020824d065d01be0d5812f01310036006806f07da044a037c3ed07de08e2035cc77045a0edc0bf4041800a052c1a68130801b020c00683cb079a0bac006877700ba0034194822502aa020c1f8800507de01040358027075601bc04083b5076e01f409a80b70ac102061f6822d078202f2037c3cb044a093c3b683eb07e214e40aa83ed07de009c1d5860500de01f41e083b5017901f61f7822507e20eac040406b80ba0034194808300820554035807d0bee09cc040c22d076e02ec47d88e311ea23ac0448a1e80fb0f2c0c6404187e200141f586590012052408180fd0a92260a006c05d001a0104040807d18ee05fa040c04100ba020c048817f073202041774091801a0174041800902961cc41a987970da608a40aa83530086109416683f1000a0fac1f683ef045e08b41b0809101b61454349866d21360bc484e85bb21fe41e2048c22507e20fac1f683ef003e0244336813321063c74840907904c24212048c2cd02aa02440f488be80fb0c5c0a5807c81230d4c2bf88f1028a2392040c149010600141f5865707de00241ea8185073a04ec03c8081016e17e4032849a80fb1cc41af4041816a0f5c006822507d6195c1f7800900820a6c150807d00f2180458586af0602126a020c009001a02d40208241012102f62cc816e81230fac1f782a500fa01e427686010db6126a006c22507d6195c1f78009001a0f5c05a8293052a0a64020807d00f2180427382f909350036048822502aa0fc400283ed0cae0fbc004817f04960aec1d58395072e0e4403c80bb11f607344748919006a003447387a30cda034c25840bb844a02f2048c05d000a052c0a1405d81061964004805d079a0f5404880970e62042c1a680bb0e3e048435c8796824308940ee40bb80ba00240418091012e042c1a7834d008600f405b8731069608941ea866d0175042e1f6873107e21964391866f0f4e0b540a9841c81770fb40aa83f1000a0fbc3d3859d017603f425c818f039902ee1f883eb07da207c3b789a30dd623fa04bc3f10cb20fb404b83070e4619bc2bb829f02b5025e1ad835d0871024633583ed0d360fc426a808306660fb42bd805d0cda421c81982ff120202ec1108249087223dc0a7832280bb020c1f884d507da017419980910cd6025c377808307e20fb41f7866d210e431485c82ff0b760eac48140bb87da0fc404b86ef07da0fbc2a68ec1009e42e204bc3ed0d3502461128091021a25fa048c22501620fc432c83ef04fa06b43c180970a8e1d741d785d480bb042c048822500b902461f8865907da02c44bf8097049a0f140b3405d8106042c02e865901760fb41f783f107561bec077822d18ee0dfc1dc87210e4e165c2bb86210c9623d447589031236243c17f809080bb0fbc1f883ab004e017447a80ef03d5042e041810b021b0024203824b036a08aa085c3ef004e0fc41f583ef009a014463384a51d4902f61f883ed07de192a041c0bd021a042c0418121016209343da80050cb2098c1e482c882430fbc013866d1a320fb41f8822507de12e41d581af11d604841f683ef04023e4a090c3ed07de06541008eba81df08b463b822907660b12041c10b0cb2001416584ad058e00241bb817f016a09040418079045203bc46b410b821a)))) (q (q (ReplayFast.packedGroup 6 0x3cc06480fb023e06a207dc08f1ea103ce26a808f169601b426a80230cda03fa064c08f007a3dfc03680c909aa03ca047c09d007a023c27980cf01a200641a484d5011e00f427980cf003210fa047c08f004603ec26a80ff9eee07842f640fb8cda023a079c66d1edd03361798047009e3782047c4d504ca023c01e8019019d023e011866b011d027626a809d019a19ac13240cd89aa19a404ed13f133e027426a825e813b02740018001019a05540b8866d1ec5033604e801900be00f4011866d227e3e0476f8f9b03c205cc7ca82271f2d027601e8023000a027426a80cd00da0324132811f1f2a19ac3b38f98819b027489f8f8a81933e1403d8f80818b0004017409d8cd219b404e84d500463ddc0f08f7a813b01b426a8b4a807b03ec01e80c9019a008c002911b018a027424540c581e603ec033803d01920014011911b0989027607d803d01920014011911b018a0de40028023223603ec01e82a7013a19ac5f3409d81e60274160822b045e16fc03940fb807a135406482a70b5e0afc12d40f389aa03cc00182a7007a03ec60c80510b5d03ee064803d09aa03cc001825e81d304640aa403d81d203ec01e80cd004644fc10d40e989aa00f406680fb01d205f482b80a720e204a483080230cd21da483940e9807a033426a8e09009203a207ec0471c1103ee074803d019a0afc63340e9807a13540668fc70006009c01e913f019a13540ef8fc6813b008c002865a807b01b404e803d0046001488d866b04ba3f940288218807b027403684d51f82034c01e409d813a03a407d403d80a200f207dc4d5057e0352079c2bf02a903a6074809d0046001488d82bf00a219ac41240ed939e0a0a074c17d013a13540118005223644fc02482e0813b027415380010bd203a45c78fef17f200846b780f3034903a601180052235027607480c5019a008c000844b16de028413683bf004e051c2cd8119013903a6076800101f617a407440ed818a00042f480ec81f7153c28d84dd170a0c1443380210f76278416d80010bd23f0c0878fb281df00d406fc4f30232035206dd13f0019034e069905b0ed2198401186e111020dc42078253000e079a069c669032d005e00b84bf0136003205ec78b123e075c093835b125102ee05e80bb20c102f60e4828281773f0c27983d30069015602a8e04816f412c0369044816b078c81740ad8a2e0f6c665409b80a23f0a04ac0511e9d02462408080811329c405740838396412c89f823c81030124704407980321384006406f87c605ca035d15520c901860288b1680bb091c53840558096003201ac0510019004e01a801280a7155c1b883770c561b9c06483ef0346264c383825304ce05fc09588ed01f500d617181e480630464037401f808e094c057401587e619a400a913f0cd241848338173169e08d4373904705a207543f8881905463f0a00ac1e3201500360069069006200d482a400d80a600c482a82e91c0e005400e800d1e2617a400f81f680a700c45a79054807b02d401e905f006241543348088807b00c482a80911e26197c21d8b630a7e00f428d81c5170a07e443389c90d1500f604882db1e2500c602e803d20bd003600690490dca00c2006c659001a3dd40248a3d1c0d00c683780910062415482f848d084a28d406a401f8dc21b74824819920dd0036029801f001a417a029d055003e015482f401f803e415401ec03d0169007e00f841300c240340d9906d0dba01ac703806f0386482c029906a80d74034837828320d61d8410b801c803f0b9400f4061a0be1534789806120da0c0c46a40618dba41bc1698bf902a2219c4388d7f11120f0c835826b00d5003615e800c80ab003403d906900da2704006807b20d20b9480686551e260b6c02a90490dca41bc03088b3145e0164835406180f63b64834405585b614646608cbd04762cf446e906b16ca026a01ec03d045e29c402a403d807a4124030841300f2007201ec2d10079018643880831eea20e4834806120d60204789803901750206040801c810700f41668669074e41b2040c0810f5101e63fa80492336381c0418f1280c3018428b9069007a0b440c4904880c3018434982cd05a219a4824906d074e3dd416c818920d10186212865d0da6049c0eb81f90e5207443f987f1107e223423583fc807b07543f987f1107e2234334906d007a19740f090690a2e477c03086f6807b0754334906d0fde222c3f6884500f201040e5906b015a145428b90690dbe143c288853f0ab202dc1fa803d083241bc2538094816f41a4351869f0ec21b24837802722520a2425d80d4815b41ac0ea866920da1fc444688190fe643f434986f9082e1d7c3b0906f0dba1e0415b87570b520d8427a90e320d205ec82440799e26148416d80ad209202dc1fd842500f2466c3f887f5111a282c37b90690e52075c83589b70177258c83740799e2614840569049016e0ff423182db045e01e43f8888d037e1a64146906a80f33c4c29080ad209202dc1fd89d31afe0c9416d81d301761bdc459841721fa2e1483480cd00f2007205dc285068e080c40088c10cd21cb205bc52105b6210441e87f5111a074c0ea86f703f208bc39483ff20d626dc57b906e815b148416d80b7108220f43e087f5103a223433480df01c2074c0ea82ad05561bdc1c58285074a02b205bc52107f6) (q (ReplayFast.packedGroup 6 0x1be01e800b09e600ac0848ed50056002c26a800100b217a401c90670a9a015480a84f30212008c78d818101ea3614010919309f614542d4806f0571015601c84d5001613cc015810900aa1534041808709f63f3402682b9149e02ba043c87121b600c2041c05500620b443c7807d8056002c2a68059007213540118001232645d427d8515001a16a4037c4110eca01b625e846080ab000402c85e90072135400584f320ce01b40ae80bb00a901b626a800100b217a401c90631f8600c438a800a80b70a5c7064059801600e426a806d01de3f0201cc05b0072000c005806d00b201bc1454059807219b43358059102e2334018800b00da13cc1788fdd06da16fc026874508ca1dd455a909f0d7e131c221406fa1fa44fc0338003001601b42798875004e13ec028853f109a0134088405b807219b440d866b00b3000c005806d00b209540134059806200ac17f82af00060db43e4800b00da40a4043902a8083016c5a34031801601b4279803d006219b4020907905ce00cc0278466808300c401cc019007a002c2798038806300c426a800b09e600ac01e8001016e401c2f490470a9a01044af81c517f20b6c0fc886700421eec03e8d788083135401e800b09e602dc0248e0100a202aa018c4d5001613cc015803d004600140008003016e17a4823854d0cd2413c8aa9051014235e401091c317f2257a005c0590082002c03d803d063e03dc020400b8046010402c800300f6002c0f082fc801701643368059008201ec011800b03c21552005c08300620fcc02c802b059e019c17f804100f60004026852b11b619ac024806f045e023c04a8db5011a002a047c041018e01ec011822b03c202a4760408380560104063807b02123bcc02680511c92293c799405989aa010403d802300b23f0c040c1e110b101660208035018a0352020c08300820404047808300a2013402c90b5029a3af202cc66d0083135402c9057011e03446068051009a01040a680ae80b3023c26a80d1181a020426a809102fa00340118005011e020c26a865b046241840688c0d01620164334907120e607b48aa90748123135404780d101223032041c0b1011e034426a811f0106030c1188c0d0122415a061c00300324092041c0b1023e023c26a803d0106035c00c8250816300f404780d107420144026908b029a3a9a04cd02f00064182047c03d00731f9c0154031805600c404782cf013200e417f866d0556206c3df866b0a560e6c0fc807d00df01ec01180050ece366a01cc1cb007201bc0588026807301ec0158023018613540f0906320ca0c0c46d910f046a419c04d817d0071030e01184d50cd202c40f08fca8163135403d802303c2012402882e1015705f4006409980f6008c04c825909aa078406e409980560bfc03d866d1fba013446d89331d5d023e018803d011e01ec01e802309aa078418f9046811f008c26a866d03c20bb203ec00108962dbc1be8042806300ac01e887e8057023c065803100560264001807d07ce040c84e832704a101f604c802b0062023c06180cb007a01f4790866d06d101f604c80030062023c065803d00fa406c08f828680fb00c4058807d0206067489f803100a205da03ec2cf023e02c404c806700fa00c404780cb020602ac86040b1813200f4058407d813200ac018808f019600f403e8fe10163048c33681a880fb0264001802b0062023c065803d00fa040c84e913f041501f604c8031007a0eb4064803d075a0264018808f0196084401e83ad0132000c0158031011e032c081902f00ce11e41b6811b009207ec0268e291b323af4058807c820719b404cc02b0062135404780cb007a323405b8fc7013208c416780ff82c60352055c30b06da206c45b81250235026626a808f019600c47e380ab009a01440578253013102ae10e808f019600c426a8fc70046472c040402b89aa023c06580ab006200ac079c11903fd00ae015803101e6023c0658031005602ac0be866d110503ce336818a815700ac018808f019602ac0798003050d03ce055803109aa023c0658fc7012208c2055c4d50396009c01a81cb004e014405540c98cda083a055c031011e032c015830c812f422c1678f3c806300c400085e9012d0276001848e812f025c018808f227e01b401e80c30006009c0ac803d014a01b4001848f00ce01447958d8d215207ec2a1409789aa01b47e080970063135401880ef0cda0272018c09d0cda13540798fcb09aa00c4006808f000201b47e080c91f5a03647e485af01863bb401180050a360b4c4a180aa81e719a404e403189aa023c0368fc101923eb401184a11bce032c01840c989aa023c06581cb004e04640be8186813b01b426a808f019600f404e8fdd1f861e347e880031f66019c7f880c902ba089c7f640c989aa06f47e1409d80da135404780c3019600f404e907908e6414c0cc82f0813b13540648003013a0f42064c0c909aa03cc07dc17d0e8503ce04780cb019203a4026803d011e032c06480f302323a8a079c08f01960324079805f02323b0a079c08f0196032406180f302323922079c023059e21e428a9105009204646da40c989aa023c06180c9009a0144816800d0a6a3aec7998067059e42ec15188130fd624cc0ea40c989aa000c01a409d848e1d0a047c0c9011e027407980fb1f1a047c7c940fb80a2) (ReplayFast.packedGroup 6 0x14336866b00f6078419f8ec0801f013c00b8013000a0054336866b00f6003c7cc908700a606e2007c005002a19b403d800f009a3d4a007c0850026005c30b804d001d004e03d80130dbe007a009c07b0026007e002866d0cd6134a009c017000a0054336807b08ae01340378f530026156c397893a802f00540028085044a000c015866d00f60fc411c8f9321761b7c30b89bd0cb6420428a8f61008e1d841688e270df201941b988b4802b013400a81bd000900560028085044a000c015866d0cd601ec00a800f0dce155c31580e5086a3fbc1b085a90cbe076408a8fdd1fda01f47794015800a0bfc009c005010a0894001802b0cda19ac03d8ff11fde07640228fed0b521d8446491ef0551003e002866d04ed0036002866d04720594840400589aa004c002800d001e018402e840c801f003c7d64013839600141a2800c801f00d4002c4d5005a022c0028669002602cc02d800f003d004e26a802d000a19a400a8117002e004c0699059208a416c04f8761008a40247e085a90425005602c802d002a1b9c21a86610036055403684d5022e005c0098fc91dda01e4031405989aa005401686e7086a198406a801b84a6001c03b4015805a0014334806d09aa045c00b8013002a3efc8268f0d209e027c803841b045e01340444015805a00542d480050cd201b426a8117002e004c00d8eed1e2e3c641b68761013e0aa477f401b805a001433484d5022e005c00982d300361d847e49077013e03fc808401b85a61484016800509aa045c00b8313037e0d841b688b50456482c04087f5045e19841594015800a19a403684d5005a045c00b80130c56117c022846320ee413c78c87610a420b4c060400580da13540168117002e01ec00990631e220014829801500b216a431582dd208d005626a802d022e005c03d83610aae411c1b68fc2800b00b408b807b000a13540599065052e006c00a405989aa01b4016807b1e22004c8318117002e2ad429088cf118e20fc44483fd136e0164254900a80fb2ad403cc1b7136d018e26a802d022e005c00980631f9101b603c825300da13540b4407987de0152037c08b08661022036c49d005901ae29c82ef0a162b2a016c00509aa03ca000c00100590196000827a80ab000486b4045800214ca021c001110100c600084a2804700045904013800a13540098119015e029c07e40138cba000421b807b086a1b7c02286d3011602fc05e821512f2143422c8382800b135489f84f3023200040098915002e008c002836100621d840578403014e05a2018c51722e616a42df845f00ca3f0c2318b35015a06c47a64005800a004e02184f302322e4c0574005800208ac117800500aa008c48a8881002e195437080130b021fd40e881d503f20b340188d19066a0d44032873f091901967e58669227e3f0a009c0010046220428b86e10caa08ac116822f000a01542c087cf0fea07440ea81f9059a00c418786bb04890016002806b1f860014035806500261d0a035c0650cc21da42798669023202bc0268fca80cb12a402184f30232082202cce0508ee418a021c4f3023205a4051804300ab13cc0744043885e008e01180df1f81008e14b84d509e604640b44021800224d200bc0210046005c70740238086008c057404384a6000418a403f8cba019201ec07b04a100e610c825c805f00bc08c40078002001a018c001058500ae0428154804701347e64021801a01447e6401780923f32005c00114310016019840d01b500060118005002e455400080590bd200e426a800b1f86008407d800c804300e400080590bd2002c26a809a8017002c2798039000201642f484d5005604242a58023006200848c984fb0a2a16a420887650cd23f2c41a806d001900c601c84d5067a002c01584f3021200f4067803100b22dbc29781070bf2112c00080e7007e13ac0d08055002e00e426a8fad03fa00d2018c059089600045b780e7008607e4005802b00621454035919310ce1fac1f2406b80aa01645b78515002e00042f4803909aa00c4005802b0046001480582d1141201aa02ac059034e002a00bc00100b217a401c84d5001613cc02a801700de402c0508d7c80df135401c806f00aa0164018800b09e600ac01e80230002153403c807d001a0574041810708962dbc0508485077e40440c182ef0ed6164c3b08b048107002c27980590072135403e800d02ba01e400b806f006200ac6a88d8117f203c41e1407d80f200ac005854d002e135401c806f0062013c8ba80af10ce222403e80831aa20f0c6c0408380aa016401c84d5001613cc015810908962dbc05081f5063901f602a80590072135400584f300fa0284450831c80fb005c02a803909aa000406c8d7280f3005c02a80590072135403c804f015e020c6b9807d01d605d2041c05500b200e426a800b09e6028423a407989aa00e402a8059001613cc006807900fa02840a6815480fb005c26a803900de00c4005802b1ac2360425a836d0b7e285c435401780de002c015807d0106135401c806f000201642f480310016008c0438f111f86005c1b685bf20c61d84028804922e600341e38e04810f135401c806f000201642f48031001613cc01581390a3610543df87bb1166219c1e1919920c60574006408380de015400080590bd200e426a800b0056402c03ec02100f9))) (q (ReplayFast.packedGroup 6 0x146c03390890b76250c4378073210a1d7c117803e801b0024002800301d20052005c009000a000c00780050026006400580e30e2d002e0128023001600841538013001a16ec0718025000a00842418446804b0014012801301c61122011c01301da198c00582a707d6003488d81f30009002e009800b01c6115c002803508dd00860048005027a002400983eb0cbe005c88d9082802700240098021216a3fac08c804d1d79008600489b300270014001801700260d1400640138012001400180130042017c0748035014e145c0118ff1000a19ac7f780090002004c053800500be005c0018029210a268c0354029801200040538005000603a41f786e122363bcc7f68043046e0d8439883110e420b6c3b087750059008e28b805f000211ec8d8804d10ce39242ef8ebe802700840118029000a005c70980251c5e000c0008dcd0a3237b42df804d236236d44358a71241609d4466836106e2252c0094029802e00a4025800c805300d425b4023801202e2010c00500060e2484d80350125005e26a8009002e006c0108001004600ac7998f350232174414b842f1e51008e0178023002e0b3c002806700360084014813f1fe100be59e80168053005c46e8b3d10e222d43df8023002e0b3c002866b0a360664671841501c21bdc37c85ad06121cec45d832b224e0102011c009002e0b3c015800500ce008400182a70036000486090b505de008c75e80471c52029c0c890bd0a1614e4516909c80470cfc00bc00900420014001801b020a0004011801720420fac8aa9035013200a481685bb1e0a055415389a30a362fac87f40298012001400180e8804700240028003003600040108f0502aa02640158949205900860028003091e0014001802300520c9c18c8005004600a400183270a2e0014011802f000600a419382a7040a1f6c168804f004100be014807100ce00040018327051e1094017836f00620fec41e804f10da466472940318052000c28b8326805f00a4038828f084a000c0188326805300e41538029227e0294000866b006e3d046d082cf005d00de01d8039054e00a489f80a500020a3c212803702ae355a01bc039005200c616785191db200dc40d8030807700e403382a7005244fc052803b007a0b3c0228d5d019a07ec227811b0fe20d8444687fd0a3a332a022c66b05fe0a4201ec0011aae0474770403ba1ca00a201cc2a7005244fc052866b000600046ba81551e0e40ec426836f00fe14fc7b287c705fe210a018c1e9046500be1fb844e805344fc00483f30cd6000c1538001206e43240528f3d012e36740fd852b14fe3e7417a828f006214e4177852100762a72011c009000a19ac00182a7003600040118327016a00f489f90c9014a025c4cc8d9d0a563e72011c0050056008c89f803900060a9c0008f2b014a363481182cf03f614ac53f8f8d05ea00c409b8832804710ec51a80050046011c89f82250052000c0aa87050cd600040178045023a355c6998421044e367a022c0cd1dc210841138f9e805f266415e8e34804710ec002866b0046266489f8857083d008e002800302aa000401182cf0e0a44fc00181551cc214ac6a14023a27e392a010c0011c7a14ac69c401b8cda0012000c4d500020fb40118001006644fc0af4011813a0012000c009000a000c3368001001f055408c89da8003003c11780050cda00045388045001e08bc538800500ce004433680210036428c761842f08f9006e007822f14e20044002802f00360122017c5bb005e47b4137402f8cda0084017401b801e08bc53880050cda008400d8092809319b400180691d75006e2178010801f0014008866d0002008400d9079001e19b4010909b067e00be0278eae801f0bc483c800f1d5e011c70e80a704aa1c5484f401b800a019c008866d0002006c844802f2102003c022cea3009a3f42017c5bb131a349c35b8e1308c605b4842401b802210bc00280670cda000c1a290bb06560db401340118012001433680012106026403390c11fd60db419b80090cda420c00d8e2900ce00443838a7104fe001c0b5401b801200bc1178a71003500be00480672182000c3e281d50fe220642558fea8037011c75e4001800a006c0178000804b0094112402f800610f2000c01b005e19b40018001068a389a017c0090036008401780050cda19ac0828239217e019c86285bb00960b8469386b708c605b4223402f84ba071a00dc02f000a000c336866b0036076a017c0050cda000c017801b000209e2017c049005e00d60048118805f19b401780011b6900be336800108ad00b610686f8802f198432f90208027066c1b586c0801f001402f800314e2482c13a84c704a60e4c10390d904ad0036002866d000600348164009800a19b40078013006a482c538839307e200b432d800300f6005c0158067001a006c017833104a6002412b403580f606ec751402d80260014336866b0caa1b9c07c402b88a2007e0f78004802f004c002866d000601ec0aa901700360052009c0050cda19ac001807b054e004c0aa903324161b7c0ec8361169e015c810801713463c14156852110360c4c41f8761187240d408b902c802f0014336800307e201ec009815500aa094c00ac1ef2059004e0028067001e19b4001807b05a2004c32f865d02c63b0c7578ebf00ea0cec6da4013801e) (q (ReplayFast.packedGroup 2 0x6c019800a800300340028003004e003c026800503f60024006801b0016000c0138051000200cc0a08e4a8013006c005913f0012001400d800b000600cc26c400f80360044005400da27e006c005c017000a004c00c800b0006268c0069081006a3a8c02382971c2500360068021000a004c00c800b1e3a) (ReplayFast.packedGroup 1 0x20034001801b0016007c00383e10039000e0028003001200341a2800d000a000c1b180268013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40112 : (runProg 6 (evenMask 217) (s40112,get4 s40112 0) p40112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h58 h67 h77 h85 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u58 Z2946 58)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40112 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R Z7481 u77 77),(R u65 Z21 65)⟩,⟨(R Z1013 u52 52),Z5127,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1750,Z6130,Z1750,Z1750⟩,⟨(R u112 Z2389 112),Z6960,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3738,Z7697,(R Z298 u69 69)⟩,⟨(R u32 Z1209 32),Z5288,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1953,(R Z6314 u77 77),Z1953,Z1953⟩,⟨(R u116 Z2673 116),Z7084,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z508,Z4492,Z508,Z508⟩,⟨Z1375,Z5635,Z1375,Z1375⟩,⟨Z2116,Z6576,Z2116,Z2116⟩,⟨(R u51 Z3007 51),Z7204,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z695,Z4915,Z695,Z695⟩,⟨(R u32 Z1520 32),Z5870,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨(R u119 Z3248 119),Z7344,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z158,Z3575,Z7522,Z158⟩,⟨(R u116 Z1035 116),Z5160,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6166,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6996,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z353,Z3827,Z7739,Z353⟩,⟨(R u96 Z1245 96),Z5350,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1974,Z6366,Z1974,Z1974⟩,⟨(R Z2758 u53 53),Z7118,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z544,Z4733,Z544,Z544⟩,⟨Z1401,Z5692,Z1401,Z1401⟩,⟨(R u58 Z2156 58),Z6652,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R Z3047 u115 115),Z7241,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z742,Z4950,Z742,Z742⟩,⟨(R u96 Z1560 96),(R Z5970 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6861,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3641,Z7550,(R Z190 u67 67)⟩,⟨(R u85 Z1124 85),Z5224,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1852 116),Z6206,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2477 112),Z7039,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z405,Z3862,Z7781,Z405⟩,⟨Z1299,Z5489,Z1299,Z1299⟩,⟨Z2016,Z6419,Z2016,Z2016⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7143,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z574,Z4774,Z574,Z574⟩,⟨(R u32 Z1420 32),Z5745,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2191,Z6738,Z2191,Z2191⟩,⟨(R (R Z3127 u53 53) u57 57),Z7270,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5054,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z6026,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2315,Z6901,Z2315,Z2315⟩,⟨Z3420,(R Z7413 u77 77),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z261,Z3679,Z7598,Z261⟩,⟨(R u85 Z1175 85),Z5252,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6262,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7060,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3886,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1339,Z5596,Z1339,Z1339⟩,⟨(R u112 Z2061 112),Z6526,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2934 113),Z7180,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z621,Z4850,Z621,Z621⟩,⟨Z1466,Z5816,Z1466,Z1466⟩,⟨Z2225,(R Z6780 u77 77),Z2225,Z2225⟩,⟨(R u58 Z3163 58),Z7309,(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨(R Z932 u81 81),Z5072,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1654 96),Z6064,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),Z6924,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R Z7446 u77 77),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3531,Z7491,(R u65 Z62 65)⟩,⟨Z1017,Z5137,Z1017,Z1017⟩,⟨Z1759,Z6137,Z1759,Z1759⟩,⟨(R u48 Z2402 48),Z6964,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z308,Z3759,Z7704,Z308⟩,⟨(R u32 Z1216 32),Z5303,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1957,(R Z6322 u77 77),Z1957,Z1957⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7088,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨Z1383,Z5649,Z1383,Z1383⟩,⟨Z2125,Z6604,Z2125,Z2125⟩,⟨(R u51 Z3017 51),Z7208,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z716,Z4924,Z716,Z716⟩,⟨(R u32 Z1532 32),Z5926,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6831,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,Z7351,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3614,Z7529,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5173,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1820,(R Z6174 u77 77),Z1820,Z1820⟩,⟨(R u112 Z2436 112),Z7002,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z375,Z3831,Z7747,Z375⟩,⟨(R (R Z1275 u9 9) u17 17),Z5368,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1978,Z6382,Z1978,Z1978⟩,⟨Z2779,Z7123,Z2779,Z2779⟩⟩,⟨⟨Z554,Z4741,Z554,Z554⟩,⟨Z1405,Z5701,Z1405,Z1405⟩,⟨Z2167,Z6712,Z2167,Z2167⟩,⟨Z3052,Z7248,Z3052,Z3052⟩⟩,⟨⟨Z767,Z4984,Z767,Z767⟩,⟨(R u32 Z1575 32),Z5986,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3339,Z7382,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3654,Z7580,(R u5 (R u1 Z199 1) 5)⟩,⟨(R u85 Z1128 85),Z5232,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1859,Z6232,Z1859,Z1859⟩,⟨(R u112 Z2481 112),Z7044,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7801,(R u65 Z446 65)⟩,⟨(R Z1305 u81 81),Z5511,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u119 Z2020 119),Z6442,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,Z7150,Z2840,Z2840⟩⟩,⟨⟨Z593,Z4780,Z593,Z593⟩,⟨(R u32 Z1432 32),Z5788,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2202,Z6746,Z2202,Z2202⟩,⟨Z3138,Z7277,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5059,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z6034,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,Z6906,Z2329,Z2329⟩,⟨Z3432,(R Z7418 u77 77),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z285,Z3699,Z7605,Z285⟩,⟨(R u119 Z1184 119),Z5256,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1929,Z6276,Z1929,Z1929⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7067,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z491,Z4172,Z491,Z491⟩,⟨Z1354,Z5606,Z1354,Z1354⟩,⟨(R u112 Z2070 112),Z6542,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2942 u122 122),Z7187,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z628,Z4869,Z628,Z628⟩,⟨Z1479,Z5843,Z1479,Z1479⟩,⟨Z2229,(R Z6785 u77 77),Z2229,Z2229⟩,⟨Z3182,Z7315,Z3182,Z3182⟩⟩,⟨⟨(R u51 Z945 51),Z5093,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1658 96),Z6094,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),(R Z6935 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3467,(R Z7453 u77 77),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3551,Z7496,(R u65 Z66 65)⟩,⟨(R u116 Z1024 116),Z5143,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1763,Z6142,Z1763,Z1763⟩,⟨(R u48 Z2407 48),Z6982,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z320,Z3763,Z7711,Z320⟩,⟨Z1224,Z5307,Z1224,Z1224⟩,⟨Z1963,(R Z6342 u77 77),Z1963,Z1963⟩,⟨Z2734,Z7096,Z2734,Z2734⟩⟩,⟨⟨Z531,Z4652,Z531,Z531⟩,⟨Z1390,Z5661,Z1390,Z1390⟩,⟨Z2134,Z6626,Z2134,Z2134⟩,⟨Z3029,Z7218,Z3029,Z3029⟩⟩,⟨⟨Z723,Z4930,Z723,Z723⟩,⟨(R u96 Z1546 96),Z5954,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6843,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7361,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3618,Z7534,Z179⟩,⟨Z1108,Z5185,Z1108,Z1108⟩,⟨(R Z1842 u52 52),Z6190,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u48 Z2463 48),Z7009,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z380,Z3847,Z7761,Z380⟩,⟨Z1281,Z5436,Z1281,Z1281⟩,⟨Z2004,Z6400,Z2004,Z2004⟩,⟨(R Z2783 u117 117),Z7129,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z562 u67 67),Z4752,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1409,Z5712,Z1409,Z1409⟩,⟨Z2180,Z6721,Z2180,Z2180⟩,⟨(R u116 Z3087 116),Z7255,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z772 u77 77),Z5001,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1582 32),Z5997,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2305,Z6890,Z2305,Z2305⟩,⟨Z3393,(R Z7401 u77 77),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3661,Z7587,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1134,Z5237,Z1134,Z1134⟩,⟨Z1871,Z6240,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z7051,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z459,Z3872,Z7817,Z459⟩,⟨(R u58 Z1316 58),Z5579,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨(R u48 Z2039 48),Z6494,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2866 u52 52),Z7157,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z606,Z4789,Z606,Z606⟩,⟨(R u96 Z1446 96),Z5808,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z6751,Z2209,Z2209⟩,⟨Z3147,(R Z7297 u77 77),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5063,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),(R Z6042 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,Z6910,Z2338,Z2338⟩,⟨Z3437,(R Z7435 u77 77),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z290,Z3706,Z7613,Z290⟩,⟨(R u85 Z1188 85),Z5263,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1934,(R Z6293 u77 77),Z1934,Z1934⟩,⟨(R u116 Z2665 116),(R Z7072 u77 77),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z499,Z4304,Z499,Z499⟩,⟨(R Z1358 u122 122),Z5618,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u112 Z2076 112),Z6564,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u58 Z2965 58),(R Z7192 u77 77),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨(R u5 Z638 5),Z4900,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u85 Z1497 85),Z5857,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2234,(R Z6792 u77 77),Z2234,Z2234⟩,⟨Z3208,Z7322,Z3208,Z3208⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5110,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6106,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2375 112),(R Z6939 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3493,(R Z7460 u77 77),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3559,Z7514,(R u65 Z70 65)⟩,⟨Z1029,Z5147,Z1029,Z1029⟩,⟨(R (R Z1787 u3 3) u33 33),Z6151,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2428 112),Z6990,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3814,Z7732,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z5312,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1970,(R Z6348 u77 77),Z1970,Z1970⟩,⟨Z2754,Z7100,Z2754,Z2754⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4704,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1397,Z5677,Z1397,Z1397⟩,⟨Z2145,Z6636,Z2145,Z2145⟩,⟨Z3038,Z7225,Z3038,Z3038⟩⟩,⟨⟨Z737,Z4939,Z737,Z737⟩,⟨(R u96 Z1556 96),Z5962,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6849,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7368,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3633,Z7541,Z186⟩,⟨(R Z1119 u21 21),Z5198,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1846,Z6196,Z1846,Z1846⟩,⟨(R u112 Z2473 112),Z7017,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z400,Z3858,Z7774,Z400⟩,⟨Z1290,Z5476,Z1290,Z1290⟩,⟨Z2010,Z6412,Z2010,Z2010⟩,⟨(R u119 Z2822 119),Z7136,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z567,Z4768,Z567,Z567⟩,⟨Z1413,Z5727,Z1413,Z1413⟩,⟨(R Z2186 u122 122),Z6731,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3109,Z7263,Z3109,Z3109⟩⟩,⟨⟨Z777,Z5027,Z777,Z777⟩,⟨(R u96 Z1602 96),Z6004,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2311,Z6894,Z2311,Z2311⟩,⟨Z3399,(R Z7406 u77 77),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3671,Z7592,(R u5 Z251 5)⟩,⟨Z1148,Z5242,Z1148,Z1148⟩,⟨Z1899,Z6252,Z1899,Z1899⟩,⟨(R u113 Z2518 113),Z7055,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨(R u58 Z1326 58),Z5591,(R u58 Z1326 58),(R u58 Z1326 58)⟩,⟨(R u48 Z2047 48),Z6506,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2876 119),Z7174,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z614,Z4831,Z614,Z614⟩,⟨(R u96 Z1456 96),Z5812,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,Z6763,Z2218,Z2218⟩,⟨(R Z3155 u117 117),(R Z7302 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z922,Z5068,Z922,Z922⟩,⟨(R u96 Z1650 96),Z6050,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u77 77),Z6918,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3452,(R Z7442 u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3719,Z7688,(R Z294 u69 69)⟩,⟨(R u119 Z1192 119),Z5267,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1946,(R Z6298 u77 77),Z1946,Z1946⟩,⟨(R u116 Z2669 116),(R Z7077 u77 77),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z504,Z4444,Z504,Z504⟩,⟨Z1363,Z5630,Z1363,Z1363⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6570,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z7197 u77 77),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z678,Z4908,Z678,Z678⟩,⟨Z1505,Z5863,Z1505,Z1505⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,⟨(R Z3233 u55 55),Z7327,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z989,Z5118,Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6116,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6946,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3500,(R Z7467 u77 77),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R Z7482 u77 77),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),Z5128,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1753,Z6132,Z1753,Z1753⟩,⟨(R u112 Z2390 112),Z6961,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z299,Z3741,Z7698,Z299⟩,⟨(R u32 Z1210 32),Z5289,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1954,(R Z6316 u77 77),Z1954,Z1954⟩,⟨(R u116 Z2674 116),Z7085,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z509,Z4496,Z509,Z509⟩,⟨Z1376,Z5636,Z1376,Z1376⟩,⟨Z2119,Z6584,Z2119,Z2119⟩,⟨(R u51 Z3008 51),Z7205,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z697,Z4916,Z697,Z697⟩,⟨(R u32 Z1522 32),Z5871,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6816,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3252 119),Z7345,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z159,Z3589,Z7523,Z159⟩,⟨Z1036,Z5163,Z1036,Z1036⟩,⟨(R (R Z1817 u67 67) u115 115),Z6168,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z6999,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z354,Z3828,Z7740,Z354⟩,⟨(R u96 Z1247 96),Z5353,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1975,Z6370,Z1975,Z1975⟩,⟨(R (R Z2759 u50 50) u53 53),Z7119,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z548,Z4734,Z548,Z548⟩,⟨Z1402,Z5697,Z1402,Z1402⟩,⟨Z2158,Z6684,Z2158,Z2158⟩,⟨(R Z3049 u115 115),Z7243,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z743,Z4956,Z743,Z743⟩,⟨(R u96 Z1561 96),Z5974,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6862,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3333,Z7376,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3642,Z7551,(R Z191 u67 67)⟩,⟨(R u85 Z1125 85),Z5227,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 Z1854 116),Z6208,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2478 112),Z7040,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,Z7789,(R u65 Z434 65)⟩,⟨(R Z1301 u81 81),Z5501,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u119 Z2017 119),Z6420,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7144,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z588,Z4776,Z588,Z588⟩,⟨(R u32 Z1425 32),Z5746,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,Z6740,Z2193,Z2193⟩,⟨(R (R Z3130 u53 53) u57 57),Z7271,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5056,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z6028,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2319,(R Z6902 u77 77),Z2319,Z2319⟩,⟨Z3422,(R Z7414 u77 77),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z262,Z3683,Z7600,Z262⟩,⟨(R u85 Z1177 85),Z5253,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨(R u113 Z2554 113),Z7061,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z486,Z4032,Z486,Z486⟩,⟨Z1341,Z5597,Z1341,Z1341⟩,⟨(R u112 Z2064 112),Z6528,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),Z7181,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z622,Z4854,Z622,Z622⟩,⟨Z1472,Z5837,Z1472,Z1472⟩,⟨Z2226,(R Z6782 u77 77),Z2226,Z2226⟩,⟨(R u58 Z3164 58),Z7311,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨(R Z933 u81 81),Z5078,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1655 96),Z6066,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z6925,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R Z7448 u77 77),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3533,Z7492,(R u65 Z63 65)⟩,⟨Z1018,Z5139,Z1018,Z1018⟩,⟨Z1760,Z6138,Z1760,Z1760⟩,⟨(R u48 Z2403 48),Z6966,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z309,Z3760,Z7705,Z309⟩,⟨(R u32 Z1218 32),Z5304,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1958,(R Z6324 u77 77),Z1958,Z1958⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7090,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z518,Z4596,Z518,Z518⟩,⟨Z1385,Z5651,Z1385,Z1385⟩,⟨Z2130,Z6622,Z2130,Z2130⟩,⟨Z3018,Z7213,Z3018,Z3018⟩⟩,⟨⟨(R Z718 u77 77),Z4926,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1533 32),Z5934,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6839,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,Z7353,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3615,Z7530,(R (R Z163 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5178,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1822,Z6178,Z1822,Z1822⟩,⟨(R u112 Z2437 112),Z7004,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z377,Z3832,Z7749,Z377⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5375,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1988,Z6384,Z1988,Z1988⟩,⟨Z2780,Z7126,Z2780,Z2780⟩⟩,⟨⟨Z557,Z4745,Z557,Z557⟩,⟨Z1406,Z5704,Z1406,Z1406⟩,⟨Z2169,Z6713,Z2169,Z2169⟩,⟨(R u58 Z3056 58),Z7249,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z768,Z4985,Z768,Z768⟩,⟨(R u32 Z1576 32),Z5990,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2300,(R Z6886 u77 77),Z2300,Z2300⟩,⟨Z3351,Z7397,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3656,Z7581,(R u5 (R u1 Z201 1) 5)⟩,⟨(R u85 Z1129 85),Z5233,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u116 Z1860 116),(R Z6234 u77 77),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2482 112),Z7045,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7802,(R u65 Z447 65)⟩,⟨(R Z1306 u81 81),Z5537,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u119 Z2022 119),Z6444,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7151,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z599,Z4781,Z599,Z599⟩,⟨(R u96 Z1440 96),Z5797,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,Z6747,Z2203,Z2203⟩,⟨Z3141,(R Z7293 u77 77),Z3141,Z3141⟩⟩,⟨⟨Z883,Z5060,Z883,Z883⟩,⟨(R u96 Z1643 96),Z6036,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,Z6907,Z2332,Z2332⟩,⟨Z3433,(R Z7421 u77 77),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z287,Z3701,Z7607,Z287⟩,⟨(R u85 Z1185 85),Z5257,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1930,Z6288,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7068 u77 77),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z492,Z4236,Z492,Z492⟩,⟨(R Z1355 u122 122),Z5610,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u112 Z2071 112),Z6544,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u58 Z2958 58),(R Z7188 u77 77),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R u5 Z632 5),Z4871,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z1482,Z5845,Z1482,Z1482⟩,⟨Z2230,(R Z6786 u77 77),Z2230,Z2230⟩,⟨(R Z3205 u122 122),Z7318,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u51 Z954 51),Z5097,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6100,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),(R Z6936 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3488,(R Z7454 u77 77),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3553,Z7499,(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5144,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1765,Z6144,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6983,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z336,Z3764,Z7713,Z336⟩,⟨(R u96 Z1229 96),Z5308,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1967,(R Z6343 u77 77),Z1967,Z1967⟩,⟨Z2748,Z7097,Z2748,Z2748⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4656,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨Z2135,Z6627,Z2135,Z2135⟩,⟨Z3031,Z7219,Z3031,Z3031⟩⟩,⟨⟨Z724,Z4932,Z724,Z724⟩,⟨(R u96 Z1547 96),Z5956,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6846,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7362,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3619,Z7537,Z180⟩,⟨Z1113,Z5186,Z1113,Z1113⟩,⟨(R Z1843 u52 52),Z6193,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2465 48),Z7011,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z386,Z3848,Z7762,Z386⟩,⟨Z1283,Z5453,Z1283,Z1283⟩,⟨(R u119 Z2006 119),Z6406,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2784 u117 117),Z7130,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z563 u67 67),Z4757,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1410,Z5720,Z1410,Z1410⟩,⟨(R Z2183 u122 122),Z6723,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3101 u122 122),Z7257,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z773 u77 77),Z5007,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1599 96),Z5998,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2306,Z6891,Z2306,Z2306⟩,⟨Z3394,(R Z7402 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z3665,Z7588,(R (R u5 Z218 5) u21 21)⟩,⟨Z1139,Z5239,Z1139,Z1139⟩,⟨(R u5 Z1875 5),Z6242,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u112 Z2487 112),Z7052,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z471,Z3874,Z7826,Z471⟩,⟨(R u58 Z1317 58),Z5586,(R u58 Z1317 58),(R u58 Z1317 58)⟩,⟨(R u48 Z2041 48),Z6498,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7165,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z611,Z4794,Z611,Z611⟩,⟨(R u96 Z1450 96),Z5809,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2212,Z6754,Z2212,Z2212⟩,⟨Z3150,(R Z7298 u77 77),Z3150,Z3150⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5065,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),(R Z6044 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2342,Z6912,Z2342,Z2342⟩,⟨Z3439,(R Z7436 u77 77),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z291,Z3708,Z7616,Z291⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5264,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1936,(R Z6294 u77 77),Z1936,Z1936⟩,⟨(R u116 Z2666 116),(R Z7073 u77 77),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z500,Z4352,Z500,Z500⟩,⟨(R Z1359 u122 122),Z5623,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2083,Z6566,Z2083,Z2083⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R Z7193 u77 77),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨(R Z641 u9 9),Z4903,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1499,Z5859,Z1499,Z1499⟩,⟨Z2235,Z6793,Z2235,Z2235⟩,⟨(R Z3210 u122 122),Z7323,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5115,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z6108,Z1712,Z1712⟩,⟨(R u112 Z2376 112),(R Z6941 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3495,(R Z7461 u77 77),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3560,Z7515,(R u65 Z71 65)⟩,⟨(R u116 Z1030 116),Z5148,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1796,Z6152,Z1796,Z1796⟩,⟨(R u112 Z2429 112),Z6991,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3816,Z7733,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z5342,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1971,Z6350,Z1971,Z1971⟩,⟨(R (R Z2755 u50 50) u53 53),Z7102,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z539,Z4708,Z539,Z539⟩,⟨Z1398,Z5678,Z1398,Z1398⟩,⟨(R u58 Z2146 58),Z6646,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3041,Z7226,Z3041,Z3041⟩⟩,⟨⟨Z738,Z4941,Z738,Z738⟩,⟨(R u96 Z1557 96),Z5964,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6854,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7369,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3635,Z7544,Z187⟩,⟨(R Z1120 u21 21),Z5202,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u116 Z1847 116),Z6198,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2474 112),Z7021,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z401,Z3859,Z7775,Z401⟩,⟨Z1292,Z5478,Z1292,Z1292⟩,⟨(R u119 Z2013 119),Z6414,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2823 119),Z7137,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z568,Z4770,Z568,Z568⟩,⟨(R u32 Z1414 32),Z5738,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2187 u122 122),(R Z6733 u77 77),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3115,Z7264,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5037,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z6012,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z6896,Z2312,Z2312⟩,⟨Z3412,(R Z7409 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3672,Z7595,(R u5 Z255 5)⟩,⟨(R Z1169 u21 21),Z5243,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1919 u69 69),Z6254,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7057,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3881,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u58 Z1327 58),Z5592,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u48 Z2048 48),Z6508,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2879 116),Z7175,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z616,Z4836,Z616,Z616⟩,⟨(R u96 Z1457 96),Z5813,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2219,(R Z6764 u77 77),Z2219,Z2219⟩,⟨(R Z3156 u117 117),(R Z7305 u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z923,Z5069,Z923,Z923⟩,⟨(R u96 Z1651 96),Z6052,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u77 77),Z6919,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3454,(R Z7443 u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3724,Z7689,(R Z295 u69 69)⟩,⟨(R u119 Z1193 119),Z5271,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1948,(R Z6300 u77 77),Z1948,Z1948⟩,⟨(R u116 Z2670 116),(R Z7080 u77 77),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨Z1371,Z5632,Z1371,Z1371⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6571,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R Z7200 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z692,Z4909,Z692,Z692⟩,⟨(R u85 Z1507 85),Z5864,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2239,Z6808,Z2239,Z2239⟩,⟨Z3234,Z7330,Z3234,Z3234⟩⟩,⟨⟨Z992,Z5120,Z992,Z992⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6118,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6950,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3505,(R Z7469 u77 77),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R Z7488 u77 77),(R u65 Z32 65)⟩,⟨(R Z1015 u52 52),Z5132,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1755,Z6134,Z1755,Z1755⟩,⟨Z2399,Z6962,Z2399,Z2399⟩⟩,⟨⟨Z300,Z3756,Z7700,Z300⟩,⟨(R u32 Z1212 32),Z5290,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1955,(R Z6318 u77 77),Z1955,Z1955⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7086,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z510,Z4512,Z510,Z510⟩,⟨Z1380,Z5641,Z1380,Z1380⟩,⟨Z2121,Z6594,Z2121,Z2121⟩,⟨Z3009,Z7206,Z3009,Z3009⟩⟩,⟨⟨Z714,Z4921,Z714,Z714⟩,⟨(R u32 Z1523 32),Z5872,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),Z6817,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3254 119),Z7346,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z160,Z3595,Z7524,Z160⟩,⟨(R u85 Z1070 85),Z5164,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1818,Z6170,Z1818,Z1818⟩,⟨(R u112 Z2434 112),Z7000,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z366,Z3829,Z7741,Z366⟩,⟨Z1250,Z5362,Z1250,Z1250⟩,⟨Z1976,Z6374,Z1976,Z1976⟩,⟨Z2773,Z7120,Z2773,Z2773⟩⟩,⟨⟨Z550,Z4738,Z550,Z550⟩,⟨Z1403,Z5698,Z1403,Z1403⟩,⟨Z2164,Z6686,Z2164,Z2164⟩,⟨(R Z3050 u115 115),Z7246,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z748,Z4979,Z748,Z748⟩,⟨(R u32 Z1573 32),Z5978,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6868,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3335,Z7378,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3644,Z7578,(R Z192 u67 67)⟩,⟨(R u85 Z1126 85),Z5230,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1856 116),Z6216,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2479 112),Z7042,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,Z7796,(R u65 Z440 65)⟩,⟨(R Z1302 u81 81),Z5505,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2018,Z6422,Z2018,Z2018⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7145,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z590,Z4778,Z590,Z590⟩,⟨(R u32 Z1430 32),Z5749,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2199,Z6741,Z2199,Z2199⟩,⟨(R (R Z3131 u53 53) u57 57),Z7273,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5057,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z6030,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,Z6903,Z2326,Z2326⟩,⟨Z3424,(R Z7415 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z263,Z3688,Z7603,Z263⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5254,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1925,Z6266,Z1925,Z1925⟩,⟨(R u113 Z2555 113),Z7063,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z4060,Z488,Z488⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨(R u112 Z2065 112),Z6530,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2937 113),Z7183,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u5 Z626 5),Z4859,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨Z1476,Z5841,Z1476,Z1476⟩,⟨Z2227,(R Z6783 u77 77),Z2227,Z2227⟩,⟨Z3167,Z7312,Z3167,Z3167⟩⟩,⟨⟨(R Z934 u81 81),Z5083,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1656 96),Z6076,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),(R Z6932 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,(R Z7451 u77 77),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3534,Z7493,(R u65 Z64 65)⟩,⟨(R u116 Z1019 116),Z5140,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1761,Z6139,Z1761,Z1761⟩,⟨(R u48 Z2404 48),Z6969,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z310,Z3761,Z7707,Z310⟩,⟨(R u32 Z1219 32),Z5305,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,(R Z6330 u77 77),Z1959,Z1959⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7093,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z519,Z4620,Z519,Z519⟩,⟨Z1388,Z5652,Z1388,Z1388⟩,⟨Z2131,Z6624,Z2131,Z2131⟩,⟨(R u51 Z3019 51),Z7216,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z720 u77 77),Z4927,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1534 32),Z5946,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6840,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7354,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3616,Z7531,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5183,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1825,Z6182,Z1825,Z1825⟩,⟨(R u48 Z2458 48),Z7007,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z378,Z3842,Z7752,Z378⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5414,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2001 u55 55),Z6394,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2781 u117 117),Z7127,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R Z559 u67 67),Z4746,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1407,Z5706,Z1407,Z1407⟩,⟨Z2171,Z6718,Z2171,Z2171⟩,⟨(R Z3077 u52 52),Z7250,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z770,Z4989,Z770,Z770⟩,⟨(R u32 Z1578 32),Z5992,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2301,Z6887,Z2301,Z2301⟩,⟨Z3352,(R Z7398 u77 77),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3658,Z7583,(R u5 (R u1 Z205 1) 5)⟩,⟨(R u85 Z1130 85),Z5235,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u116 Z1864 116),(R Z6236 u77 77),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2483 112),Z7046,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z452 65),Z3869,Z7810,(R u65 Z452 65)⟩,⟨Z1307,Z5540,Z1307,Z1307⟩,⟨(R u119 Z2023 119),Z6446,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7153,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z600,Z4782,Z600,Z600⟩,⟨(R u96 Z1444 96),Z5801,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,(R Z6749 u77 77),Z2204,Z2204⟩,⟨Z3143,(R Z7294 u77 77),Z3143,Z3143⟩⟩,⟨⟨Z894,Z5061,Z894,Z894⟩,⟨(R u96 Z1644 96),Z6038,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2333,Z6908,Z2333,Z2333⟩,⟨Z3434,(R Z7422 u77 77),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z288,Z3703,Z7610,Z288⟩,⟨(R u85 Z1186 85),Z5260,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1931,Z6290,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7069 u77 77),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z495,Z4268,Z495,Z495⟩,⟨(R Z1356 u122 122),Z5612,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u112 Z2073 112),Z6552,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u58 Z2959 58),(R Z7189 u77 77),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨(R u5 Z633 5),Z4874,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨Z1485,Z5849,Z1485,Z1485⟩,⟨Z2231,(R Z6788 u77 77),Z2231,Z2231⟩,⟨(R Z3206 u122 122),Z7319,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5103,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6102,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),(R Z6937 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3489,(R Z7456 u77 77),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3555,Z7500,(R u65 Z68 65)⟩,⟨Z1027,Z5145,Z1027,Z1027⟩,⟨(R u51 Z1771 51),Z6149,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2410 48),Z6984,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z346,Z3787,Z7717,Z346⟩,⟨(R u96 Z1232 96),Z5309,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1968,(R Z6344 u77 77),Z1968,Z1968⟩,⟨Z2749,Z7098,Z2749,Z2749⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4664,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1395,Z5671,Z1395,Z1395⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,⟨Z3032,Z7220,Z3032,Z3032⟩⟩,⟨⟨Z735,Z4933,Z735,Z735⟩,⟨(R u96 Z1548 96),Z5958,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6847,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7363,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3620,Z7538,Z184⟩,⟨Z1114,Z5189,Z1114,Z1114⟩,⟨(R Z1844 u52 52),Z6194,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),Z7014,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z391,Z3849,Z7769,Z391⟩,⟨Z1286,Z5459,Z1286,Z1286⟩,⟨Z2007,Z6408,Z2007,Z2007⟩,⟨(R Z2785 u117 117),Z7132,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z564 u67 67),Z4758,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1411,Z5723,Z1411,Z1411⟩,⟨Z2184,Z6726,Z2184,Z2184⟩,⟨Z3105,Z7258,Z3105,Z3105⟩⟩,⟨⟨(R Z774 u77 77),Z5014,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1600 96),Z5999,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2307,Z6892,Z2307,Z2307⟩,⟨Z3395,(R Z7403 u77 77),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z247,Z3666,Z7589,Z247⟩,⟨Z1141,Z5240,Z1141,Z1141⟩,⟨(R u5 Z1880 5),Z6244,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u113 Z2508 113),(R Z7053 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨(R u58 Z1322 58),Z5588,(R u58 Z1322 58),(R u58 Z1322 58)⟩,⟨(R u48 Z2044 48),Z6500,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7172,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z612,Z4803,Z612,Z612⟩,⟨(R u96 Z1451 96),Z5810,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2214,Z6755,Z2214,Z2214⟩,⟨(R Z3152 u117 117),(R Z7299 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5066,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z6046,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2343 u77 77),Z6915,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3445,(R Z7437 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z292,Z3712,Z7617,Z292⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5265,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1941,(R Z6295 u77 77),Z1941,Z1941⟩,⟨(R u116 Z2667 116),(R Z7074 u77 77),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z501,Z4404,Z501,Z501⟩,⟨Z1360,Z5624,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z6568,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),(R Z7194 u77 77),(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u85 Z1501 85),Z5860,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2236,Z6798,Z2236,Z2236⟩,⟨Z3211,Z7324,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5116,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1723,(R Z6110 u77 77),Z1723,Z1723⟩,⟨(R u112 Z2377 112),(R Z6944 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3496,(R Z7463 u77 77),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3561,Z7520,Z87⟩,⟨(R u116 Z1031 116),Z5152,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1812 u115 115),Z6162,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2430 112),Z6992,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3817,Z7734,(R Z351 u67 67)⟩,⟨(R u96 Z1241 96),Z5345,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1972,Z6358,Z1972,Z1972⟩,⟨(R (R Z2756 u50 50) u53 53),Z7105,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z541,Z4720,Z541,Z541⟩,⟨Z1399,Z5679,Z1399,Z1399⟩,⟨(R u58 Z2150 58),Z6648,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3044,Z7239,Z3044,Z3044⟩⟩,⟨⟨Z739,Z4942,Z739,Z739⟩,⟨(R u96 Z1558 96),Z5966,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6856,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z7370,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3637,Z7545,(R Z188 u67 67)⟩,⟨Z1121,Z5213,Z1121,Z1121⟩,⟨Z1848,Z6200,Z1848,Z1848⟩,⟨(R u112 Z2475 112),Z7037,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z403,Z3860,Z7777,Z403⟩,⟨Z1293,Z5479,Z1293,Z1293⟩,⟨Z2014,Z6417,Z2014,Z2014⟩,⟨(R u119 Z2833 119),Z7138,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z569,Z4771,Z569,Z569⟩,⟨(R u32 Z1418 32),Z5743,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2188 u122 122),Z6734,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3121,Z7265,Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5051,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z6022,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2313,Z6899,Z2313,Z2313⟩,⟨Z3417,(R Z7410 u77 77),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3675,Z7596,(R u5 Z256 5)⟩,⟨(R Z1173 u55 55),Z5247,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6258,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7058,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3884,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1335,Z5593,Z1335,Z1335⟩,⟨(R u48 Z2050 48),Z6514,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z7177,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z617,Z4839,Z617,Z617⟩,⟨(R u96 Z1458 96),Z5814,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,Z6771,Z2223,Z2223⟩,⟨(R Z3157 u117 117),(R Z7306 u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z927,Z5070,Z927,Z927⟩,⟨(R u96 Z1652 96),Z6058,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2347 u77 77),Z6921,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3455,(R Z7444 u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3735,Z7690,(R Z296 u69 69)⟩,⟨(R u119 Z1194 119),Z5280,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1950,(R Z6306 u77 77),Z1950,Z1950⟩,⟨(R u116 Z2671 116),(R Z7081 u77 77),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z506,Z4460,Z506,Z506⟩,⟨Z1372,Z5633,Z1372,Z1372⟩,⟨Z2110,Z6572,Z2110,Z2110⟩,⟨(R u51 Z3004 51),(R Z7201 u77 77),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z693,Z4910,Z693,Z693⟩,⟨(R u85 Z1510 85),Z5865,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2240,Z6809,Z2240,Z2240⟩,⟨(R Z3235 u55 55),Z7331,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z995,Z5122,Z995,Z995⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6120,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6951,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3506,(R Z7472 u77 77),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3528,Z7490,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1016,Z5133,Z1016,Z1016⟩,⟨Z1757,Z6136,Z1757,Z1757⟩,⟨Z2401,Z6963,Z2401,Z2401⟩⟩,⟨⟨(R u5 Z302 5),Z3758,Z7703,(R u5 Z302 5)⟩,⟨(R u32 Z1215 32),Z5298,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1956,(R Z6320 u77 77),Z1956,Z1956⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7087,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z511,Z4536,Z511,Z511⟩,⟨Z1382,Z5645,Z1382,Z1382⟩,⟨Z2122,Z6602,Z2122,Z2122⟩,⟨(R u51 Z3016 51),Z7207,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z715,Z4923,Z715,Z715⟩,⟨(R u32 Z1531 32),(R Z5895 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6830,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u119 Z3255 119),Z7348,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z161,Z3613,Z7526,Z161⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5167,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1819,Z6172,Z1819,Z1819⟩,⟨(R u112 Z2435 112),Z7001,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z372,Z3830,Z7746,Z372⟩,⟨Z1254,Z5363,Z1254,Z1254⟩,⟨Z1977,Z6376,Z1977,Z1977⟩,⟨Z2776,Z7121,Z2776,Z2776⟩⟩,⟨⟨Z551,Z4740,Z551,Z551⟩,⟨Z1404,Z5700,Z1404,Z1404⟩,⟨Z2166,Z6688,Z2166,Z2166⟩,⟨(R Z3051 u115 115),Z7247,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z749,Z4981,Z749,Z749⟩,⟨(R u32 Z1574 32),Z5980,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,Z6884,Z2292,Z2292⟩,⟨Z3337,Z7381,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3653,Z7579,(R u5 (R u1 Z195 1) 5)⟩,⟨(R u85 Z1127 85),Z5231,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u116 Z1858 116),Z6226,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2480 112),Z7043,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z441 65),Z3865,Z7798,(R u65 Z441 65)⟩,⟨(R Z1304 u81 81),Z5508,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u119 Z2019 119),Z6432,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7147,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z591,Z4779,Z591,Z591⟩,⟨(R u32 Z1431 32),Z5785,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2200,Z6743,Z2200,Z2200⟩,⟨Z3137,Z7276,Z3137,Z3137⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z6032,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2327,Z6904,Z2327,Z2327⟩,⟨Z3430,(R Z7416 u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z267,Z3697,Z7604,Z267⟩,⟨(R u119 Z1181 119),Z5255,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1927,Z6274,Z1927,Z1927⟩,⟨(R u113 Z2558 113),Z7066,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z4104,Z489,Z489⟩,⟨Z1350,Z5603,Z1350,Z1350⟩,⟨(R u112 Z2067 112),Z6538,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2939 113),Z7186,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u5 Z627 5),Z4861,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨Z1478,Z5842,Z1478,Z1478⟩,⟨Z2228,(R Z6784 u77 77),Z2228,Z2228⟩,⟨(R u58 Z3175 58),Z7313,(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨Z936,Z5092,Z936,Z936⟩,⟨(R u96 Z1657 96),Z6084,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),(R Z6933 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R Z7452 u77 77),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3536,Z7494,(R u65 Z65 65)⟩,⟨(R u116 Z1022 116),Z5142,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1762,Z6140,Z1762,Z1762⟩,⟨(R u48 Z2405 48),Z6970,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u5 Z315 5),Z3762,Z7710,(R u5 Z315 5)⟩,⟨(R u32 Z1221 32),Z5306,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1960,(R Z6332 u77 77),Z1960,Z1960⟩,⟨(R u116 Z2680 116),Z7094,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z522,Z4632,Z522,Z522⟩,⟨Z1389,Z5658,Z1389,Z1389⟩,⟨Z2133,Z6625,Z2133,Z2133⟩,⟨Z3028,Z7217,Z3028,Z3028⟩⟩,⟨⟨(R Z721 u77 77),Z4929,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1535 32),Z5950,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6841,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7355,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3617,Z7532,(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,Z5184,Z1095,Z1095⟩,⟨(R Z1839 u52 52),Z6184,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u48 Z2462 48),Z7008,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z379,Z3845,Z7753,Z379⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5417,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2002 u55 55),Z6398,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2782 u117 117),Z7128,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z560 u67 67),Z4751,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1408,Z5707,Z1408,Z1408⟩,⟨Z2177,Z6720,Z2177,Z2177⟩,⟨(R u116 Z3086 116),Z7252,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z771 u77 77),Z4992,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1580 32),Z5994,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,Z6888,Z2302,Z2302⟩,⟨Z3361,(R Z7400 u77 77),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3660,Z7586,(R u5 (R u1 Z207 1) 5)⟩,⟨(R u85 Z1131 85),Z5236,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1866,Z6238,Z1866,Z1866⟩,⟨(R u112 Z2484 112),Z7048,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z455 u77 77),Z3871,Z7811,(R Z455 u77 77)⟩,⟨Z1315,Z5541,Z1315,Z1315⟩,⟨Z2025,Z6448,Z2025,Z2025⟩,⟨(R (R Z2865 u52 52) u55 55),Z7156,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z605,Z4786,Z605,Z605⟩,⟨(R u96 Z1445 96),Z5807,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,Z6750,Z2205,Z2205⟩,⟨Z3144,(R Z7296 u77 77),Z3144,Z3144⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5062,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6040,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,Z6909,Z2335,Z2335⟩,⟨Z3436,(R Z7434 u77 77),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z289,Z3704,Z7611,Z289⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5262,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1932,Z6292,Z1932,Z1932⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R Z7071 u77 77),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z497,Z4296,Z497,Z497⟩,⟨(R Z1357 u122 122),Z5615,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u112 Z2074 112),Z6562,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u58 Z2962 58),(R Z7191 u77 77),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z634,Z4875,Z634,Z634⟩,⟨(R Z1490 u21 21),Z5852,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2232,(R Z6791 u77 77),Z2232,Z2232⟩,⟨(R Z3207 u122 122),Z7321,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z967,Z5105,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6104,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2364 48),(R Z6938 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3491,(R Z7459 u77 77),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3557,Z7513,(R u65 Z69 65)⟩,⟨(R u116 Z1028 116),Z5146,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u51 Z1773 51),Z6150,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2411 48),Z6985,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3813,Z7725,(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z5310,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1969,(R Z6346 u77 77),Z1969,Z1969⟩,⟨Z2750,Z7099,Z2750,Z2750⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4700,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1396,Z5675,Z1396,Z1396⟩,⟨(R u58 Z2144 58),Z6634,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3035,Z7222,Z3035,Z3035⟩⟩,⟨⟨Z736,Z4935,Z736,Z736⟩,⟨(R u96 Z1549 96),Z5960,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6848,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7365,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3632,Z7539,Z185⟩,⟨Z1115,Z5192,Z1115,Z1115⟩,⟨Z1845,Z6195,Z1845,Z1845⟩,⟨(R u112 Z2472 112),Z7015,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z392,Z3854,Z7771,Z392⟩,⟨Z1287,Z5464,Z1287,Z1287⟩,⟨(R u119 Z2009 119),Z6410,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z7135,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨Z1412,Z5724,Z1412,Z1412⟩,⟨(R Z2185 u122 122),Z6730,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3108,Z7260,Z3108,Z3108⟩⟩,⟨⟨Z775,Z5017,Z775,Z775⟩,⟨(R u96 Z1601 96),Z6002,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2308,Z6893,Z2308,Z2308⟩,⟨Z3397,(R Z7404 u77 77),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3668,Z7590,(R u5 Z249 5)⟩,⟨Z1147,Z5241,Z1147,Z1147⟩,⟨(R (R Z1892 u33 33) u53 53),Z6250,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2509 113),Z7054,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z475,Z3877,Z475,Z475⟩,⟨(R u58 Z1323 58),Z5589,(R u58 Z1323 58),(R u58 Z1323 58)⟩,⟨(R u48 Z2045 48),Z6502,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7173 u77 77),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z613,Z4828,Z613,Z613⟩,⟨(R u96 Z1452 96),Z5811,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,Z6756,Z2217,Z2217⟩,⟨(R Z3153 u117 117),(R Z7300 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z920,Z5067,Z920,Z920⟩,⟨(R u96 Z1649 96),Z6048,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2344 u77 77),(R Z6917 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3451,(R Z7439 u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z293,Z3716,Z7625,Z293⟩,⟨Z1191,Z5266,Z1191,Z1191⟩,⟨Z1943,(R Z6296 u77 77),Z1943,Z1943⟩,⟨(R u116 Z2668 116),(R Z7075 u77 77),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z503,Z4424,Z503,Z503⟩,⟨Z1362,Z5625,Z1362,Z1362⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6569,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R Z7195 u77 77),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z676,Z4905,Z676,Z676⟩,⟨(R u85 Z1503 85),Z5862,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2237,Z6804,Z2237,Z2237⟩,⟨(R Z3232 u55 55),Z7325,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5117,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6114,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),(R Z6945 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3498,(R Z7466 u77 77),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3572,Z7521,Z141⟩,⟨(R u116 Z1034 116),Z5157,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6164,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z6994,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3823,Z7736,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1244 96),Z5349,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1973,Z6362,Z1973,Z1973⟩,⟨(R (R Z2757 u50 50) u53 53),Z7106,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z542,Z4732,Z542,Z542⟩,⟨Z1400,Z5687,Z1400,Z1400⟩,⟨(R u58 Z2155 58),Z6650,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R Z3046 u115 115),Z7240,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z740,Z4947,Z740,Z740⟩,⟨(R u96 Z1559 96),Z5968,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6858,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,Z7372,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3639,Z7547,(R Z189 u67 67)⟩,⟨(R u85 Z1122 85),Z5222,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1850 116),Z6202,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2476 112),(R Z7038 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z404,Z3861,Z7780,Z404⟩,⟨Z1296,Z5480,Z1296,Z1296⟩,⟨(R u119 Z2015 119),Z6418,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7140,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z573,Z4773,Z573,Z573⟩,⟨(R u32 Z1419 32),Z5744,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z6737,Z2189,Z2189⟩,⟨(R (R Z3126 u53 53) u57 57),Z7267,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5053,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z6024,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2314,Z6900,Z2314,Z2314⟩,⟨Z3418,(R Z7412 u77 77),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3677,Z7597,(R u5 Z257 5)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5248,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6260,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7059,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3885,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1336,Z5594,Z1336,Z1336⟩,⟨(R u112 Z2058 112),Z6516,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z7179,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u5 Z620 5),Z4848,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨Z1463,Z5815,Z1463,Z1463⟩,⟨Z2224,(R Z6779 u77 77),Z2224,Z2224⟩,⟨Z3158,Z7307,Z3158,Z3158⟩⟩,⟨⟨(R Z931 u81 81),Z5071,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1653 96),Z6062,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,Z6923,Z2348,Z2348⟩,⟨Z3456,(R Z7445 u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3737,Z7692,(R Z297 u69 69)⟩,⟨Z1201,Z5287,Z1201,Z1201⟩,⟨Z1951,(R Z6310 u77 77),Z1951,Z1951⟩,⟨(R u116 Z2672 116),Z7082,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z507,Z4464,Z507,Z507⟩,⟨Z1374,Z5634,Z1374,Z1374⟩,⟨Z2113,Z6574,Z2113,Z2113⟩,⟨Z3006,Z7202,Z3006,Z3006⟩⟩,⟨⟨Z694,Z4911,Z694,Z694⟩,⟨(R Z1515 u77 77),Z5866,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2241,Z6810,Z2241,Z2241⟩,⟨(R Z3236 u55 55),Z7343,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1001,Z5125,Z1001,Z1001⟩,⟨Z1749,Z6126,Z1749,Z1749⟩,⟨(R u112 Z2388 112),Z6952,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3510,(R Z7473 u77 77),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40112 ok40112)
