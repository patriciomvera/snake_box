import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s36839 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 3359063) (lf 9076897047244492931098) (lf 22541666230281)) (node (lf 11437512784544570728486) (lf 7896161313535881281566) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12544308438262711230532) (lf 9298140915524447191126) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846315731) (lf 909817289648668680) (lf 16846315731) (lf 16846315731))) (node (node (lf 1499295) (lf 3383707) (lf 909834881834975270) (lf 1499295)) (node (lf 4228309039) (lf 9298140890235679752232) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 10804936718) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 7453178237092054122508) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29140078370853) (lf 9372080975723843518480) (lf 1126035154961088562) (lf 29140078370853)) (node (lf 40136939708425) (lf 9150512897748741242926) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 141300398063654) (lf 761945) (lf 761945)) (node (lf 1153061709118423230) (lf 945840589646282766) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1062952877763625100) (lf 9371864809538799108124) (lf 9224435001823744327762) (lf 1062952877763625100)) (node (lf 1695823) (lf 8855419042361449857082) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 1044950573076250706) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 1126035154961088526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112710479126669) (lf 3309923) (lf 945846087204618276) (lf 112710479126669)) (node (lf 12416622761) (lf 9298275992726942973982) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 88521021857818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 111055640870920) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107144219) (lf 7895909104260166680592) (lf 1098989367538040870) (lf 6107144219)) (node (lf 516153) (lf 8043618180232095678508) (lf 516153) (lf 516153)) (node (lf 8191345281055680184474) (lf 84664945745946) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243696187) (lf 1044912086343532556) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 161631296618535) (lf 9371900836136794882072) (lf 9002956971651933814852) (lf 161631296618535)) (node (lf 50033081294923) (lf 8043618184630142189620) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 141300398063666) (lf 2105553) (lf 2105553)) (node (lf 3416479) (lf 107756703236110) (lf 3416479) (lf 3416479))) (node (node (lf 1556655) (lf 9372026939125384740892) (lf 1556655) (lf 1556655)) (node (lf 1712209) (lf 9371873840927309676616) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 1157559260223012968) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391797) (lf 945840589646381082) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187857) (lf 3375473) (lf 1044925280483328036) (lf 1187857)) (node (lf 138001528610971) (lf 8855256902879259574312) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401685) (lf 111061479538696) (lf 5973401685) (lf 5973401685)) (node (lf 69826975260759) (lf 134148203790344) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 33537051025421) (lf 7527046280379342618640) (lf 1044942872669356082) (lf 33537051025421)) (node (lf 2105533) (lf 9298239971626505338924) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 945840592800858138) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034555501002938) (lf 8560172032700990390284) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1044936280432255140) (lf 9371657643955939688476) (lf 1044950569250865222) (lf 1044936280432255140)) (node (lf 51132458688581) (lf 8043618185729653817398) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676933) (lf 141300398080068) (lf 15906676933) (lf 15906676933)) (node (lf 3293455) (lf 135247849472014) (lf 3293455) (lf 3293455))) (node (node (lf 16174686377) (lf 7379481342685233922078) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 9150512914241415659596) (lf 16174948557) (lf 16174948557)) (node (lf 201219084517422) (lf 909804095508938760) (lf 201219084517422) (lf 201219084517422)) (node (lf 3506497) (lf 7453367395972985421850) (lf 3506497) (lf 3506497)))) (node (node (node (lf 679963) (lf 3424633) (lf 9224416962136467374116) (lf 679963)) (node (lf 8389107741) (lf 9371864816135868874792) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 88520081588236) (lf 14564368537) (lf 14564368537)) (node (lf 140204310323383) (lf 693631310173945868) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86441664369572614550798350) (lf 7600959357463881646096) (lf 1107996566926999602) (lf 86441664369572614550798350)) (node (lf 125908377215173) (lf 8855274920576303972398) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 1157532867380150308) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513900345131228) (lf 8560235083095773691916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4094009357) (lf 9297942725255005323292) (lf 9002956974950468698186) (lf 4094009357)) (node (lf 130306960629963) (lf 9372080996614564446262) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803303) (lf 141301337702470) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 1098989367538040846) (lf 3490077) (lf 3490077))) (node (node (lf 11363464596172608782372) (lf 8043618172535514284062) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12470512453668972429395) (lf 9150548944137946316878) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1990771) (lf 738675003700232200) (lf 1990771) (lf 1990771)) (node (lf 3490121) (lf 8707773014585280905242) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1188989886728896521) (lf 3318163) (lf 882795691481808932) (lf 1188989886728896521)) (node (lf 3825655849) (lf 9371900839435329765406) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785989) (lf 9372062999808240975958) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329415253) (lf 1107975676205760520) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117659959279768) (lf 3539327) (lf 1098986069003108390) (lf 117659959279768)) (node (lf 8523341871) (lf 9372062974519473537064) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139035) (lf 111061479538702) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360920) (lf 738667308058443788) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 160532187676709) (lf 8043492068447412797464) (lf 1062957271447289924) (lf 160532187676709)) (node (lf 57729259970569) (lf 9371900848231422787630) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827037) (lf 141300800765990) (lf 1827037) (lf 1827037)) (node (lf 1056893) (lf 90162503909390) (lf 1056893) (lf 1056893))) (node (node (lf 3288719399) (lf 9298086840443081441308) (lf 9224435013918372233320) (lf 3288719399)) (node (lf 5302214727) (lf 9150666026733141884986) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 1062964969438281810) (lf 1941613) (lf 1941613)) (node (lf 3522857) (lf 738675005982015514) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112160656195725) (lf 3228009) (lf 1107975676205875236) (lf 112160656195725)) (node (lf 16711622825) (lf 6715398561528040243240) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 141303619682337) (lf 52232641470535) (lf 52232641470535)) (node (lf 134705544077493) (lf 134148203626504) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50031738740763) (lf 9371648630159615164432) (lf 1062964968028782630) (lf 50031738740763)) (node (lf 1056829) (lf 8855337969871575646252) (lf 1056829) (lf 1056829)) (node (lf 9224371956382669815962) (lf 84665751052314) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13946297033705831219258) (lf 882782497342373900) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 26940786663461) (lf 9372062965723380514840) (lf 9076843027138708570180) (lf 26940786663461)) (node (lf 120410416455883) (lf 8855364995867386429492) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892581) (lf 141300800766002) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 127550328455182) (lf 3547567) (lf 3547567))) (node (node (lf 7583703087) (lf 7379454321087469649950) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 8043744296414825070664) (lf 5436465169) (lf 5436465169)) (node (lf 139104127393965) (lf 1157560360003092588) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424567) (lf 1107970178647638042) (lf 3424567) (lf 3424567)))) (node (node (node (lf 26939175854089) (lf 3482023) (lf 1125990074983956516) (lf 26939175854089)) (node (lf 1126004373065261210) (lf 9297996775047603634216) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 127554154201096) (lf 5973385289) (lf 5973385289)) (node (lf 13798732086666477846614) (lf 1062960569982205960) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 85837127663781805736280076) (lf 7379481334988652527632) (lf 1126007667169984562) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 6863008546213539004462) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 1062934181702803482) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 945832893065248780) (lf 2072701) (lf 2072701))) (node (node (lf 1044936280432255140) (lf 7822176177757792567324) (lf 1126015363751493702) (lf 1044936280432255140)) (node (lf 59928551710733) (lf 9371864823832450269238) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369543845) (lf 1044942876494856260) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 1044942872669356046) (lf 3457297) (lf 3457297))) (node (node (lf 63225610018867) (lf 9150368773764572102686) (lf 63225610018867) (lf 63225610018867)) (node (lf 16174948497) (lf 8855401037858544992332) (lf 16174948497) (lf 16174948497)) (node (lf 7584194665) (lf 84664140283912) (lf 7584194665) (lf 7584194665)) (node (lf 3195205) (lf 9002893898167406329882) (lf 3195205) (lf 3195205)))) (node (node (node (lf 14295670937) (lf 3187075) (lf 9224471005331995918372) (lf 14295670937)) (node (lf 16980091067) (lf 9150512894450206359592) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 76974471397388) (lf 1794139) (lf 1794139)) (node (lf 9372063017957968232630) (lf 882782497342078988) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14966841503) (lf 8043699229632225706000) (lf 1098993765584617522) (lf 14966841503)) (node (lf 125358017413317) (lf 7600959373956556062766) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587355) (lf 909817295487451172) (lf 17114587355) (lf 17114587355)) (node (lf 9445872510601273245884) (lf 9224317869750525509644) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 90673421238059478307602444) (lf 7600878299267658596380) (lf 9003056054142271029322) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 9150485882748046737466) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 141303082745926) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 1062964968028782606) (lf 3440927) (lf 3440927))) (node (node (lf 12416622757) (lf 7600959365160463040542) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970954121427) (lf 9150666037728258162766) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7852679219) (lf 84667093172232) (lf 7852679219) (lf 7852679219)) (node (lf 3244363) (lf 8560235090792355086362) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 42333143965709) (lf 3473761) (lf 1044925280483065892) (lf 42333143965709)) (node (lf 3825639449) (lf 9371909846634584522782) (lf 3825639449) (lf 3825639449)) (node (lf 14295916741) (lf 9372026973210245202010) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867061) (lf 4697931784) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 6346382602065745772560) (lf 127550328717350) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 9297942734051098345516) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 127554154201102) (lf 138003676356811) (lf 138003676356811)) (node (lf 2056315) (lf 8707601870102859120652) (lf 2056315) (lf 2056315))) (node (node (lf 125906229469349) (lf 9297915701458217795608) (lf 7748542345840383574084) (lf 125906229469349)) (node (lf 128107668906181) (lf 9298140893534214635566) (lf 128107668906181) (lf 128107668906181)) (node (lf 1826977) (lf 141301337702438) (lf 1826977) (lf 1826977)) (node (lf 2105597) (lf 909817289648668686) (lf 2105597) (lf 2105597))) (node (node (lf 516143) (lf 8855401011470265925660) (lf 516143) (lf 516143)) (node (lf 5302181903) (lf 9372062984415078187066) (lf 5302181903) (lf 5302181903)) (node (lf 68726792233005) (lf 1098993766457311314) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309867) (lf 8707601877799440515098) (lf 3309867) (lf 3309867)))) (node (node (node (lf 25840603766799) (lf 3244397) (lf 7748515306650433257508) (lf 25840603766799)) (node (lf 67624193450035) (lf 7822203205952626606120) (lf 67624193450035) (lf 67624193450035)) (node (lf 12618104422856315822150) (lf 17247092744) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9150688575524852891828) (lf 1044942872669356040) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120409073885339) (lf 8043492064049366286352) (lf 1126027458379579430) (lf 120409073885339)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 882794047985975322) (lf 6241869853) (lf 6241869853)) (node (lf 139105067163867) (lf 1044912086343630860) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 31338833174537) (lf 6862900449926877265948) (lf 9224471022924181962820) (lf 31338833174537)) (node (lf 1053962173398221003) (lf 9371909858729212428340) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1990887) (lf 141302814277682) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 137447141064718) (lf 3293449) (lf 3293449))) (node (node (lf 7583703081) (lf 8855193846986918133790) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 9371927884122838220872) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368015970476) (lf 1126034058066739316) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3440955) (lf 909811792090644506) (lf 3440955) (lf 3440955)))) (node (node (node (lf 82209907429036952849072136) (lf 3277173) (lf 9002920925262728740900) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 7896107275837910876200) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 134151224066056) (lf 5973286937) (lf 5973286937)) (node (lf 140204444672231) (lf 1044950569250865160) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14832345229) (lf 9371756716550672252944) (lf 129749620408370) (lf 14832345229)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1098966830100152346) (lf 6376087639) (lf 6376087639)) (node (lf 68727329366109) (lf 1107962482066505740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 19998916652) (lf 7379472334386467536924) (lf 1099008059235991622) (lf 19998916652)) (node (lf 100344237589254090412032012) (lf 9298086854736732602422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 1157559257807093828) (lf 1908841) (lf 1908841)) (node (lf 3408153) (lf 111055641034766) (lf 3408153) (lf 3408153))) (node (node (lf 3959873587) (lf 8043591150937750011934) (lf 3959873587) (lf 3959873587)) (node (lf 63227757764691) (lf 9150666036628746534988) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279994892218925104) (lf 4697735176) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342661) (lf 945840589646643226) (lf 3342661) (lf 3342661)))) (node (node (node (lf 14228553880) (lf 3375485) (lf 111055640870950) (lf 14228553880)) (node (lf 12684992669) (lf 8855392010868080934952) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195851) (lf 1157540562351046668) (lf 67626341195851) (lf 67626341195851)) (node (lf 2039929) (lf 1044912086343335948) (lf 2039929) (lf 2039929))) (node (node (lf 270365) (lf 8855391997673941401616) (lf 1099005860212703282) (lf 270365)) (node (lf 1468220762757857351) (lf 9371846805035894243374) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 1157554857613033508) (lf 14967038111) (lf 14967038111)) (node (lf 8523800671) (lf 9224434963340837355532) (lf 8523800671) (lf 8523800671))) (node (node (lf 103915460010125) (lf 7379535384781250838556) (lf 9224434997425697816650) (lf 103915460010125)) (node (lf 130305886822541) (lf 8855364999165921312826) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 141304022384710) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178789) (lf 1062977062656868366) (lf 3178789) (lf 3178789))) (node (node (lf 16443154597) (lf 9298059819944828796958) (lf 16443154597) (lf 16443154597)) (node (lf 133055538446547) (lf 9372081009808703979598) (lf 133055538446547) (lf 133055538446547)) (node (lf 8255332435) (lf 1062934181702746120) (lf 8255332435) (lf 8255332435)) (node (lf 3490125) (lf 9224317877447106904090) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1207006483456327693) (lf 3162467) (lf 1125990074983694372) (lf 1207006483456327693)) (node (lf 8120639513) (lf 9371927861033094037534) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 9372063014101892137072) (lf 16443449557) (lf 16443449557)) (node (lf 13724936103172250681396) (lf 135247849373704) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 2080612379) (lf 7379400270195359711248) (lf 137447141326886) (lf 2080612379)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 120410684874907) (lf 141303619682318) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732068443) (lf 882782497342275596) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 125356406538405) (lf 7600959361861928157208) (lf 9076707919149887209540) (lf 125356406538405)) (node (lf 127557845983428) (lf 9372026949020989390894) (lf 127557845983428) (lf 127557845983428)) (node (lf 1810593) (lf 141303619682342) (lf 1810593) (lf 1810593)) (node (lf 3219847) (lf 1098968476816801806) (lf 3219847) (lf 3219847))) (node (node (lf 12752126127) (lf 9298140883638609985564) (lf 12752126127) (lf 12752126127)) (node (lf 13960339658) (lf 9371864833728054919240) (lf 13960339658) (lf 13960339658)) (node (lf 1639378441399271468) (lf 1126015366369067090) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3506477) (lf 84665751093274) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1215997190170869775) (lf 3244399) (lf 9076680879959936892964) (lf 1215997190170869775)) (node (lf 8254873651) (lf 9297942731852075089960) (lf 8254873651) (lf 8254873651)) (node (lf 14967038163) (lf 107762944606216) (lf 14967038163) (lf 14967038163)) (node (lf 69827109511283) (lf 111055641034760) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 981886983952629915) (lf 7600815242275805528080) (lf 1126035154961088550) (lf 981886983952629915)) (node (lf 2105535) (lf 9371873825534146887724) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 909815645750247450) (lf 8389369933) (lf 8389369933)) (node (lf 138005018534075) (lf 1125976880844259340) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 89464347826477860678565896) (lf 8043492070646436053020) (lf 1062960569982206022) (lf 89464347826477860678565896)) (node (lf 128657491869899) (lf 9298239976024551850036) (lf 128657491869899) (lf 128657491869899)) (node (lf 16443580645) (lf 141303753916466) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 115454224252942) (lf 3293453) (lf 3293453))) (node (node (lf 11879686313) (lf 8043555122140730982430) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 9298276015816687157320) (lf 14027448521) (lf 14027448521)) (node (lf 8523751471) (lf 76966753566728) (lf 8523751471) (lf 8523751471)) (node (lf 3375425) (lf 1098962979258777626) (lf 3375425) (lf 3375425)))) (node (node (node (lf 936845490254913676) (lf 3252619) (lf 8707809048879858073636) (lf 936845490254913676)) (node (lf 4094074909) (lf 9298059825442386935848) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 137449758998536) (lf 16711885015) (lf 16711885015)) (node (lf 136905775440055) (lf 1062977062656868360) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 52228882915343) (lf 8043618164838932889616) (lf 945866977925742642) (lf 52228882915343)) (node (lf 178126521434181) (lf 7379535394676855488558) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 1157562553523453978) (lf 6376054863) (lf 6376054863)) (node (lf 114852675792889672121417788) (lf 8707773006888699510796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7315267629) (lf 9371720694350722990108) (lf 1126034055449444422) (lf 7315267629)) (node (lf 114912724082829) (lf 9371900852629469298742) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 141300800766022) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 135247849635854) (lf 3375389) (lf 3375389))) (node (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 63228026216531) (lf 9372062994310682837068) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011597586608) (lf 129749619949576) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3260743) (lf 1107970178647900186) (lf 3260743) (lf 3260743)))) (node (node (node (lf 14429708441) (lf 3473789) (lf 134148203626534) (lf 14429708441)) (node (lf 4228341815) (lf 8855401018067335692328) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 88521021014030) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528305946681) (lf 6051225687487578062860) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319069) (lf 9371927853336512643088) (lf 1108015258624950322) (lf 1319069)) (node (lf 1646665) (lf 7822347324439237607470) (lf 1646665) (lf 1646665)) (node (lf 9371950412022486253726) (lf 1157562554194542628) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578889919) (lf 84664945688590) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 846773498580074636) (lf 9371783744745506291740) (lf 8707908153360427843666) (lf 846773498580074636)) (node (lf 8707800064226900869260) (lf 8043744288718243676218) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 1157554860163170378) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309861) (lf 1108015258624950286) (lf 3309861) (lf 3309861))) (node (node (lf 65424767508519) (lf 8043708244528061857822) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 9298239993616737894484) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 90162503909384) (lf 16846332147) (lf 16846332147)) (node (lf 3424597) (lf 9224416956638909235226) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 40133852274697) (lf 3424599) (lf 9224470999834437779482) (lf 40133852274697)) (node (lf 16577454263) (lf 8043735266125826129950) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 9371927891819419615318) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 945846087204503560) (lf 2007157) (lf 2007157))) (node (node (lf 1761439) (lf 3408255) (lf 945863679390810150) (lf 1761439)) (node (lf 4228309023) (lf 9371927866530652176424) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 17247387662) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 7748326142271943819276) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 5829873772398985314328) (lf 909834881834991684) (lf 1315079681447624741)) (node (lf 57729796874311) (lf 9298086850338686091310) (lf 57729796874311) (lf 57729796874311)) (node (lf 729169) (lf 10805100582) (lf 729169) (lf 729169)) (node (lf 1153061708849987774) (lf 1062934181702746126) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8707709976289488437388) (lf 7822347314543632957468) (lf 9076897078030818508882) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 9150566947541339553850) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 1157552661676752978) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 738675003834531866) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112711552868493) (lf 3342691) (lf 1044925280483164196) (lf 112711552868493)) (node (lf 12416622745) (lf 9372062969021915398174) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 141300398063649) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 115454224252936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 50031738724379) (lf 8855139796094808195088) (lf 1107996566926999590) (lf 50031738724379)) (node (lf 516145) (lf 8855274919476792344620) (lf 516145) (lf 516145)) (node (lf 9224371956933029675162) (lf 88521021112346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243499579) (lf 1062926485121449996) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 161631833489447) (lf 8855419023669752184856) (lf 9224317900536851087428) (lf 161631833489447)) (node (lf 181424653697099) (lf 7527172400960118521908) (lf 181424653697099) (lf 181424653697099)) (node (lf 1712289) (lf 10805100594) (lf 1712289) (lf 1712289)) (node (lf 3449251) (lf 4697931790) (lf 3449251) (lf 3449251))) (node (node (lf 1450033) (lf 9372062967922403770396) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 8855392028460266979400) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091565) (lf 1157560359734657128) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424565) (lf 1044919782924927002) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9346855575561) (lf 3408241) (lf 1062939679261245476) (lf 9346855575561)) (node (lf 104466222637210) (lf 9297978760649094119464) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401673) (lf 141300800765960) (lf 5973401673) (lf 5973401673)) (node (lf 69826975260727) (lf 135247849635848) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 51129237069837) (lf 8043555114444149587984) (lf 1062957271447273522) (lf 51129237069837)) (node (lf 1515697) (lf 9372026947921477763116) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 1157540563290570778) (lf 16980353243) (lf 16980353243)) (node (lf 9372081034554964132026) (lf 9002893890470824935436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 127555161366692) (lf 6715371533333206204444) (lf 1062964968028782662) (lf 127555161366692)) (node (lf 59928551710789) (lf 9371783759039157452854) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 1157536168062566468) (lf 15906676901) (lf 15906676901)) (node (lf 3326223) (lf 137447141163022) (lf 3326223) (lf 3326223))) (node (node (lf 16174686353) (lf 7600842271570151194654) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 9298086866831360507980) (lf 14027432081) (lf 14027432081)) (node (lf 201218144714798) (lf 945832893064773640) (lf 201218144714798) (lf 201218144714798)) (node (lf 3522881) (lf 7748515301152875118618) (lf 3522881) (lf 3522881)))) (node (node (node (lf 679987) (lf 3449251) (lf 9003074047650059616292) (lf 679987)) (node (lf 12685107381) (lf 7822347321140702724136) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 141296639721484) (lf 16711885001) (lf 16711885001)) (node (lf 140204310192311) (lf 738667307118739468) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613844549646) (lf 8043681215233716191248) (lf 1126010965704917042) (lf 10551960982613844549646)) (node (lf 125908377247941) (lf 9150422825756193669166) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 90164651393057) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131196) (lf 8707809035685718540300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7315365933) (lf 6862999529118679597084) (lf 9076743951245441122378) (lf 7315365933)) (node (lf 121509793849485) (lf 7527172404258653405242) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404841) (lf 127554154201158) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 1107996566926999566) (lf 3522845) (lf 3522845))) (node (node (lf 93091568025198314593337380) (lf 8855274911780210950174) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410953392339) (lf 9298122896727891165262) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986913395) (lf 84664945688584) (lf 7986913395) (lf 7986913395)) (node (lf 3539273) (lf 9002920919765170602010) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1188989886728962057) (lf 3375457) (lf 90164651409444) (lf 1188989886728962057)) (node (lf 3825655833) (lf 8043744273325080887326) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206611) (lf 9372081014206750490710) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329415221) (lf 1125990074983677960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1253401) (lf 5756068777307456864272) (lf 1126007667169984550) (lf 1253401)) (node (lf 8523341855) (lf 9372080988917983051816) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 141300800765966) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854497302812229816) (lf 738667309400621068) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315079681447624741) (lf 9297870665461944008728) (lf 1098986069003124804) (lf 1315079681447624741)) (node (lf 99135754527527676485877768) (lf 9150548926545760272430) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827033) (lf 115454224154657) (lf 1827033) (lf 1827033)) (node (lf 1056889) (lf 90163309215758) (lf 1056889) (lf 1056889))) (node (node (lf 4228243495) (lf 7896161312436369653788) (lf 9224480049914646020200) (lf 4228243495)) (node (lf 43435743043599) (lf 9298239979323086733370) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 1157554860700041298) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162411) (lf 7453223280784909303834) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112161729937549) (lf 3309929) (lf 1125990074983792676) (lf 112161729937549)) (node (lf 16711622809) (lf 6862972514117985091624) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 88520081375240) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618513108) (lf 135247849472008) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107389979) (lf 6198817656675055681552) (lf 1098993765584617510) (lf 6107389979)) (node (lf 466993) (lf 9298059827641410191404) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 88521021210650) (lf 6241869909) (lf 6241869909)) (node (lf 13946306040905085960250) (lf 76970511974412) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 22542605918217) (lf 6346391615862070296604) (lf 9224416979728653418564) (lf 22542605918217)) (node (lf 129206509478091) (lf 9371873829932193398836) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925349) (lf 115459526115378) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 129749620146190) (lf 3383707) (lf 3383707))) (node (node (lf 3288702993) (lf 7600815249972386922526) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 9150548940839411433544) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167116) (lf 1157562559026380908) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522871) (lf 1125984577425555482) (lf 3522871) (lf 3522871)))) (node (node (node (lf 44531361898505) (lf 3506545) (lf 7748542328248197529636) (lf 44531361898505)) (node (lf 137451571470490) (lf 9371783751342576058408) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901717) (lf 141302814277640) (lf 8120901717) (lf 8120901717)) (node (lf 13798732086666477846582) (lf 1098989367538040840) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10478164998020239958028) (lf 7600842263873569800208) (lf 111055641034802) (lf 10478164998020239958028)) (node (lf 2105521) (lf 7600878309163263246382) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 1062938033081122842) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084845) (lf 1044912086343794700) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959808045) (lf 8043537106642709839900) (lf 1062977062656868422) (lf 3959808045)) (node (lf 59929625468997) (lf 7822347328837284118582) (lf 59929625468997) (lf 59929625468997)) (node (lf 9003074085041038983332) (lf 1157552660737228868) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490065) (lf 1098986069003108366) (lf 3490065) (lf 3490065))) (node (node (lf 3959857203) (lf 9297942726354516951070) (lf 3959857203) (lf 3959857203)) (node (lf 8855378520966094717072) (lf 9371909871923351961676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584194641) (lf 90162369511432) (lf 7584194641) (lf 7584194641)) (node (lf 3227973) (lf 9076680874462378754074) (lf 3227973) (lf 3227973)))) (node (node (node (lf 14295670941) (lf 3219847) (lf 9224480012531250675748) (lf 14295670941)) (node (lf 12685058221) (lf 9298086847040151207976) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278219) (lf 141296639983628) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 76970511679500) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 999903581619609754) (lf 9371864802941729341456) (lf 1108000964973576242) (lf 999903581619609754)) (node (lf 125358554284229) (lf 8855337970971087274030) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967070879) (lf 1157536165915082788) (lf 14967070879) (lf 14967070879)) (node (lf 2089087) (lf 8707908114877520871436) (lf 2089087) (lf 2089087))) (node (node (lf 97318390243469) (lf 7822239228152575868956) (lf 9224416983027188301898) (lf 97318390243469)) (node (lf 130306155323533) (lf 9298059835337991585850) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 141303619682374) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473695) (lf 1098993765584617486) (lf 3473695) (lf 3473695))) (node (node (lf 16443187381) (lf 7896107270340352737310) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 9298239990318203011150) (lf 119861130461395) (lf 119861130461395)) (node (lf 8255365235) (lf 909811792090447880) (lf 8255365235) (lf 8255365235)) (node (lf 3293515) (lf 8707809043382299934746) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 42334217707533) (lf 3490145) (lf 1062939679260983332) (lf 42334217707533)) (node (lf 8120639541) (lf 8855419026968287068190) (lf 8120639541) (lf 8120639541)) (node (lf 16443416787) (lf 9298276025712291807322) (lf 16443416787) (lf 16443416787)) (node (lf 66528305913909) (lf 111055640772616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515673) (lf 6420169578360718196752) (lf 129749620408358) (lf 1515673)) (node (lf 17114325179) (lf 9371729710346070769708) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 141302814277646) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979507) (lf 9076536751577721241612) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 125906229502117) (lf 7600842268271616311320) (lf 8560199085085080240196) (lf 125906229502117)) (node (lf 1044953874766045380) (lf 9371927869829187059758) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810649) (lf 141302814277670) (lf 1810649) (lf 1810649)) (node (lf 2105593) (lf 945846087204503566) (lf 2105593) (lf 2105593))) (node (node (lf 385039) (lf 9298122869240100470812) (lf 385039) (lf 385039)) (node (lf 6375989263) (lf 8855355999663247949896) (lf 6375989263) (lf 6375989263)) (node (lf 1639378441600868428) (lf 1157559258746617938) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3326251) (lf 9002749782979330211866) (lf 3326251) (lf 3326251)))) (node (node (node (lf 43432789811215) (lf 3309933) (lf 8560172045895129923620) (lf 43432789811215)) (node (lf 4228341787) (lf 7895990182247599030312) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415315) (lf 88521021014024) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298262528114529304756) (lf 1062957271447273480) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120409073901723) (lf 8855148803294062952464) (lf 1126029657402867750) (lf 120409073901723)) (node (lf 1564857) (lf 7896134299634698403884) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 1157532866709061658) (lf 6241820749) (lf 6241820749)) (node (lf 139105067032763) (lf 1062926485121548300) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727112241161) (lf 7600770212876601507868) (lf 9224480030123436720196) (lf 57727112241161)) (node (lf 119860593524939) (lf 8855419039062914973748) (lf 119860593524939) (lf 119860593524939)) (node (lf 1990891) (lf 129753177489458) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 107756703334414) (lf 3326217) (lf 3326217))) (node (node (lf 7583703057) (lf 9297915704756752678942) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 9150666034429723279432) (lf 5436416017) (lf 5436416017)) (node (lf 9298226494919463764140) (lf 1157562559563251828) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473723) (lf 945840589646479386) (lf 3473723) (lf 3473723)))) (node (node (node (lf 82209907429036952849055752) (lf 3309941) (lf 9076707901557701165092) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 8043681228427855724584) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 141303619682312) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672215) (lf 1062964968028782600) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615939724) (lf 9371765723749927010320) (lf 134148203790386) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 9150404811357684154414) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 1157559254988521498) (lf 6376087631) (lf 6376087631)) (node (lf 68727329366077) (lf 1125976880844423180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 19998916654) (lf 7527046286976412385308) (lf 1108015258624950342) (lf 19998916654)) (node (lf 100344827939109294114897932) (lf 9371873831031705026614) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 1157560357318737988) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 115454224416782) (lf 3424537) (lf 3424537))) (node (node (lf 7717969971) (lf 7379517371482252951582) (lf 7717969971) (lf 7717969971)) (node (lf 63228026200147) (lf 9298239989218691383372) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507057856721) (lf 111055640576008) (lf 132507057856721) (lf 132507057856721)) (node (lf 3162439) (lf 1044919782925189146) (lf 3162439) (lf 3162439)))) (node (node (node (lf 14228553884) (lf 3391869) (lf 115454224252966) (lf 14228553884)) (node (lf 16980091053) (lf 9298113868637915480104) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 1157554856002420748) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393833) (lf 1062926485121253388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270361) (lf 9298113855443775946768) (lf 1108013059601662002) (lf 270361)) (node (lf 179225630408775) (lf 8855355985369596788782) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587343) (lf 1157559255659610148) (lf 17114587343) (lf 17114587343)) (node (lf 8523800639) (lf 9076897039547911536652) (lf 8523800639) (lf 8523800639))) (node (node (lf 130304812884133) (lf 7527109337371195686940) (lf 9076897073632771997770) (lf 130304812884133)) (node (lf 130306960629901) (lf 9371873833230728282170) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835670185) (lf 1157540566511796298) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195173) (lf 1108013059601661966) (lf 3195173) (lf 3195173))) (node (node (lf 1098981675520925860) (lf 8043699237328807100446) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 9298122900026426048596) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 1098962979258581000) (lf 8255332403) (lf 8255332403)) (node (lf 3277139) (lf 8707908122574102265882) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1207006484530069517) (lf 3195235) (lf 882795691481907236) (lf 1207006484530069517)) (node (lf 12416639157) (lf 9150666011339979096094) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 9372081028500401651824) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724918087124272185396) (lf 137447141064712) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 32437673631771) (lf 7526974222785304559632) (lf 945866977925742630) (lf 32437673631771)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855771) (lf 141303753916430) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732068411) (lf 76970511876108) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 125356406571173) (lf 9298059816646293913624) (lf 9224281871739832057924) (lf 125356406571173)) (node (lf 127557846040777) (lf 9372062977818008420398) (lf 127557846040777) (lf 127557846040777)) (node (lf 1777873) (lf 141303753916454) (lf 1777873) (lf 1777873)) (node (lf 3252619) (lf 1107975676205760526) (lf 3252619) (lf 3252619))) (node (node (lf 1441967) (lf 9371927859933582409756) (lf 1441967) (lf 1441967)) (node (lf 122059751022794) (lf 8855365006862502707272) (lf 122059751022794) (lf 122059751022794)) (node (lf 132507057873069) (lf 1157562557281550418) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195187) (lf 882790193923670042) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1216014782356914191) (lf 3285391) (lf 9224254832549881741348) (lf 1216014782356914191)) (node (lf 8254873627) (lf 9371729708147047514152) (lf 8254873627) (lf 8254873627)) (node (lf 16577650899) (lf 141300398063624) (lf 16577650899) (lf 16577650899)) (node (lf 69827109511255) (lf 115454224416776) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119859250954395) (lf 8855193839290336739344) (lf 107756837699634) (lf 119859250954395)) (node (lf 1548473) (lf 8855392013067104190508) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 1157536165243994138) (lf 6241755165) (lf 6241755165)) (node (lf 138004481663163) (lf 882782497476739084) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128104984289445) (lf 8855148809891132719132) (lf 1098989367538040902) (lf 128104984289445)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 137449758998578) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 127550328553486) (lf 3326221) (lf 3326221))) (node (node (lf 11879686289) (lf 9297933719155262193694) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9372062992111659581512) (lf 16174948559) (lf 16174948559)) (node (lf 7583948847) (lf 693631310173929480) (lf 7583948847) (lf 7583948847)) (node (lf 3408193) (lf 1107970178647736346) (lf 3408193) (lf 3408193)))) (node (node (node (lf 114361021759633) (lf 3277175) (lf 9002956954059747770404) (lf 114361021759633)) (node (lf 8389107765) (lf 9371846801737359360040) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 141304022384648) (lf 14564384921) (lf 14564384921)) (node (lf 136905775308983) (lf 1099005860212703240) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52231030431771) (lf 8855274904083629555728) (lf 1044946171204288562) (lf 52231030431771)) (node (lf 178126521466949) (lf 7527109347266800336942) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 90170758414372) (lf 8523604055) (lf 8523604055)) (node (lf 114852675792886373586534460) (lf 9002920912068589207564) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4094009381) (lf 7600842270470639566876) (lf 1126035154961088582) (lf 4094009381)) (node (lf 121509793849541) (lf 9371927874227233570870) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098120) (lf 115454224416801) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391773) (lf 945866977925742606) (lf 3391773) (lf 3391773))) (node (node (lf 33538661834789) (lf 9371765731446508404766) (lf 33538661834789) (lf 33538661834789)) (node (lf 6107619411) (lf 9372081008709192351820) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011597390000) (lf 134148203331592) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3293511) (lf 1125984577425817626) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1499289) (lf 3506557) (lf 135247849472038) (lf 1499289)) (node (lf 4228341807) (lf 9298122875837170237480) (lf 4228341807) (lf 4228341807)) (node (lf 104575551798932480008470554) (lf 90170758299662) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950943288) (lf 693631310979350540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319065) (lf 9298239956233342550032) (lf 1126029657402867762) (lf 1319065)) (node (lf 44535120453701) (lf 7896134300734210031662) (lf 44535120453701) (lf 44535120453701)) (node (lf 778333) (lf 8657453094) (lf 778333) (lf 778333)) (node (lf 140204578693311) (lf 84665750994958) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1062952877965025444) (lf 7896107269240841109532) (lf 9003056058540317540434) (lf 1062952877965025444)) (node (lf 8707854109071898132620) (lf 8855401027962940342330) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150634525732254580904) (lf 1157559258209747018) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326245) (lf 1126029657402867726) (lf 3326245) (lf 3326245))) (node (node (lf 34638307680295) (lf 8855364983772758523934) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045637) (lf 9372026969911710318676) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 90163309215752) (lf 16443662547) (lf 16443662547)) (node (lf 3473749) (lf 9003074042152501477402) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 40134926016521) (lf 3359067) (lf 9224480007033692536858) (lf 40134926016521)) (node (lf 135252682408119) (lf 8855392005370522796062) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771155) (lf 9298239994716249522262) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867123) (lf 1044925280483049480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905055) (lf 3441023) (lf 1044942872669356070) (lf 14429905055)) (node (lf 8523341879) (lf 9298239969427482083368) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439131) (lf 10805100558) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554777) (lf 8707556834106585333772) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 160531650773029) (lf 8043483061248158040088) (lf 945863679390826564) (lf 160531650773029)) (node (lf 44535120453641) (lf 9371873826633658515502) (lf 44535120453641) (lf 44535120453641)) (node (lf 729121) (lf 17247551526) (lf 729121) (lf 729121)) (node (lf 2105473) (lf 1107970178647539726) (lf 2105473) (lf 2105473))) (node (node (lf 1433647) (lf 7896134290838605381660) (lf 9224471030620763357266) (lf 1433647)) (node (lf 44535523106831) (lf 9298140900131284402234) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250187) (lf 1062964968028782625) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 738675004639838234) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112711552966797) (lf 3178857) (lf 1062939679261081636) (lf 112711552966797)) (node (lf 16711622837) (lf 9372080983420424912926) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 141300800765985) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641074869) (lf 127550328553480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3959676955) (lf 9150287701274697891856) (lf 1126010965704917030) (lf 3959676955)) (node (lf 499769) (lf 9371783753541599313964) (lf 499769) (lf 499769)) (node (lf 9224371956933029609626) (lf 84671052693530) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 67627683373115) (lf 1098955282677284876) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 161631833538599) (lf 9298239960631389061144) (lf 8707908145663846449220) (lf 161631833538599)) (node (lf 181425459003467) (lf 9371846808334429126708) (lf 181425459003467) (lf 181425459003467)) (node (lf 9445732885817342951584) (lf 17247551538) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3482023) (lf 111055640772622) (lf 3482023) (lf 3482023))) (node (node (lf 3288719401) (lf 9372080982320913285148) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 9298113886230101524552) (lf 5436465225) (lf 5436465225)) (node (lf 132507057627309) (lf 1157562558757945448) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506485) (lf 1062934181702844442) (lf 3506485) (lf 3506485)))) (node (node (node (lf 26939175854093) (lf 3441009) (lf 1098968476817080356) (lf 26939175854093)) (node (lf 137451705696443) (lf 9371765736944066543656) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 115459526115336) (lf 8120901719) (lf 8120901719)) (node (lf 65428660084791) (lf 945866977925742600) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10478164982626875817996) (lf 9297933711458680799248) (lf 1098986069003108402) (lf 10478164982626875817996)) (node (lf 1515681) (lf 9372062976718496792620) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 1044923634571608090) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 9224254819355742208012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 127555698237604) (lf 7379454319987958022172) (lf 1098993765584617542) (lf 127555698237604)) (node (lf 42336231399437) (lf 9298059833138968330294) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 945863684692525124) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 107756837699598) (lf 3408145) (lf 3408145))) (node (node (lf 32439284441139) (lf 8043564129339985739806) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 9371873843126332932172) (lf 16174948553) (lf 16174948553)) (node (lf 201219084238894) (lf 1062926485121237000) (lf 201219084238894) (lf 201219084238894)) (node (lf 3547567) (lf 8560172040397571784730) (lf 3547567) (lf 3547567)))) (node (node (node (lf 12147990681) (lf 3473785) (lf 9224434976534976888868) (lf 12147990681)) (node (lf 12685107373) (lf 7896134297435675148328) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 76969169657868) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957968363734) (lf 76968364195852) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12819095707) (lf 8855337954478412857360) (lf 1044950569250865202) (lf 12819095707)) (node (lf 1026937276964864197) (lf 9297996778346138517550) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070935) (lf 90168611094564) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513900345000124) (lf 9002956940865608237068) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7315234829) (lf 8043591149838238384156) (lf 9224317903835385970762) (lf 7315234829)) (node (lf 130305886871693) (lf 8043681238323460374586) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915977) (lf 141302814277702) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 1126010965704917006) (lf 3359007) (lf 3359007))) (node (node (lf 11363716799950966136882) (lf 9297996769550045495326) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 133605361361107) (lf 9371909873022863589454) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255348851) (lf 84665750994952) (lf 8255348851) (lf 8255348851)) (node (lf 3162443) (lf 9076707896060143026202) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1155085) (lf 3408225) (lf 909817289648685092) (lf 1155085)) (node (lf 8120639543) (lf 8855401012569777553438) (lf 8120639543) (lf 8120639543)) (node (lf 14832804051) (lf 9150666044325327929434) (lf 14832804051) (lf 14832804051)) (node (lf 64329148440629) (lf 3355754504) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1261056277933719577) (lf 6862873421732043227152) (lf 111055641034790) (lf 1261056277933719577)) (node (lf 12819325111) (lf 7600842279266732589100) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 115459526115342) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445854497302006923448) (lf 7748371178268217606156) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517413531813) (lf 7379454317788934766616) (lf 1107993268392083524) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 9298122879135705120814) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827025) (lf 115459526115366) (lf 1827025) (lf 1827025)) (node (lf 1056881) (lf 882795691481792526) (lf 1056881) (lf 1056881))) (node (node (lf 3154436111) (lf 8855392004271011168284) (lf 9224480056511715786868) (lf 3154436111)) (node (lf 5302214671) (lf 9372026955618059157562) (lf 5302214671) (lf 5302214671)) (node (lf 68727060930605) (lf 1098993765584617505) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195179) (lf 7748371185964799000602) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112161730035853) (lf 3342697) (lf 882795691616272420) (lf 112161730035853)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 141296639508488) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513076) (lf 137447141163016) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 102815008792731) (lf 6862900443329807499280) (lf 1108000964973576230) (lf 102815008792731)) (node (lf 401441) (lf 9371846803936382615596) (lf 401441) (lf 401441)) (node (lf 6241869901) (lf 84671052791834) (lf 6241869901) (lf 6241869901)) (node (lf 140204713140467) (lf 909804095509250060) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 57727112241189) (lf 6641539521041959993372) (lf 9224434994127162933316) (lf 57727112241189)) (node (lf 129207314784459) (lf 8855392017465150701620) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990885) (lf 141301337702450) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 134148203528206) (lf 3178761) (lf 3178761))) (node (node (lf 7583703085) (lf 7895963155152276619294) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 9298122893429356281928) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167084) (lf 1108019659557224564) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359035) (lf 882790193923768346) (lf 3359035) (lf 3359035)))) (node (node (node (lf 44533509398537) (lf 3539313) (lf 8560199067492894195748) (lf 44533509398537)) (node (lf 137451705688218) (lf 7527172394363048755240) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385241) (lf 129753177489416) (lf 5973385241) (lf 5973385241)) (node (lf 13798705064518622036022) (lf 1107996566926999560) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10537361549) (lf 9297942718657935556624) (lf 115454224416818) (lf 10537361549)) (node (lf 2105505) (lf 7822239238048180518958) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 1062934183112704026) (lf 14832738461) (lf 14832738461)) (node (lf 68727732019293) (lf 1062926485121712140) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 163831125229612) (lf 9297915703657241051164) (lf 1099005860212703302) (lf 163831125229612)) (node (lf 59928551661581) (lf 7896134305132256542774) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 1062957275004371012) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 1107993268392067086) (lf 3522833) (lf 3522833))) (node (node (lf 63225878454323) (lf 9371729702649489375262) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728595) (lf 8855419052257054507084) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 2550251528) (lf 7584194609) (lf 7584194609)) (node (lf 3260741) (lf 9224254827052323602458) (lf 3260741) (lf 3260741)))) (node (node (node (lf 12080873624) (lf 3244411) (lf 107756703334438) (lf 12080873624)) (node (lf 12685058205) (lf 9371873823335123632168) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978123) (lf 909815644810723340) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372063017957162926262) (lf 909804095508955148) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1318945) (lf 9298086833846011674640) (lf 1126015363751493682) (lf 1318945)) (node (lf 125358554316997) (lf 9150485876150976970798) (lf 125358554316997) (lf 125358554316997)) (node (lf 14967038159) (lf 1157540563961659428) (lf 14967038159) (lf 14967038159)) (node (lf 8523833463) (lf 9076842996352382992396) (lf 8523833463) (lf 8523833463))) (node (node (lf 130304007577765) (lf 8855256896282189807644) (lf 9003074068540780544074) (lf 130304007577765)) (node (lf 130306960629957) (lf 8043699252721969889338) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 135250735710278) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 1108000964973576206) (lf 3490079) (lf 3490079))) (node (node (lf 12685058213) (lf 8043681222930297585694) (lf 12685058213) (lf 12685058213)) (node (lf 133055269994707) (lf 9372026966613175435342) (lf 133055269994707) (lf 133055269994707)) (node (lf 7986896979) (lf 945840589646282760) (lf 7986896979) (lf 7986896979)) (node (lf 3342667) (lf 9002956948562189631514) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 42334217805837) (lf 3514795) (lf 1098968476816818212) (lf 42334217805837)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 9372063002007264231514) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 115454224154632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1777817) (lf 6715317483540607893520) (lf 134148203790374) (lf 1777817)) (node (lf 12819292319) (lf 7527082324569524437036) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356763) (lf 129753177489422) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827377979483) (lf 9224110704167666089996) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 98967590600869) (lf 9371765728147973521432) (lf 8707773037675025088580) (lf 98967590600869)) (node (lf 118761216090308) (lf 9150666020136072118318) (lf 118761216090308) (lf 118761216090308)) (node (lf 1810641) (lf 141303082745894) (lf 1810641) (lf 1810641)) (node (lf 2105585) (lf 1044925280483049486) (lf 2105585) (lf 2105585))) (node (node (lf 3154436111) (lf 8855419025868775440412) (lf 3154436111) (lf 3154436111)) (node (lf 122059751022794) (lf 9150503904843137646664) (lf 122059751022794) (lf 122059751022794)) (node (lf 1639378441600868396) (lf 1108000965712068690) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3391789) (lf 9076536759274302636058) (lf 3391789) (lf 3391789)))) (node (node (node (lf 43433863553039) (lf 3162479) (lf 8707745998485074772004) (lf 43433863553039)) (node (lf 8254906427) (lf 8855220874082240544808) (lf 8254906427) (lf 8254906427)) (node (lf 14564384979) (lf 17247289352) (lf 14564384979) (lf 14564384979)) (node (lf 9298276040562678857908) (lf 1098986069003108360) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102265185861787) (lf 9297870661063897497616) (lf 1108019656671526950) (lf 102265185861787)) (node (lf 1564849) (lf 8855364991469339918380) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 88521021374490) (lf 8389369941) (lf 8389369941)) (node (lf 140204578791643) (lf 1098955282677383180) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 57727112224777) (lf 7822131141761518780444) (lf 945866977925742662) (lf 57727112224777)) (node (lf 128656686547147) (lf 9371927873127721943092) (lf 128656686547147) (lf 128656686547147)) (node (lf 133056612319460) (lf 141303082745906) (lf 133056612319460) (lf 133056612319460)) (node (lf 3178765) (lf 4698030094) (lf 3178765) (lf 3178765))) (node (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 9298239987019668127816) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007367613317292) (lf 1126035157578367094) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3506491) (lf 1044919782925025306) (lf 3506491) (lf 3506491)))) (node (node (node (lf 96767761850508) (lf 3342709) (lf 9224281854147646013476) (lf 96767761850508)) (node (lf 8389107771) (lf 8855337967672552390696) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 135250735710216) (lf 14564384981) (lf 14564384981)) (node (lf 140204444672183) (lf 1098993765584617480) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 7527109330774125920272) (lf 135247849635890) (lf 1302559)) (node (lf 1459212463857270853) (lf 9297978763947629002798) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 1107974029354909722) (lf 8523604059) (lf 8523604059)) (node (lf 114852675792889672658419804) (lf 7748542315054057996300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1417261) (lf 8043555121041219354652) (lf 1126029657402867782) (lf 1417261)) (node (lf 114912724082885) (lf 8855392018564662329398) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 1157562556342026308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 129749620408334) (lf 3490073) (lf 3490073))) (node (node (lf 7718002739) (lf 7600878300367170224158) (lf 7718002739) (lf 7718002739)) (node (lf 6107603027) (lf 9372026965513663807564) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 115454223958024) (lf 132507057856689) (lf 132507057856689)) (node (lf 3211591) (lf 1062934181703106586) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1302681) (lf 3416479) (lf 127550328553510) (lf 1302681)) (node (lf 16980091037) (lf 9371900844932887904296) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 1157559254048997388) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440295481) (lf 1107962482066046988) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 270353) (lf 9371900831738748370960) (lf 1126027458379579442) (lf 270353)) (node (lf 179226167279687) (lf 9298077843139431333934) (lf 179226167279687) (lf 179226167279687)) (node (lf 14966972575) (lf 1157560355171254308) (lf 14966972575) (lf 14966972575)) (node (lf 115457138711704186634616894) (lf 9224470992137856385036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 130303739076749) (lf 8043618171436002656284) (lf 9224471026222716846154) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 8043735281518988918842) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063176) (lf 1044946175029739594) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227941) (lf 1126027458379579406) (lf 3227941) (lf 3227941))) (node (node (lf 1499191) (lf 9371864810638310735902) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 9371909876321398472788) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 1107970178647539720) (lf 7718199347) (lf 7718199347)) (node (lf 3293523) (lf 9003056027753991962650) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1207006484530167821) (lf 3228003) (lf 90164651507748) (lf 1207006484530167821)) (node (lf 12416639145) (lf 9298239963929923944478) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 9372081032898448162936) (lf 14832804037) (lf 14832804037)) (node (lf 13724936101522781667380) (lf 107756703334408) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 50029859676187) (lf 7600761199080276983824) (lf 1044946171204288550) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 7527109346167288709164) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407790235) (lf 141304022384654) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727731871803) (lf 909804095509151756) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30239724216359) (lf 9371846792941266337816) (lf 8560235113882099269700) (lf 30239724216359)) (node (lf 1044953874766045380) (lf 9372080992216517935150) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2105561) (lf 141304022384678) (lf 2105561) (lf 2105561)) (node (lf 3318163) (lf 1125990074983677966) (lf 3318163) (lf 3318163))) (node (node (lf 12752126127) (lf 9150666010240467468316) (lf 12752126127) (lf 12752126127)) (node (lf 14899871951) (lf 9150512912042392404040) (lf 14899871951) (lf 14899871951)) (node (lf 139104127639757) (lf 1157554862176436328) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277107) (lf 84667093270554) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1216014783430656015) (lf 3309935) (lf 909817289648947236) (lf 1216014783430656015)) (node (lf 94905178124558541550665754) (lf 7379517376979811090472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577716439) (lf 10805100552) (lf 16577716439) (lf 16577716439)) (node (lf 69827109511223) (lf 127550328717320) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119859250970779) (lf 6862963493724590800912) (lf 909834881834975282) (lf 119859250970779)) (node (lf 1548465) (lf 9298113870836938735660) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 945840589646340122) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034555501134042) (lf 7453367388276404027404) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 128105521160357) (lf 9150296715071022415900) (lf 1107996566926999622) (lf 128105521160357)) (node (lf 44535388921925) (lf 9372062981116543303732) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241445) (lf 141304022384690) (lf 15638241445) (lf 15638241445)) (node (lf 3211535) (lf 129749620244494) (lf 3211535) (lf 3211535))) (node (node (lf 16174686381) (lf 6641611579735509680158) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 9372081006510169096264) (lf 14027448465) (lf 14027448465)) (node (lf 8523472943) (lf 76968364179464) (lf 8523472943) (lf 8523472943)) (node (lf 3440961) (lf 1125984577425653786) (lf 3440961) (lf 3440961)))) (node (node (node (lf 936845490254913676) (lf 3309943) (lf 9076743930354720194596) (lf 936845490254913676)) (node (lf 4094009373) (lf 8855355982071061905448) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 88520081391628) (lf 14564368585) (lf 14564368585)) (node (lf 135805995245751) (lf 1099008059235991560) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960966121102983182) (lf 9297996761853464100880) (lf 1062960569982206002) (lf 10551960966121102983182)) (node (lf 117111747322053) (lf 7600896323561772761134) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 141298250432548) (lf 6376054815) (lf 6376054815)) (node (lf 139105067245805) (lf 9076707888363561631756) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3020201997) (lf 7822203199355556839452) (lf 8560235117180634153034) (lf 3020201997)) (node (lf 130305886871749) (lf 9372026953419035902006) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551554600) (lf 115459526115398) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440925) (lf 1044946171204288526) (lf 3440925) (lf 3440925))) (node (node (lf 64324987412517) (lf 7379535385880762466334) (lf 64324987412517) (lf 64324987412517)) (node (lf 7718232147) (lf 8855392031758801862734) (lf 7718232147) (lf 7718232147)) (node (lf 1153054011328954544) (lf 135247849177096) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342663) (lf 7748542322750639390746) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1761433) (lf 3539325) (lf 137447141163046) (lf 1761433)) (node (lf 4228341791) (lf 9371909852132142661672) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 10804838414) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 693631311784656908) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 9372026932528314974224) (lf 1108019656671526962) (lf 1319057)) (node (lf 48933166964805) (lf 8043708253324154880046) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 17247387686) (lf 778329) (lf 778329)) (node (lf 1153061709118619870) (lf 882790193923571726) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1062946280693858444) (lf 9371846795140289593372) (lf 9224416987425234813010) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 9298122885732774887482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579047833768) (lf 1157560357721391178) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162407) (lf 1108019656671526926) (lf 3162407) (lf 3162407))) (node (node (lf 65424633258023) (lf 9298086841542593069086) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544200349672429731908) (lf 9372062998708729348180) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846348531) (lf 882795691481792520) (lf 16846348531) (lf 16846348531)) (node (lf 3490133) (lf 9076861018447473901594) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 40134926082057) (lf 3539291) (lf 90163309232164) (lf 40134926082057)) (node (lf 3825655861) (lf 9298113863140357341214) (lf 3825655861) (lf 3825655861)) (node (lf 14564368595) (lf 9372026971011221946454) (lf 14564368595) (lf 14564368595)) (node (lf 66528306159669) (lf 1062939679260966920) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1761463) (lf 3506559) (lf 1062957271447273510) (lf 1761463)) (node (lf 4228243487) (lf 9372026945722454507560) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 17247551502) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238745) (lf 738667307253137420) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 160532187643941) (lf 6420178589958019465240) (lf 1044942872669372484) (lf 160532187643941)) (node (lf 57729259986953) (lf 9298113871936450363438) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 111061479538726) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056895) (lf 1125984577425457166) (lf 1056895) (lf 1056895))) (node (node (lf 3288719399) (lf 8855364982673246896156) (lf 9224480037820018114642) (lf 3288719399)) (node (lf 52232104534087) (lf 9371927876426256826426) (lf 52232104534087) (lf 52232104534087)) (node (lf 137454793089226) (lf 1062964971585765458) (lf 137454793089226) (lf 137454793089226)) (node (lf 3424553) (lf 7231862351899992031258) (lf 3424553) (lf 3424553)))) (node (node (node (lf 94568470151309) (lf 3211625) (lf 1098968476816916516) (lf 94568470151309)) (node (lf 12416524441) (lf 7379472340983537303592) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254355) (lf 141302814277665) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664330421) (lf 129749620244488) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6107160603) (lf 9297861653864642740240) (lf 1044950569250865190) (lf 6107160603)) (node (lf 499745) (lf 7527172396562072010796) (lf 499745) (lf 499745)) (node (lf 9224362949183415074970) (lf 141297579245594) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13946306041455445950554) (lf 1125976880844161036) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 1384489) (lf 9372026936926361485336) (lf 9003056050843736145988) (lf 1384489)) (node (lf 181425459019851) (lf 9371864822732938641460) (lf 181425459019851) (lf 181425459019851)) (node (lf 2900082) (lf 111061479538738) (lf 2900082) (lf 2900082)) (node (lf 3514795) (lf 115454224154638) (lf 3514795) (lf 3514795))) (node (node (lf 3288719377) (lf 6420223629252828135454) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 9371900862525073948744) (lf 7583965263) (lf 7583965263)) (node (lf 130307497500845) (lf 1157559260491448428) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359031) (lf 1098962979258679322) (lf 3359031) (lf 3359031)))) (node (node (node (lf 44531361898509) (lf 3457393) (lf 1107975676206039076) (lf 44531361898509)) (node (lf 1126004373065261210) (lf 8043618178033072422952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 141301337702408) (lf 5973401625) (lf 5973401625)) (node (lf 69826975031351) (lf 1044946171204288520) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958042) (lf 9371720687753653223440) (lf 1107993268392067122) (lf 10478164998020239958042)) (node (lf 2105529) (lf 9371756733043346669614) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 1157552657918656538) (lf 14832804045) (lf 14832804045)) (node (lf 9372076526007534436538) (lf 909804095509413900) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 127555698294953) (lf 7600815248872875294748) (lf 1108000964973576262) (lf 127555698294953)) (node (lf 59929625469003) (lf 9371846809433940754486) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443547813) (lf 1157540566109143108) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 945863679390810126) (lf 3440913) (lf 3440913))) (node (node (lf 3691421747) (lf 8855220868584682405918) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 9371900864724097204300) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1125976880843948040) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 8707745992987516633114) (lf 3178821) (lf 3178821)))) (node (node (node (lf 14295474329) (lf 3506553) (lf 9076897052742051069988) (lf 14295474329)) (node (lf 12685107357) (lf 8855364989270316662824) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 88520081686540) (lf 16711884953) (lf 16711884953)) (node (lf 9372063017957968363702) (lf 76969169502220) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14966579355) (lf 9371846788543219826704) (lf 1062964968028782642) (lf 14966579355)) (node (lf 116561924391109) (lf 9371783754641110941742) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070927) (lf 141298250596388) (lf 14967070927) (lf 14967070927)) (node (lf 9445872513899808129212) (lf 9076743917160580661260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 59926403915789) (lf 7379517370382741323804) (lf 8707908148962381332554) (lf 59926403915789)) (node (lf 130306155323589) (lf 8855337977568157040698) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 129753177489478) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 1044950569250865166) (lf 3408159) (lf 3408159))) (node (node (lf 11363716799950966136868) (lf 9371783745845017919518) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133605361377491) (lf 9371927887421373104206) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 882790193923571720) (lf 7852679251) (lf 7852679251)) (node (lf 3195211) (lf 9224281848650087874586) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 24740957921293) (lf 3440993) (lf 945846087204519972) (lf 24740957921293)) (node (lf 3825639465) (lf 9298122870339612098590) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319301) (lf 9298239996915272777818) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 107756703236104) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028833030774792) (lf 5829873768000938803216) (lf 115454224416806) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 8855220876281263800364) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 141301337702414) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445854496202495295672) (lf 8560027917512914272268) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125905692598437) (lf 8855193843688383250456) (lf 1126007667170000964) (lf 125905692598437)) (node (lf 128107132035269) (lf 9371909855430677545006) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105567) (lf 115457378631718) (lf 2105567) (lf 2105567)) (node (lf 2105599) (lf 90164651393038) (lf 2105599) (lf 2105599))) (node (node (lf 385063) (lf 9371900838335818137628) (lf 385063) (lf 385063)) (node (lf 6375989319) (lf 9298276008120105762874) (lf 6375989319) (lf 6375989319)) (node (lf 62129722466349) (lf 1098993768604794962) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244331) (lf 8560027925209495666714) (lf 3244331) (lf 3244331)))) (node (node (node (lf 918828892453732493) (lf 3178861) (lf 7453367401470543560740) (lf 918828892453732493)) (node (lf 4094124083) (lf 7600842277067709333544) (lf 4094124083) (lf 4094124083)) (node (lf 12618104422856315822162) (lf 10804641800) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9298276040563618382004) (lf 945863679390810120) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 120407194837147) (lf 7379409277394614468624) (lf 1126015363751493670) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 7600977387255553949740) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 141297579343898) (lf 8389369947) (lf 8389369947)) (node (lf 140204713140459) (lf 945832893065084940) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 26940786663433) (lf 6715326497336932417564) (lf 9076897070334237114436) (lf 26940786663433)) (node (lf 129207314800843) (lf 9371900851529957670964) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925351) (lf 127554154201138) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 135247849373710) (lf 3211529) (lf 3211529))) (node (node (lf 3288670225) (lf 8043537107742221467678) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9371909869724328706120) (lf 5436448785) (lf 5436448785)) (node (lf 8855504637150434525356) (lf 1157560360539963508) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391803) (lf 84667093368858) (lf 3391803) (lf 3391803)))) (node (node (node (lf 82209907429036952849072140) (lf 3178869) (lf 8707773020082839044132) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 7600959370658021179432) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 141303082745864) (lf 8120901705) (lf 8120901705)) (node (lf 13798732086116386258998) (lf 1126010965704917000) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 121506572230797) (lf 6862999522521609830416) (lf 127550328717362) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 7896026214343152943150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 1157554856941944858) (lf 1826911) (lf 1826911)) (node (lf 68727732019261) (lf 1098955282677547020) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 19998818348) (lf 9371702679952213475356) (lf 1108013059601662022) (lf 19998818348)) (node (lf 100344827939109294114947140) (lf 9150512902146787754038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16510681319) (lf 1157554859760517188) (lf 16510681319) (lf 16510681319)) (node (lf 3375385) (lf 1126007667169984526) (lf 3375385) (lf 3375385))) (node (node (lf 7717953587) (lf 6862999530218191224862) (lf 7717953587) (lf 7717953587)) (node (lf 50033618231379) (lf 9371927886321861476428) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 3355557896) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293509) (lf 909811792090808346) (lf 3293509) (lf 3293509)))) (node (node (node (lf 14228357272) (lf 3277179) (lf 4698030118) (lf 14228357272)) (node (lf 16980091061) (lf 7896161319033439420456) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195859) (lf 945844441829752844) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372058511608756486326) (lf 945832893064790028) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270367) (lf 9371873810140984098832) (lf 1062977062656868402) (lf 270367)) (node (lf 47834058006599) (lf 9298059828740921819182) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 1157552658589745188) (lf 17114587351) (lf 17114587351)) (node (lf 69827243728959) (lf 9076861010750892507148) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 130304007577741) (lf 9371765730346996776988) (lf 9076861044835752968266) (lf 130304007577741)) (node (lf 121509793800333) (lf 9371864826031473524794) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 141303753916486) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522847) (lf 1126015363751493646) (lf 3522847) (lf 3522847))) (node (node (lf 16443220149) (lf 8855337962174994251806) (lf 16443220149) (lf 16443220149)) (node (lf 133055538430163) (lf 9372062995410194464846) (lf 133055538430163) (lf 133055538430163)) (node (lf 7986896947) (lf 1044919782924828680) (lf 7986896947) (lf 7986896947)) (node (lf 3391821) (lf 9076743924857162055706) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1206988891270283277) (lf 3539297) (lf 1107975676205776932) (lf 1206988891270283277)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 9298276037806919712880) (lf 14564368581) (lf 14564368581)) (node (lf 13724936103172250681428) (lf 129749620146184) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1269787) (lf 6862891436130552741904) (lf 135247849635878) (lf 1269787)) (node (lf 17114325175) (lf 8855247897879028072492) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 141303082745870) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827377979451) (lf 76969169698828) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125355869667493) (lf 8043618169236979400728) (lf 9002920942854914785348) (lf 125355869667493)) (node (lf 127557309112516) (lf 9298239972726016966702) (lf 127557309112516) (lf 127557309112516)) (node (lf 2105565) (lf 134151224066086) (lf 2105565) (lf 2105565)) (node (lf 3187075) (lf 1062939679260966926) (lf 3187075) (lf 3187075))) (node (node (lf 12752126127) (lf 9150566931048665137180) (lf 12752126127) (lf 12752126127)) (node (lf 122059751022794) (lf 9298077857433082495048) (lf 122059751022794) (lf 122059751022794)) (node (lf 1639371844329504812) (lf 1157560358258262098) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3457325) (lf 9224110711864247484442) (lf 3457325) (lf 3457325)))) (node (node (node (lf 43433863667727) (lf 3211631) (lf 9002893903664964468772) (lf 43433863667727)) (node (lf 3959840795) (lf 9150368779262130241576) (lf 3959840795) (lf 3959840795)) (node (lf 135804653068499) (lf 10804936712) (lf 135804653068499) (lf 135804653068499)) (node (lf 2023543) (lf 1107993268392067080) (lf 2023543) (lf 2023543))) (node (node (lf 119857371906203) (lf 7379454313390888255504) (lf 1126034055449444390) (lf 119857371906203)) (node (lf 1564833) (lf 9298086849239174463532) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 141297579507738) (lf 6241820701) (lf 6241820701)) (node (lf 140204578660539) (lf 1107962482066341900) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89464347826477860678582280) (lf 7895918118056491204636) (lf 1044946171204288582) (lf 89464347826477860678582280)) (node (lf 128657491853515) (lf 9150666023434607001652) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906709733) (lf 141303619682354) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 111055640870926) (lf 3244301) (lf 3244301))) (node (node (lf 11879702697) (lf 7527046288075924013086) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 9372026963314640552008) (lf 14027448525) (lf 14027448525)) (node (lf 8523751503) (lf 1157562559697469558) (lf 8523751503) (lf 8523751503)) (node (lf 3350935) (lf 1062934181702942746) (lf 3350935) (lf 3350935)))) (node (node (node (lf 114359947894924) (lf 3211639) (lf 8560235096289913225252) (lf 114359947894924)) (node (lf 4094074925) (lf 9150485872852442087464) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 141303753916424) (lf 14564384969) (lf 14564384969)) (node (lf 136905775440087) (lf 1126015363751493640) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 34636696870927) (lf 7822257235954015617040) (lf 137447141326898) (lf 34636696870927)) (node (lf 178125984563269) (lf 9371765740242601426990) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 1125988427864424474) (lf 6376087583) (lf 6376087583)) (node (lf 114852675792889672658288700) (lf 8560199054298754662412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288703013) (lf 9297933718055750565916) (lf 1108019656671526982) (lf 3288703013)) (node (lf 130306155323595) (lf 9298113876334496874550) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129453998121) (lf 111061479538758) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 134148203790350) (lf 3522841) (lf 3522841))) (node (node (lf 11289920815357227335731) (lf 8043600158137004769310) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 7718215763) (lf 9298276018015710412876) (lf 7718215763) (lf 7718215763)) (node (lf 132507057660081) (lf 127550328258568) (lf 132507057660081) (lf 132507057660081)) (node (lf 3227975) (lf 1098962979258941466) (lf 3227975) (lf 3227975)))) (node (node (node (lf 12282224793) (lf 3441021) (lf 129749620244518) (lf 12282224793)) (node (lf 1564735) (lf 8043744278822639026216) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 1157562552583929868) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528306077753) (lf 1125976880843964428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319071) (lf 8855419019271705673744) (lf 1099008059235991602) (lf 1319071)) (node (lf 179226167328839) (lf 9371864819434403758126) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587295) (lf 1125990077601628196) (lf 17114587295) (lf 17114587295)) (node (lf 140204578889951) (lf 738675003700232206) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 130304812884109) (lf 9297996768450533867548) (lf 9224480033421971603530) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 8855392020763685584954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063144) (lf 1157552661139882058) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260709) (lf 1099008059235991566) (lf 3260709) (lf 3260709))) (node (node (lf 31339772796967) (lf 7896134291938117009438) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 9371927890719907987540) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 1125984577425457160) (lf 16577896691) (lf 16577896691)) (node (lf 3391829) (lf 9076843004048964386842) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 95118293082253) (lf 3260771) (lf 909817289648783396) (lf 95118293082253)) (node (lf 16711622839) (lf 9372026940224896368670) (lf 16711622839) (lf 16711622839)) (node (lf 16443416773) (lf 88520082333708) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 4698030088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959660571) (lf 7822122127965194256400) (lf 1062960569982205990) (lf 3959660571)) (node (lf 516157) (lf 7600896322462261133356) (lf 516157) (lf 516157)) (node (lf 9224371956933029675210) (lf 738678859909857306) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243696219) (lf 945832893064986636) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1324087980348211239) (lf 9371864807339775852568) (lf 8707809066472044118084) (lf 1324087980348211239)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 107762944606258) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 3355754510) (lf 3350935) (lf 3350935))) (node (node (lf 12752126127) (lf 9298239962830412316700) (lf 12752126127) (lf 12752126127)) (node (lf 14899863754) (lf 9298086864632337252424) (lf 14899863754) (lf 14899863754)) (node (lf 130307900154029) (lf 1099005863232700520) (lf 130307900154029) (lf 130307900154029)) (node (lf 3326259) (lf 909811792090546202) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1216014783430770703) (lf 3342703) (lf 945846087204782116) (lf 1216014783430770703)) (node (lf 138001394393243) (lf 7822239234749645635624) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108007568621101266) (lf 17247551496) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440148023) (lf 129749620408328) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 7379472327789397770256) (lf 945863679390810162) (lf 1286173)) (node (lf 1548449) (lf 9150666019036560490540) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 945844442769276954) (lf 14832853205) (lf 14832853205)) (node (lf 9372081034555501134010) (lf 7748515293456293724172) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 101166882300068) (lf 9297870667660967264284) (lf 1126010965704917062) (lf 101166882300068)) (node (lf 59928820162635) (lf 7379535399074901999670) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443613413) (lf 107762944622660) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 134148203626510) (lf 3244303) (lf 3244303))) (node (node (lf 11879653521) (lf 6862972508620426952734) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 8855365009061525962828) (lf 14027432137) (lf 14027432137)) (node (lf 201219084517454) (lf 76969169485832) (lf 201219084517454) (lf 201219084517454)) (node (lf 3473729) (lf 882790194058133530) (lf 3473729) (lf 3473729)))) (node (node (node (lf 417819) (lf 3408249) (lf 9224317882944665042980) (lf 417819)) (node (lf 8389107757) (lf 9298077839840896450600) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 725164211797442572) (lf 16711885013) (lf 16711885013)) (node (lf 140204310323415) (lf 1126034055449444360) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613844549658) (lf 9371783738148436525072) (lf 1098989367538040882) (lf 10551960982613844549658)) (node (lf 125907840344261) (lf 8043618181331607306286) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604047) (lf 882795697723179044) (lf 8523604047) (lf 8523604047)) (node (lf 139105067245789) (lf 9224281840953506480140) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7315234853) (lf 7895990175650529263644) (lf 8707809069770579001418) (lf 7315234853)) (node (lf 112713566560397) (lf 9372062982216054931510) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361843598065704) (lf 115457378631750) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473693) (lf 1062960569982205966) (lf 3473693) (lf 3473693))) (node (node (lf 64325524299813) (lf 7527109338470707314718) (lf 64325524299813) (lf 64325524299813)) (node (lf 7718264915) (lf 8855401038958056620110) (lf 7718264915) (lf 7718264915)) (node (lf 9445818463007429755056) (lf 137447140868104) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3457353) (lf 8560199061995336056858) (lf 3457353) (lf 3457353)))) (node (node (node (lf 14429905049) (lf 3359103) (lf 107756837699622) (lf 14429905049)) (node (lf 8523341883) (lf 9150566937645734903848) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 17247289358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445145505848) (lf 693631313126834188) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351717) (lf 9372062961325334003728) (lf 1126034055449444402) (lf 1351717)) (node (lf 57729259987013) (lf 8855364992568851546158) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 107762944606246) (lf 778321) (lf 778321)) (node (lf 9445881521099733975230) (lf 84667093172238) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1062952877965025420) (lf 8043699236229295472668) (lf 9003074072938827055186) (lf 1062952877965025420)) (node (lf 8707854109071898083468) (lf 9371909862027747311674) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052578913616040) (lf 1157562556744679498) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211559) (lf 1126034055449444366) (lf 3211559) (lf 3211559))) (node (node (lf 65425170161703) (lf 9371873817837565493278) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262711230546) (lf 9372081013107238862932) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880275) (lf 90164651393032) (lf 16577880275) (lf 16577880275)) (node (lf 3539285) (lf 9224434971037418749978) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p36839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b26387871516ba1c4c5af8553168e1544290851d2592150418e47578e521d5a964d2c90e1e1c545ae871316be154c5a38555148a4adc2c4871116c21c1416385ad0b56498458f861104b64b2c16882dd16b2112c25a86db10ee1c8c3fc8400a5971c3c3898b5f0e2a2d742a98b470aa2463a964c70f0e2a2d743898b5f0aa62d1c2a885210a3a0c4c38a8711256e14fc2d585ad0e1e2d743898b5f0aa62d1c2aa8a450aa20b2c16382dd24f618d2963cda51aee11cc6c152878b0614bc29587150e261c4429085770aea043494385b4a58b34c411c8da4968709145a152b78b064ada961c4bd01954b066d982391a6d4afe16b92bd8a4e1f1c4348818a57718440f98b1ea57331cc0ae8cf0a56f1c3c38a8b5d0a42143c16582b9033a0e6c56b85bb16a548863009220a56b063c68a52b3871235c2958cd8b255f018c69a51eb868a47aa956c121255700243be872d90d21cb2910c7110e1e1af424d878e8f0b1e1491082f4a55307c431652a78e1e13cc29252a58502081c15752a38372043409f52a18e1611142688506a53f1114385820d050218fc157867f253b49cc3de529b877e4a2294cca2901954a5e287839ca52b0ae428780eaa52714ec17652918e0e12ac351928f8a0e1bd443f880aa51b1e840f349e993d21282945c53d02314a2616e8314a4fb0ee4273928524fa1494194845d05d94a1e16e84c706ed177e38a85dea50b12fc26082eca50717f433352818f760aba8d3c527234e053a93fc5c90b8549f61dc839693d30fac1f68601094927064f48035006627024f4c9e900622ba293dc10d029149e62fb86668cdb161c29a46698cd214c433652778bfa199293ac729102d49ce39188609453141c3ad887510190a26522828914510f3e25584d1079d338607c84cd004a034a1e7c441079e141c1fe880d102721d43fb47f18e4e204c283479984be12e42c8816906a61e6440a87f090ff220443f4cdf99c2337c16752718a760baa937c2b5056216040bf526d8b0216ca935c41f03e521262b9868e8f2f21243cb52698b0216ba67cc1b904d604340bc4cf799ee33e416752678196079c3ae926590c61e8a931c5fd0a694986086925f84d607ca92ec5370a69496e2a1854906e949662c08534a4af132c3745255851a090a8f3c32323ce0542903c527240e0482929c03f0e7e1f5a928c2612495493e01f924d8f021cfe42c873e8f5b22043d6484990921d7a925c709097a0abc06587bb249321d43ad5247855e211c42487bea48b10441f7524390ea210a920c85910d948fe28388051102202a400c881100148f63c5882f90d220ba91dd1e7064948e638b882f0b2548de38a87110e1e2fc42dc8bea95eb1c445488af4a3a317fc8e851b7a4360bca3edc8090fb51c6e38d91b6a46b06340a952338ab20bd2918c121245f041c3c9d1fb0ef91c7e38f8792a45b1e4c16b922b8e3e1f42914c32723ce054a913d1dd05e5489638f8784a4471e1417b92218e3e1f7239ec86b0e79487e1c591eca43b1c5438985750aee0be409382f30242486e3ed88090f0548661838c56a3db47b429347e990b21fa2907d20f1986017c696520f80c6483a90bc71f0ef5481638a8711240948561af82eca4270424908d1fb0f1546562a68daf085a35aa3c7d1950f1e34b4907c061195d46563c791948feb20243fa520d8a4e207c3f9c83b0fe5482e0c7814ea413149c903c77f10d6206a902c35d0b5546560319194a40704b40835201832a04928e4c5f51b2d1e3e3c787110e1e18048e486bea3ff0e246b751fd85fe0bca8e8c7130e1e474254cc3490e392a5e290851d062a15fa54ac1dd152a2a5c2c58a98a3f721a43b851f990d21cd28fbc41100e51c7638e8324a3eb46943f451f38e261c44209862a8f3b20ec3ce51f18c8e2c6a8f7c63f17dd47b641091cfa3ca0c9a548c7150e22473c54851eb864a47a68ea82d6a3cf1e448f2c8090fd51c763f585270e3a20828f1c18f238e466a8e6c18f23451e3e388870f0a6616042c291c90d824734234878f199e471419387eb0e3a1e448cd82371a6947161c68c968f1f473423482b9059606648e2881d0e361e3c3f48325031e473c0a751e187120c9c8efc2f723bb46e43f351db8686476619282db23ab1f948e9c8690f8d47168e682b90596066428b850f094211a4299852f0a561c4c388870f0a42063c8e987190efe1f5441b91d50cce476465b91c50c56103c1ba8d410686349411b8adaa3b31c543898389024a04842e285c305ee049c2e486470aee368a8ebc127024147560c791d30e321dfc0fa8124a3a71e343f3814f064a473e38a87110b1e164458b51cd8a2e143c25085330a5e1c4c3878cbb031e473c8e691d1887619928e6d1cd1af9473e40e871b0f1e054c11b8d28a39b149c8e5c5ef1a512a46548858b151d472615c82c10485471e3c687190efe04828e2cd6b237e35ba8e1c34305b547060af8108a37f178c29351bd8a4e0bdc8ddc81b237321ac3ea51b78f1e05428dac527234e054a8d9c8590f1d468e8d18152a3631c6c8d7c81d0a4d46b66b583891af546ae8cd91a98a4e469e3c791a590b220728d1c12523431e348cfc86b0efd46768ce85f50bce34da8cecd930bd234b28cdc18f02a546660c78124a32f0e24193519580be330a8c9c18f1a21464616582c70281463e290851d0625) (ReplayFast.packedGroup 6 0x4341868a450fc606c409c87898e521e223bdc70f0e262d7c06c891504321dec38a8b5d25ce2d1c2a9844f076206243888b610e0a148428b8da70d02162c4328b490e4a1f7c4ed830d25e20b441bf49db8e1e036448a92e7168e000c96b88d281b3276c387871516ba1c4c5af92e7168e154c22781890e222d8438282cb05824be497b806900ce2c7c4b7825b04261a0406c885f03061c8407f928ca5ef276c387871316be1c4497b8b60a5f31dec4ed870f0e2a2d743898b5f03121c445b08a9b0b1a369c97bc61100d22c7a3bdc9db0e1e1c545ae871316be4b9c5a3855307621c445b087050c061dec29c85750a6218b497b8a9b035a163412f85d110861c8443986db097a01ac4b752f78ef614e438987110e2a4b9c2ba85310c5a15fc16392a2a5e30034387871516ba1c4c5af92e7168e154c22783b10e0a086434088610e460364079874712de007c46981b300a50366006870f0e2a2d743898b5f25ce2d1c2a9844f0e222d8438292d901b2162c469802316911dee30189db07e61c3c38a8b5d0e262d7c9738b470aa6113c0c4871116c2148428b8d9d0b1a162c54d8b4925e20dfc0068023004a234c4b780d9042e084c5228b1f021a1dea978c41f13b71c3c38a8b5d0e262d7c9738b470aa61c445b08b590c1e276c971c2eb24e215146d049db8e221c3c5b0871316be2d64307871516ba4b9c5a385530312148428b82c725e22d241bf800d25ee4bcc6d3858d1536008c01288d312de4b8c4ed52f78a2e14840c4870f0e222d8438a8b5d25ce2d1c9788b4906fe00343898b5f0aa60b2c1638d9d0b1a2a6c011802511a625bc4ed82170426291493d8b1ea5e71c5438987110a7218ac2988574a5e3162c1698d4ea5cf0624387871316be1c545ae871116c2148428e92e71692162c9798b590c1e369c97a831d0a724bc297ac54505d94bce387871516ba4b9c5a483ad0e222d842c584b903121c4c5af87050a42147497682d10636154497788d30366174442187210fde0d4c008896f00d6107c58f86111b4d4bbe29082cd0596016a976c51d0a420c52973c51d25361c3c38a8b5d0e262d7c9738a450aaa085c3888b610e0a148428e8b590c1e112c25a868110be1c843fb840105a20c52973c1890e261c44290851d05960b1c97392ed1b4e4bbc2a8831d02920b7416f81f10c694bbe973818925da369c6ce856b25de0624389871125e318ac2fd92b0a5df147494d52ed8e1e1c4c5af871116c21474307929b16b14b9e290851d25ce0c5206cc7110e1e2d8413084bd0e2a2d741da81b301ea1c4c5af8705059a03624edc7110e1e2d8413084bd0e2a2d741da81b301ea1c4c5af8705059a183c22580d98d02217c43087210e461d6c3a3880f0192013c283809701b24a544ed52e78e1e1c445b092e70e262d7c38282d105ba2d64307844b096a4bb42a8868110be1c843fb8400a5db1c443878b6105ba2d643898b5f0c1e0b7c38a8b5d0b1a2a6c16582c70292043431a85c91b414bae02992e98e8e1c8c3a9808ea5cf1c3c38a8b5d0e222d842c68a9b0e262d7c16392e3842e084c52292a3163d2d6e006802311a603d45ad52c985ea4aee16c92b7a3a61f4a5adc3b500a50626387871316be1c445b082c705824b240c485430a6e14fc95d8da083134b2495b85890e1e1c4c5af871516ba1c445b087050a3a145c2d685ab03122d6c28085030896113c2298b59168e245416e84210c06019c4b782610db621cc39092d71086234c96dc1b30ba12d6e0c487150e224adc2d585890e1e1c4c5af8b610e0a147428b850f25b6180c307861116b22c7c210806900d60d7448a896f01e612f413092e30e421d6c43980c70db2025c2508b5b08ee4b9623c8d72a5c71c3c3898b5f043203cc970c75101194b6e96485890e1e1c4c5af871516ba1c445b087050a420b3416592db12de03c425e826125b21b6c155887310f61c8439388430ec2174406583b5001a017446952db8e2a1c4495b85ab0b5a4b242c4870f0e262d7c5ae870525b61a044308723108a4b5c46992df83660ed42e852dd84b61b6a96dc219042624540328b1ea5b3098425e86810db6217c944c87510e52a5e8d4815083131c3c3898b5f0312291410b83cd0e2a1c4495b85ab0b5a4b245b0870510262d6496c92890d02184458f8a9725ae234c000806912294b5e29082cd05964b5a54bc7150e26312c2088a96a5131c14388870f16c21c4c5af92c9079a0624522821710262d6438a92b70b56148428e844f25122d1a96cc70f0e2a2d740d88711256e16ac2d692c90b121c1429082cd0596218439188450ba20ed446992d780460172409c60f089612d434083ff1026217a96ad2d105b54b4e38b877102114b463e89217021106260c492cf8bf647ca915c79302452d0e3bc8ad790121f3a0c4c70f16861c5438892b70b5a0b1c0c492d08ef733bc6a581030ef648ac16d41898e1e1c4c5af8b47089e1c545ae83b10e224b242c48b610e0a0b2c15c861104261a044308d190e4621142e8818903322b5a5a1c7150e224adc2d585ad0e1e1c4c5af8b61058e0b0415c92cf25a615a429a860124c22c7c30892c116854b4e38792b70e2a1c442d685ab259e4b243898b5f16c20b1c6d0861125a3498458f52cf8e261c44290851d0bf618ac29a82dd0ad20c4a966c2cb058e051a965c86310ed)) (q (ReplayFast.packedGroup 6 0x4bd497981d91a9e0be4530c91f05ad276e00f8d3503c633c4387871317b21c445ed83f313b6353c4c086111b4e104c4fac0631b15276e00f81e30e261c3c5ec871117b6276c5938611083e369a4edc2c7058249aa4c0c2db123f2d0c08347a38e521d323cac2cb03c61c3c00f871117b61c545ea82c103062ac42c692b88ef7000462541e783c6007c31781e3003e1c3c3898bd90e222f6c38a8bd505960b1c558858d1b3a15540a48a6083c7007c387871317b21c445ed871517aa079c530855503c62ac408b858d0a7a36723aed1bb0a4d078e3ae81f10e261c3c5ec871517aa079c5308555003e1c445ed89db0c1e2f1c3bd8d9d0da6078c57b821785960ae40cc41e38e261c3c5ec871517aa079c5308555184e1d740d8821703c600343888bdb032201ac92589808ef71c3c3898bd90e222f6c4ed860f178e1d7408981e30e2a2f540f38a610362085c006801f05960b1c15c85770a9a066457b92b50da601ac102898101b203c4140924a8ebb1c4c3878bd90e2a2f540f38a610aaa1c445ed8b27023218442a3853d1b411d160d6858d04be05a42e892430f29079e0f1870f0e262f643888bdb03ce18443078b27178e0434035802c83cf1c3c29082cd0596079c3bd457f81e2499a0f3c01f0e1e1c445ed871517aa079c0868ab10b1a07c46d341e78e2a1c3c5ea83b5036603d40f1800d01fe1c4c5ec871117b61c14593825b042615fc48f81e70f421e8c39087230e8a1eec3ae804f055e27d4961898093eb1c4c388870f059a03340339295031227d406b8cd28aff1c4c3878bd908a6084c3888bdb04b603d407f81e70f421c8497041e38e261c3c5ec871517aa078c2aa8a610afe2d7c08787130e1e2f6438a8bd50aa62e6400f85510a42147418e82ed083e17246d34b5f8afe1c3c38a8bd5003e1c445ed8ab10b1a369c5a3c54703e2046a2bfc70f0e262f6438a8bd503c615545308b4711d6007c3888bdb0c22183c5938bc7021a2ac42bf806b13012d1e29082cd059601720f1c01f0e261c3c5ec871117b61c545ea81e3164e2f145a3810d16be2ac44c0858d1b4e01ac3078bc6968f2d1c29e801f05960b040bf8116978b1c3c0f181f1164d2d7e38781e3164e007c3888bdb0e2a2f5429082cd05960434558805d0afe23aa38ccb5f1a29078e389871103b22d1c29e8715058e0ae40f1862d0a6217842fb8575040a036429382f903b21c44389818907e6206438b87c705aa071c20f8d2083c71c3c3888bdb0e262f64109825b0c2207645a3853d01fe1c145e281e30f421e8c390872310be21dc340867b0a02113c36b8b990bd6149c08c85690e312f165a387130e1e2f643888bdb0c222dbc38c8527233a17bc8e88dae96df0b1c15c854d1a3236bc5afc20516b707f406c471990361c643ea877f0e261c3c5ec871117b61844614825b168e14f438a8bd50a420b3416585770aea049c17c805d1a3223ac090812303664a7c17a8d6a969318445934b478582007c165870f0e2a2f543888bdb1b3a16340bf8ab0963f360c54dc0631a6129160318d828c6b149c8fa8322803f1c4c3878bd90e2a2f5438882c1057216c400f8a450c6a14fc2d5852f0b0233e42bb8a61048a15549628b6e8c6b007c38887150b620b2c160863502f21c3c3898bd90e222f6c3078bc7003e291438a87110b62044c2d592870e261c3c5ec8bd5021a29842aa8521059a0b2c02e8c4b11d60004034891e8c6b291400f87110e2a16c4387871317b22f5431a810d022629842d585550a5e15dc6d04a458e221c3c3898bd917b62c9c2da861113b71c3c16582b9033234640c78af68c6b1c4438a86350b61245616b8865968604122dac7150e261c4429f862d0a6616aa00fc7130e1e2f643888bdb003e18442da8b26803f1c4438a85b102ea1c4c3878bd917aa0b2c163801f029229842aa8da10a7e16ac29988650c59007e38887150b6200342c4870f17aa1c14290850f05960ae42a885370b5616042c189151302007c47580f503660ed42e8884b0e4e1d2c027819d07362bdc01a8bc4922b1c3c3888bdb0e0a145c28782c1057203c425e82610db621ec39387610192025c12484a516de028c5e748658e221c542d885890e261c3c5ec8bdb17aa1c1410b81b10aaa219400f8981097a098496c86db0a0621e42e888d38e4a211a432c7130e1e2f6438a8bd50aaa06c410b85890e0a23ac01483b50ba2211439188610d02112c0358bc68b6b1c44006870f0e262f645ed8521059a0b2c3078bc700d601a44c0891f01e212f413080cb08a608643ad87210ea202442da8a6100021dee02d88ea8b6b1c441638715254616c62da852b0b6118d616582c102f118be16582c102f515fe05f81550b1a003c0178c728afb15fc294857c861b30fc61d82ff1895062631a852d0c5d0366387871516ba4b9c5a383b10e262d7c2a9871116c2062454d858d0e0a06b42e888450e461d4c06c8915043203cc227808c83131c3c38a8b5d0e262d7c9738b470aa606243888b6105960b043bd8611163e0c345a4858b1b3a05ec3efc7150e26044c086857e861b1c3c3898b5f01b2245410c80f325ce2d1c227871516ba276c186802311a606cc9748b5a861b276c387871316be1c445b0877b0c222c7c06c891504321c545ae92e7168e154c22783b10312148428b82cb05820dfc0c182d101fe) (q (ReplayFast.packedGroup 6 0x1c43bd857d0fbe1e823bdc51d0a420c54387891d0e2e2bdc5a488e707fa296a38bc2cb058e49ea1fec5550ef5095638a87130e2214dc2ba852f0b5900860a08103096a0fcc38a87130e1e306412a83fd125211340378717108200341b280250042033456288ff035a1c4c38787050a42143c1669295072e288c5f784e10066141c02784ff1021210638b87130e1e1c142908517059a0b2c160837701a6160c04b872b00b20ce45f788ff015e02c45118b9109c200cc13e850701c21d9614f880a8e57148494b47178e1e1c4c38a8c190a420b3416583b50e2e23fc1b2805888f71d4c431880e88df0fcc03743fd84aa1c4c3878141020612d423789a304c211ec1fe44ff8e4a1d2223dc7130e1e268c38a8c190e0a148428e807514460c545dd807d08920ec460484dd2532003423d85210a2e0ddc389870f01aa13fc05b832917dd11ee290851706ee0c7c389870f00ea288c27f8bef0652305404e84d71966031c1fb876308f6140e394880689ff1c4c38785210a3a0b34165831500ba2eec47f807d006630241778c8687fb1c4c387814108de268c1308255096a0fcc38887050a2e143c16082b90db621ec3938761018e025c1fe853f0c5617e42fd824709462e440518c1488df1c4c3878b9900ca2cf430a83fd9ad63544290851d062a1c4c3878bbb0602314a12ac7130e1e03c407989a312522e640328c290c2a2cf20a0c1030e261c3c29082cd05960dc40a0825501ea017447f42558e261c3c0a083f30a820bac081837104aa13f42818441089a3024494846f012e1c3c389871518321c14290851d059a0b2c03f807900ba0c6c06c8a2311fe154414183fc88df1c3c0a0871304aa1104604844d1252140c27e871518320fcc2a082eb02060dc41ae84b50e0a148428e85170a1e0b3416582c101a6268c130846f094a1a4436c88730e42210c02e831b11fe154496d446f8e261c3c60a870f0e261c5460c87050a42147416682cb00fe01e402e831b01b2288c47f8551050602741fec1b30ba2037c153c841053f22043b242558282040c1ae82d1096a1c1412a829f054e1c5c28342a782060b441ae814104aa0fcc1b88517059a0b0427f82a701a60ff2153c7130e1e1484287846f182a1cac51184e1054d1cae057807500dd11be389870f0a42143c26982a687fb12d4389870f0e0a145c287846f182a128425283cd0d220ff436c92cb0ff111be1f987130e1e1c141e784d71812288c03c806e853f12d4389870f0e0a145c287880b101a203c39587210e461d943ad87f710e61d4c20083fd0db218541e68691167a127c60a869d08ee11cc2378b91018e32ec4d180ad00ca288c49480df0542023212ac7130e1e12d438282c1053e098412a825f13462e445628ce1012e02c40568c151446135c38b87358a0e202c395876501bd1c5e38787130e2a3064290850f074e0a9e1cb8bee82830fcc2a0810306e20d74168833b096a1c5438987110e0a0b2c160860f089610043fb87f90e421c8c40688770db60a9c130825f0282062431581f10a6605e42d641418e0a35ac6bd8c7502820c8c304c7e50e2e1cd400e414187060e1c283410387e62f2c5e787110e2a16c42da81e30e1e148428e82cb058e30ec2a185370626040c3078d511b420b4c2aa814114b5040e290851d06260554389870f05960b1c16082b9177a2eec6a88d4b19be155c304861502061dc63b88717103320642934c3b8b6a1c4438a81e30e261c3c290850f0b5614bc2c183951876183c5f78cd3177a35041c48d4299a71c5438985210a3a31ce18a85749877148428783950e1e14746b58d511af60b4c1c4831517412f3e2da81e307e61c54389870f0a42147460c860f179635441698315176d2f2e2a082ec977b1c4c38785210a3a0b4416983131775215e43588568b6b2ac42da4bb18e261c440f885470c5916d60f187150e261c4438785210a3a145c28782cb058e0c545ed8bcb164e2edc5dd8bbd0a7e16d42d585810b0607c4299814923e6296c24f8555258e2ec25dec51d0a420c545de8bdb0e261c4416582c7179e05240f88547031218b420985f718752c9e1868309164d30ee287851d087e1c3c5de8baf184f35a46c5842d1b512f2e5ed851d0a420c540f187150e261c3c16582c7187635046a58307176e2eec5de85551a9e296c5e585b497b7147429083150e2a1c4c38885390afa15d43d0853125512ef638a87110e1e2ef42c58bb696872d0c16c47199a6a36a416382b90e312f3e290851d063a1c54389870f179e367460c8bb717b315645434bd58a8e04625e7c5210a3a0c74389870f1b3a353c6278309178a2eea5e5c1f102912f1e6a983431af92f162aa8a5a97331c4c388806700ca062248ec5210a3a0c7438a87130e1e249c4948b4912392d7e0028c4a9693154c1868d4b164f0c046b24af78e2a1c4c2be870f1832249c5438bb70ab2001c6254ab1883e4bd24edc75501191e8616582c7027d18be308825b03ca1a043d0887510bd079e4ed8d3683c71c3c3888bdb03c6007c38a8bd503ce16343178ab093b7018c6c941e783c6007c389870f17b21c445ed82c70582079c0f98b491b4d079e4ed812703ce007c38a87130e1e147428785390aee14c42a691f31ad210fc6d48d8b085a2f2a4edc01f03c633c40f3870f0e262f643888bdb13b62f1c3078da70312) (ReplayFast.packedGroup 6 0x306c3828bed042e2c6401a81a7190e013c1c783890e92322c392835f1022078c25c85068e4f03cc975472381e6219c39389da8cf72fec0358b3a8cf311e4608465d8e4e1ff2317c70f0e2a148416582cd00b623f428e850f07520ecc1d78bed176e078c1cb82a586be0c52026c00d0e221c3c38a8c1b0e2630643828521059a0b2c03a807b00fa0a9450f80d90cd2301c02d89a101de0834141844509ba18fc47e84bd04c2494494c804d18ad0ff6388870f0e2a306c3898c190c1e18445fd806916750d3e39487aa855b22043d342a58e221c3c38a8c1b0e2630640338b9917f6183c38787130e2a306403d807d01b219a4603863f1b5d095651480c8835b20543aa416983521742081c18f1a2500860c78d04803f1c5438987110e1e1c14290851d05960b1c15c8103003e0c5401085510a6e15d42be82550a5e15342d592a303324b5c0b481ad183223fc59e8b1b076203d40d9825b0ba2211c39287bf254a081406c41ad8a3a148418a816905720b2c0cc870f055a113c0d68ac7054a0c040c78c34854b063c68041ad8aa21c14308821316de18ba0b4c2b905960664389870f17762c945788611031e3462010c51d0a42007c18a810300421c54389870f059a0b2c0a08bb717762e9c0d68da10c222c94034891d02d2296c1fe805b11cd05a600f81410a3a148418a870f0e262eec08181ad1b42184459287150e220b2c16381490e2e150c0b485ac835b007c28e870f0a420c540a0871317760b2c16387de82d31c3c010851d0a42007c18a8ba70e262eec081850f0b060e545d08169164a18448d6416981fe1c3c38a8bb70e22148428b806b021a25f42d88aad01e212f41308377035a00340b4879706a5007e38a87130e1e148428e82cd05960b1c2a0801f06360ba41b8805d054a30645dd88ff069e051c544434f8aae2d7a152c5410a42147400f831b05d20d742878395003e148428e831b0a820b2c16682e906e201741ae82c7028e0a92186cd65071235da152c5210a3a0c6c38788411aca312c6bb8389174229b400288ee803f150408187150e261c3c290851d0a1e0b2c16382b9003e0ba493885750afa09541ae84110a9a0e54951843f03320a94156830d069e16ec5db82ef180d0d3e3878be5165618448ca8d92861b2bc458282ef161d0ab615c82cb03321c3c6b58d050c22063c56342a58e2a1c4c3878c1917de16ec58d401f8a82008438a87130e221c3c290851d0a2e143c00f8bfd253610440f185ab0b02160c1ca849f17de30541908d590722322a00fc55100421c5438787050a42147416682cb055a0c3400f8371253601745fd8bf511ea03d41da81b30ba2210c42288470e421c8c39288730ea621843df834f165e0a9433c865d04320834490807f01b119763878705011a197233cc70f0e0a114c33c865d9242019403c807f131e282406c826105060aba152c70f0e0a0d3c597867b0db60a941308681131e114c32e467b8e1e1c1428084bd0d02263c10c865d80ca24821a7c6110426204c2808680861b15442a082d102061c5438987110a42145c28782cd05960cec2d892930b56104429785810b060e542bb849f12520d3c3908843061a017467c865d0c2235ac6bd8d19031e0e2490e465d8e2a1c3c38288d125b62cea186c7110e2a0cec18685b086a7098406542ad8042040c32e85510a820b4438a87130e22148428e85170a1e0b34165867b253610440f185b10b5612e429785810b060e542bb849f12520d3c390880d10860ab402e830d82ea1e82156c4450e2a1c3c382830d09b2141c07a82ad0ba223f2186cbe711de03d4186434f925212e438787050fde21cc409877b06a60d3c006832119f22caa494c7150e1e0eb41d18bec8ef71c543878c11166a0eb467c800d06a519ee21187150e221c3c38285210a2e143c16682cb17f62f2c1ae837100ba23d407a83b50366174442188470e421c943ad8811061a2fdc1f6849f0942160435f80970162263c25e8261018d19762a885410e2a1c4c388870f0e0a147429885330aee16ac2d6929b25ae2fec47a83b50366174442188450e421c8c43988610cba1dec5fa465d8e1e1c1428e850f058e24a421f86370cba498406c8b2f041a184433d49298e1e1c1416383e717ee49842578b2f1027184496e477b8e1e1c14163844524c22cbc30882130d010c3625792a08207008438a87130e221c3c38285210a3a145c28782cd059616d429f8103083e0d741b882eb17f62ff4315805d063617dc2fc85fb11ea154421f849f01ea0ed40d985d117ea2fdc42384af0e4a204495041038e261c3c290851d062a2f6c0a0810317750506593830d1a820c1c6a5410397b6008416582c7028e1c3c28e8521062a2e9c2098bdb10822c7a010c0210c1e05041f985210a3a0b2c1638315020609543bd8da10fbf051c420477b8e2a1c4c388853f0c5614cc2d641038a420b2c166805b0282147418a80210896183c08183f30e1e1c1416385a70ef601f403d80d9041a1f7c0a3881300ca21046b28d4b18964b64180897c90831c5438788410aa62f62420c7150e1e2f145db4813858e0b2c0a3851d0a420c5438987110e1e062408c8c531b4235446b58d1919e604ac17f8a5a8fbf112c30783f30e2a1c4c3878705058e154497985750afa204c5b79195254618bc598477b8a3a148418a87150e26)))) (q (q (ReplayFast.packedGroup 6 0x276e48e870f246e1a5c5f349c38a520ba24d1c3431965266e387875116261a745734959951e16dc54647eb86461fac40487911253064c0a748ff871a0c9c3f588090f220d460c98152859b0b2c15c819d05820924166838d03262b72166c31f0a2e143c25282cd252a1c443878193071a23fc5828b0315fa1a5c1a8492785fe0b5a490d23b02a124762de85bb003d23fe38a870f13fe27ec2dc89c291fb149c8dd82f291eb078c38a8711177e16dc557858d178523be5748ba10b722e6a473cb97154e16345c948d193822382048c0f1042a0242463c70d0362155c2e8405983760162439c5c3064621968f2883c90bf13a4381484789de10fa422cad323e22c2a409d1a102990c661e481c300b50c5e18b851b06311ff61df84c10a491fde31384c90dc91fbe38882250c421a2a3f1c2610db11d3e14f874e89ef14dc27b829b0e061c043efc5fd0a9a49623e3c54105d11ef6284850d06f51dbe22b84ed077214923b2c5070eca038a281c0df08fa140c3b747bb8b522f2a3d5c4470119032e07a80110976032a3d3c5fb08260fba3cbc21908a611ee283847b01191e562fe86be8f0b1e14091477b90ca0b623b0c5ff0e491d4616582b90a42143c1ce819d0ea11d6e1c48c868eab0d7c014474d8e9a1f143f14753893210fa3a8c7110e1e2fc400f85bb16391d2e40a874a8e5306cc1da804e811f03cc04747258e261c3c2a686648e4317dc29c87178a9a14d22b4c5690a691a06290850f073519ee0af8cee86a712f41a9857f0db519e62a287248b6b12f413086db018e15fe43d8445902a1d821fec5450a6901a6034899b12f202a44a0406980d2279c04e8b86808f151402342a3854608ec11b8d3c86a302a466c42ab8e521dba151ccd9047232ba150c53f0b5901fe92385d080ef007c389870f1722155452540698146026c50c405d84760542026c04d11520054463404d8022004c4ac404583e205e200fc069009a007c02e8c74803f01fc026870f0e2a145c3888c1b0e2614840228189083e007c1bf40458e2a1c3c0268517008a26840358bfb0ea61c4c60c8b99124e0864229807f00d21c4460d87050a42147400f837f05a2151420082eb0fee0c6c390855110be1a0202ec70f0e2a148416582cd009a017447e806900ee314a03fc70f0e2a148416582cd009a017447e80690b6a314c63a807780863262034c70f0e2a01144d0871118361c4c60c860f0c2219ea025c7c705b5007e2c4801e808f14fc1bf40458e1e1c5402682cb0582011c022817915850116388870f0e2a306c25e80f1008a1c843ad8353009a148416682cb001e1dea024c54905d5011e02287210eb61c443878715183612f4078804d0e26306429082cd0596017447e804917f6012c3088b3b06a6003c561810d008e01a457b40478e1e1c5402287210092011c5fd404b8e2a1c3c022872100922fec439875b0e22306c13084bd0e0a1b5c36d85890d221c3c38a852105960b34026805d11fa1c4460d8261097a03c428b850f06a6031c00880970f2a0dfc20f84110946364c23b8c1080931c3c38a852105960b34026805d11fa21cc3fb875b0e22306c13084bd01e21c4c60c87050a2e183c22586db0b120d4c200801105a20dfc3ca40478e1e1c5429082cb059a013402e88fd008a1c843f7875b0e22306c13084bd01e2145c28792ed05a20b740f18011075e03246318351012e1e3c18f8c77094a19e2022c70f0e2a03c43898c190ea20114493845304320232022c04d0e1e1c5429082cd05961dec38787130e2a306403f8c07088a20343b38711183612f4078804d0e0a0114150820d01b201dc50f84dd0a0e038c02580471859011642f870f0e2a011459d8713183201fc6038445009220343dd87670e22306c13084bd01e2013438282c105720abc1fe867d0c7e036403b8a1f09ba09f42838b8d0486025c3cb80dd009630b2024c7150e1e0aac0d781ab150e2b0c38787130e2a306438283fd00921a0203fc70f0e2a011459d885f0f761c4460d826101e201343898c190e0a148416682cb00f201fc50f80d9041a0a0c15783fd00d201745fd88fd089606bc0d58681150e2b0c024c5510e2d01163dd87670ea21c44387871518360984078804d0e2630643828521059a0b2c1098755124e15fc27e8445180e01e403f8a1f01b20a0c157805911fa012438a870f054601140718079143d012638787150e2630642bf8445180e13f43a88755124e084c3dd87670e22306c13080f1009a1c1403c807f143e036414182af01c601246164797901a1d9c388870f0e2a306c25e80f1009a1c4c60c87050a420b34165863f01b201dc50f84dd0a0e0374023877b80b223f22bfc70f0e261c5460c82130e22306c308870510be1a042bf85510e1e1c4c38a8c1903b202fc0268521059a0b2c163805d11fa00443ca87df0a42147418e82dd00e515fe2a8870f0e261c5460c82130e22306c3088261097a013416582c70afe03fc6168149026a2a1a3aac21301e2114c04647538e221c3c38a8c1b097a12d44d0806b17f51d26389870f24f11c963898711081e18be2fd862a8973218c3a9438f8f7a0aba0d3d29d055d0136977870f0e2a23f40268927034e2edc0018c31187e1c5438785210a1e0e741c88bec834f147429083150c5e4a5c387871511fa1c4c60c804d124e114c079800d0e22) (ReplayFast.packedGroup 6 0x2ef41c48c8a99374adc17a4c8fa3ba0c9a641c6050c162cda63ac5f1189717cc696404b8fa621a40254c3b85fe30c695d82f2985b4adc16b4c2983f6474459a4c198d96164a3cac7110e1e1e5260acd7300c634a25b8c01f0e2a1c445b84c118d9636825b8cb710d2e2faa4edca8d13b530266b78d651ae22c7c603c6ed003d300e0fd91d098031c44387849d0bfa1af25cec2ff169f0fdc16c4b4985fe0b5259ec1fb0e261c3c333866503ea108c58947438f6e1d0a595d24f02491d0640487408f9f20243e782da85c3148428e82e106251dfe151868195b62d220fdc1fb0d021544966877e95db1c4c3878aed23de0362576c63b0c8e2d3a3bfcb2b0d0207ee0fd85310a5e1c4438782c105721afc35e849b04851a0634081930a1e14841ce82cb0572065c0fd852f0e221c3c16382c1048a2cf45658bbd160a2c0c56e877f0d2e15345768db6967b0b0415c82450d02064c2878521073a0b2c0cb82a3167a2b723bfc77f1a252cf63408b3d072235c259ec2c10572092459e823b072232da59ec19305960ae40cb87150e1e2cf2595c2cb05721a040cb8193133615445954b1f8b9235a23eac6730c99109638a84250faa15642aa8b9a8fab1c543898be90aae2e723bfc681177a07ec29792210e261c3c2a78d651b4a35dc34a83270fce21ac3ea877f05ee480421181f50cd12bee099812295db08145574acb89320ce2557cacb0e261c3c582863d160129a6388870f092e1af242dc83b10b521be41d886e946f018c69c4861955e2f920fdc1fb05720b2c0cf854d16564b3451b81fb0a9a4b345958681032a218251bcb1f13371c4c4cd486185720b2c0cf850f0a420e7438a87131a262f9c5b78841084a16e457644258e2a1c4c53441fb8d021c4c38787050a42147428782cb058e0ae421f82050a9e0e740cf8551032621146b78d1b1a72365c1c88afb15962c145808425085207dc0fd8a370cfe1a4443086f510c622125fec24317ef127435e4bf5824e481a5d4cd71175236da5edcbdb1a352fb60318cfc95671c543888bdf17c616345594be78722341251bc7110d020634581870f160a36dc2f88697145746a491a499b933628ac51b85531459294e53f855314a52f8638a871115fe16345814bdb9a0a10b46884bd985ee2f3e8dc878c978b057c0a84bbd871a0e446ac4bbb8d9635aa5d7c3430e392ea62168d9a974f06545ad4b998ee204225c6cb8d25ca330a5c6c47708e632ea541c7130e1e007c60a855515052dfe38a8711003e303c34b8b8096fb0d0c6a54b7985ee170c5b9cb4d0fad20762f286cb0a4e1aa4920881c96df1c5438788ee96bf1c443878baf17521a545d64b5ba36e0492571c7110e1e2b8c5468b7f0d2a2df2563cac70fad2d3642c8838967717ac3768ae09663467c3e44b2fa57a0b6a592c2f9024e15f257ec479064d2bb62ac8be895c71c443878afd16f12b86355886da36221b24cdc7150e26266a085c12d02152b1e42c88390b892b165f78b010b722fa23a9c75319392abe5a6863d17c12a266bb830d24511a06297868118fe488464780631905291638a87130e222b1251ac7db05ed2106389870f003e21045448557177528ae2aa855715d9266e58a8a350ab22baa3a9c2b9058e081463f8c9b19061bb45ad46818d0228ac16082b9048a0b2c0cc8c9d0ea615344cd87150e1e14842878b19148a2b9c57085b7073a2b72522c52f0a521c543888a8d0472291434b8b17162216dc2e48b031a6a0ca42d54a458a5e14a438a87130e221c3c290851d003e2c6c2e48553158e34d24cdc7110e1e34c4081823915ce2b9434a8adf093229123a9c68114560b0415c82450596066464e82c7040a2c643a98d3904722abc5a447538a3a143c37688450ea6266a563cac715e12b262f88d96958f2c942d54a2b958e0b2c15c81990aa20b0412487150e260b1c1518ac915c62b842aa814714552c961ae831295b7247438a870f16e216e45b94ac785820ae412487150e261c3c165819915b615346d28cc70206344c6b2823b02a62cec5738ae10f1a07d42db886b0cd21f54563481b903646fa56dc2cb0572066416082490d020a8c5978b25155e2b260c78b30955f0ae416382050a5e14a438a87110e1e2b9c5728ae115921a5456f83290b562b6c2c58aae964b1c3c5a48b250dda24745b94b498e2a1c3c56e8b3d95ce16dc570481f903e149a59dcda5198e08ec8d14b359a7a018c6cd4b31994e017c67e4b2f99b2017c69e4b2b8a42147418d4ac3a412048a340cc8b0a42143c340854d072a2b0a593c7110e1e2c1458186970d2a48a2534ca6714d2154c5274a898e261c3c4208a8895870b2c15c81990e2a1c443878c9d192631fc643818f07122c145818aff0d2e17245618c9695d31bb42e248458e261c3c4224acf8e2a1c4c5808aff0aa62ba2422c845164e18f431d8ace964f1c3c389884501b218fc587483790d620da592c18f1a352c4e91181248d030b2c15c8c9d0d02326c0ce86ed16262c660c78c7e96271c3c3ad8b04961734440fe8d2c95fb300434b8c0295ef482409248239046149a569c81b0a4d2b1e21182f6958b305c542855917692b0e29785290e2a1c442d585ad067605548f34aaf9a2a36a40fe8d34951f17ac2f98d38951b1a8c34e87508d371a8434d875094970cec38e4a2383fa34f2504c33b0649)) (q (ReplayFast.packedGroup 6 0xc8a988c3011bdd4c3e21682f499bf0c2466f53098fd20c9291dc15524754c1e0b2801a82c7059490e412fa60e04bc8d7852715a646cc3f48b4d0fb6467c9849305261e053c0b1930ca61f064c7875309a01e063c9848124880310043f6530d8646163c2e1483f8e3e20fa985c2f90f614c260fe9020a60f04bc0af91af0a4e46cc3f487db029e063c0c98f271e464c161c48327260711a495c930188464b1297fc3f307dd4bf636286bf052e217a134c6c70d7a09a437452fb84de1ba297cc21f0d154bde02f9020909f0e2c427471b8e361dd2427c84f05e528262348a08a5eb02a401f52f386864bc68d785270fd22b5c975c32508d24baa977c41124e14bb621182f4a5d70fbc1f982da8a07135c28152e989360fba973c40d07dd4b9630083eea5c320bc40c448d8c024912241c483091a149296fc46925714b7620783eca58f0c9c23483f0a57318041f85275a35e149c3f48ad724e90f561ea82daa4cb149c1c58a349bff0e2431a4d018776176a672c1270f61338e0318f0a8f6b1f6c17a47b18b9215723d6c0b701f2033c29246c38d1615f2282c5f90a7214d2215c7410f21109e0318fae82b3018c755412f825e1414213412f88561a440978505068605641a1842d20591b0617c82d48a0b057c96d842b825e10ac80483430a4e4794963442b825e057c29391af23ca46cc412814f25760d0c94d412f8d224ae496e812f0856109e29391e506460e24213442b85a20562097c42d025e109e29391e50646058e1c68f0e826317245698527235e20dc8f291b3104a170419281530b261bac234822d0d920642097c42d19ca338c2158427031e37fc56991af240e467c8d9812f029e058c09844018e3e053a0f0c2190f85064636185330d8105660c791af2366053c0b1815902a6149c3fa80611032205c5698837233e0d1c2c785910b8606442e083210e0e0f840319207024a08f4104863d0f6a1ec43d6865d24ca34040f085050c32100296ec15f25b746bc96cd1b324154b360958104a5734b3495c900b25af1d7496252cd82be2b4c8d791b92366053c9668193258a3c8a966c42d03263c8a965c193234d4b1e191838d1e1106460c886f30b814b161c482f6a5870e2417852bb864616ec2cb52b9885a402a954c76d055d07fe234832683f30be41f99270831746840a74131868e0cfc0fc81250246062c09887c283f307fc0fc87c2a54b1d7417a52a387e60bb2950c3430c694a7e95e8cdea53b018c74b529b80c641b294cc1dd02114a5e29d8534a52b475419152918266481a946d1af031a46cc0a752878256481a93cc2ff05e949d616d83d5064949ae0c6814ea4cf09bc8d25261860e0bd292bc127022d49461848de8a49f19cc30d51df8716477c1915243847e490a925c5490235491e1e1805aa4870904167523b845a054291bc36f05d94876021801aa40b057c8f851f586020bd28f9c063203947c609a8104a3df06a41c751e98e721e428eec2730dd147469088104a37f0d0c8ddd1e9064530063e588250b310ff62fc83fc9103018c83b487580c621ae0308f9890d309940bf45cf8b9e05642cb48638a920bb242cc16506921662428c38b05ea4774191484f86460be419d82e89093033405d483b86920c8a418c38b05ed20560668072901f234c407450381de140a404c27f25211e5e079879686a703c41a944f78e1e13da2dac0f10b691d1638487448fc707ec90e4091889a02423d5c0f30f551f8638487e282d31c340b447c58e26212233fc70b0cfd032607880c8818f03c406340c581e2031237ac7070de919f6385867c80a703d4029404f81ea013a2e8c70d0ba10236079808c8daf1c2436b46db8e121b6a36ac7090da91b6638486d88ec71f143b147b7902a1f823b6c8150ed91e7e3db879e8e771edc39d47338f6e1cca39cc8090e711cc640487309007218c40147f990c61fe23d4c8630f511ebe43a87ae900b2204402482790762142412c85910611cde42c8736904321ac413472f90d61cba40bc869109d204643488248a4f20842934507902e141a407c8110a0d203640785069017203428347c19016141a157c7c1055d1efe3df82ae81bb03bc06e40df81de037a070c0ef01c1014607a805081c703bc07148c78b0a30021d8c3b1118d217e387885e8fef1c443fb405981fa0162394c0f50e5146c638692dea35b117494d51a58e22495a8cec22124c1465648e923680af03f402b405581fa015202dc0fd00b5034e07c80d28bbb1c542ee45db8e2a176a2ecc7150bb1461e2c192048dd31c44374468f8e261a3a381c70f0e051a36389868c8d171c4c34546898e261a22075c0f701d51c0638787008dff1c3c37f46fd8e1e1bf2373c7110dcd1b9638886e48dc71c4437146e18e221b8218cc0fd06311d260fd874899c309c4670478790c61e1a3e1c2af0a0e49d43e14d1382be2fba3dcc2af047a1eb43dc4d018f720aba678c2af0f8a1f0a41cc12d02450e7e1cf8839220217d48c348398be217cc875439f8bda17bc2f590ec8733149c8d2883883430e7c28683988337066c15a81a099bf0d0c16b4cd987e60b625ddc5370a722eec6b4486190c224744224cc785e632de8dc877299670d0c6a04ac98bd62b22657cd7d085a35ca5f7c77102092bb623491ec90c32bb4389870f10c12e86389870f003e2fbc2a98ba0994f) (q (ReplayFast.packedGroup 6 0x842c34c4f8e221c5434882f903f61c4c38785ff0cca304c5c58a8d181e4e44175814098270b0415c824497432924348802103f61c543888d791742304c60784731b16301c3368da898271c44389871514922e8460b801f0d22008428b850f093e304c6d486730c76369c60285fb272218aa609c5170a1e127c17c802103f61c4c38785ff1ad2199417f939105d6353a5d0c0211af2292400f86930d2a1a5c9ba91ae9493292417c8c130b922e8260ec021060e313a5d0c0210a42143c8e2839526ee2e82609c55314921c4c388870f183a00842e48c13274e4ea63768da8a74f1a4401081fb0cdb17fc3364c138d22008438987110a2e143c6c5849f08e6304a9d2c81710314e86086817a949315449b880211af20be49d08a490aa60be440f882705d60fcc30b93a3883e35ea524c5f10bca29229d0c6cb1af64e7e20f82eaa73b07f4589539b8472054a9cbc7110e1e4e5a9ccc12d02414e5e35e86bf08d208b491453958fae0bca66cccd90c554e4e2f18526a723145c28783e3093d4e3e95e82d4971f04b40828a838f260482416d22510592a0629f8534880310041914a499ae619e46bd4077949201dc5468a8294931c54389871115022a3434a8b8b171e15545244a818e222dfc9c7855515021a5c523538f8e261c44609869717054bb68d4814c8d371a6c34c922897fb07ec389870f25da19923cac2c105721e52463cbfd0d7d1e563ca88c704854e3617f88fc8c9319cc3244a698c0229a29c5c15d029d4e261fb8b2ea5a34b4416b53878fb60bca010c21700414e163bc81048fab178c3ea53838a3a145c1f18420a7030654090537f8bce0fdc1f0537d8bd220629bdc18f02414de62f78d3ca6eb46cc3f4815326db247419352278a8614d28e8d1d102a12c463888b7f0b722c4456f5187a512202a639c3f318d74af416c4b118b722c4258dd1cf0f212b1658d87150e261c3c5624c638b6e2c5a325c64b10b6207a61fc0631a6d2c4634b8b10944734745118db6986b1bb451b4bdf9b060fdc6d04af19b2e1bb46cd4acfa45604124edcad31042157a4cdc3890e4b489c1914021933614dc38a81fb0e2615d48c38af10e4a15dc09382f90a42143c1ca8c3f00422b3c0c787150e22318c61a82f30fa61f5c39691b30fd2002419183270676004c23485ab02a216044ed8d1c959f00844cd85370e2a07ec389857505f215dc093872515e2461c6398c3f0a42143c1ca87e3164e2b3c68e4021933614dc38a81fb0e2615d417c8577024e1c94578918718e630fc290850f072a00845678bde987f1c54388891d0712341461f8c6b02421e0c3c0873123ca46cc004814f02a6055400985ad064a160454692b28eb70e343ad4caf97be2c6459387e31a392c660c98b1897bf00845938d7095e31c4c38a81fb133614dc2bb85750e2a1c44290851d05960b1c18a813f06e205d42d84725a30e1c944cd49598e2a1c3c4ac47259ab21c4c38a81fb0a6e15dc093857505f21c44290851d1a120c540c781210f061e043ed91b305ea108c57885b10b5a0b74299872507da32ba578c155029d266e8c385210a1e0e544cd8d591aee148428e8c4306360c1c578499ba30e148428783950a3a266c5b7c31b15e11d1e028821908a61d1c25c808e959f15049b6499b96de15048c385210a1e0e5417c93750712266c5678b2726da36924cdc1030a42143c8c38395232a4dd41c482f916de266c1838ba10b722f7c62d93778d261a548f64cf9867618d25efc7130e2a2fa42a081fb0e22147428785810b5616b41fe853506e218042fe8cf9087e2ca45ef86110c7636ba9bac2f916de1504290850f230e0e546b2937500422b3a9bac7150e22247458d8553003e2c5c9b68d710d261a5c8da5373a366054a9b6c7150e2216042d585ad067605549b6814e9637247438a87130e1e2c542db8b1aa6e335dc6ac82ff1a852dbe28e85210626143c8c3839516dd4dbe8d98605235d4db6388870f0f2246cc8f291af064a178423486bc952735c46aa82ff1b491a6634c869f0ea125669b5895915254dae48e87150e1e2ad42dc8ab8a6d30bfc48a53678b060d9419a5187a6ce1cac28e8521230e4da24cdc99b123a10929b4c31316df0504578c7150e1e2dbc48e8aeb0b6e2bc29b3d18718e707ec38a87130a42147429b8c7297df05745f75365831604828c3c541230d30b617f8c2ca6c74adc1794c2d985a0bca9b0c58306694d7e069826d00e14d7625f84a4a6b709c40bf53598b924d5e9708596a6ab0e349a9c193267d4ba630092e8a6a30be42bc533fa35e46cc3f48b4d267d4d3e21682f6a69b10b4962534b87120c8a9a4c4f307294d1e0c79206a68b3bec0308f38a687018c7805341969a1fa48d9838d03264cfe986814ea34f06348d3533d806a014299dc5730c614ce60b28a96a66f07f4091533588464cce1f983eca66315240aa811b03b20cec2c8886307e61872997c55305a94cb6211932b89364ae2994c05b0055495e0aa9256a64f41b402f8f9aa64b0d0c975532384d606d41674cc38d8e1afc26192fa98e331c463782ce997f330c65f82cea64319cc2af531f87ee187230cc6730c31475e0a7815523ae045a8d3cbf5022e05548d3531d86920d0c7544e9986920d0c74c531ba35e149c3f487db109d4c6679983011b9d4c5e91f847ca62b017c79c53138716) (ReplayFast.packedGroup 6 0x145c01083750a3a154418981fb0e261c3c2e7863b075617842f18665178d0eae388870f235e18bc8d9846902a208b454681910755154e056825f0a42145c01083750a3a1544189844f00ee154c2e783431a8218ec33a86408c771c54388863a8ceb17a4690464195a618bc8dc832105e1173e01087150e261c4416582c117262e5c5ca85cf0c22155455386751645154e6b58d510686214464c425f889e02b40108da704be00846b482f523722b4c2f48d3484bf147429085510aa60c4c010844f1b4e01dc05681fb0e261c3c287842304be19043328da90ce6178c56988210abe4714093839508491906010871305820ae42ff86011b5236ac1228d350ce608e45b445538042113c6d380771ad234d42f491af15a61fa48dc884f192d113e010844f0aa634d4010867913e9154e22780ad0aa2148428e8313259e00846a787130e22362c2a9862b07e634d42fa8c6a8aa7008428e85170a1e17dc2fc843f184e36ac24f8b5e889f02b42a880210e2a1c44290851d0a2e113c2a9867906ea0c4c2e7863b8b1e16445da45cf8e2a1c445c9858d172d154e0568077089e154c0af85cf00c62ec466e45cf976233b22a9c2c1057217842fb85f90bf6091456991b90a1e15440108521072a30242e4838925862dc45d4444f815a1484287844f0bc2154a227c44f015a14842878553872a1544290851d235e46cc0a7818516dd113e38987110c561544290851d089e107c189444f815a1c5438987110b9e113c5dc86991769113e0fd870f0e2602b4388862d089e154c6b7866500ee18ec34c858b0c822e5231dc0210e2a148428b863b06ea35041a18b928b9f02b403b87150a42143c2e7869907120e545cd4699815a1c4c388862d00420b2c16085550d322aac9d08a588d331c4c388862d00420b2c160858b0c822a9c33ad3a11499190638987110c5600842908517083e0dd231dc6790a3a143c21f80870e91173e38a87130b922eca2a9c0210e2a1c4c38885210a3a145c28786370c8218e45d58bb3177210fc2c5867906ea2e52227c0210e1e0b2c160884127422ab203bc0771afa472c6ac80771afa2b4c8dc8821004235e405685c9003e156c31d82f480ef35640108d79015a145c28782c10572113c5fe85e10bfa17fc5698d7f048a127c4108ce500ed113e0fd87130e1e1f748dc922515a6178433381f523323422056c0ad0a42143c16582b9072a0664562425f80424ac212ac02105960b1c16082b91b56057c67b41e78f1a050641b85c2815b02b438781410bfa07ec34c40ad815a1cd20a0c0ad05f215440a08a931b6e0bac339841f1b6505060a085f90c02219c33981e682831c4412a84690e1e06441168553003e1c4c43386730c7a18e40a08d6b0c5a0764411879f03ae34920a0c8670606154c00f86390cea095422782f90aa22064293882f23ca050400f84d500421c1419d934b1af230942c985cf0b2e1bcc257825f0f8509562a9801f04aa18e43778867a43235ba39acd71060e316a377c2550bc207ec38786998e26199404386668cdb0b2c15c81990e2a354468c8343031e2bca1f3d2550321095612a8021183a35a20a0c2e90281095617c855104aa0cec17483e68c5f208c293871f23ca4db40a743e7a6e2149c1a191e5232e35021d5cd7f0686355212ac71d015a35fc17c80210a42145c12a837505d64e8c1f981fb0e261c3c3398d7d0bfa199421184111ae648341f0425585f215441749370815b0be401087150e261c4429085170a1e1a44524801f1742095434b86950d261b3436786cb015a0eac1f38375179a127c336871d0c5e35ea336c7150a42145c01083751032474c2878bcd093e007c0fd87130e1e0fcc1f293910cca2f2431d82db1aa50f9e175841f0e3a35ea1d5c01f00421c5438985210a2e143c6068b8917a2129405880b306f6025c4ce8a1b001a0a2c27182d38192084e9ba8758815b0954524801f0d2e1a4438a8713015a304c5c440ad84aa292400f86950d22145c28782c1057202b404b84a5048e2dfa056c2f914920cec12a82e9003e02b426f8213003e4ddc6a142139742154417c833b05d20f9a056cba105f20cec12a82e905a619b422783ab0d9a1c1440580ad2492084a336cc2306863092169c9a31975084e34882f914922e8400f82550d2a1b3436782130d96154416983e786864dc2169c5170a1e127c00f81fb0e2a1c4c388870f1a8635441a485fb0c5603249c88665132218ec5e3421386761c544ca82e901920d341a48d42815b2e8412a86cd089e1c141d587c1053e1fc419d86cb1492007c34a869105f21c5428b850f04260b4c24f8b7f05d202b45e38a130dde037a169c2551492007c34a871505a602b40588a130516037a169c33b174209543658a49003e1a5434b869105f21c54389871116fe0ba45e3863b16f60f9c9c8862b16ee0b4c6a8421390ce1a4401081fb0a2e143c31b867d0432084c34c866d093d1a6638a892300ca2cca12acba11492007c34887150e261c4438285170a1e305c2278c4f093e303c34c8a8d09aa2e3440c8b8b012e20bc2c98595075612b412a899f015a1cd450e425581e2097400a82548e6b03bc1458734a6eb0a7c06f4c4f8e221c4c38a8a49182e0be45d0855103f6313c9ba85350bc217ec40c882f0b260cec1748bc70ce635ec1a18d50a6eb14cc0fd85350d22))))) (q (q (q (ReplayFast.packedGroup 6 0x2adc5f585c90b1e2f0c1ba853b0cf50b7e2aa82c1059600840bd863b0a42143c1ca899d0a2e29142c888f506ea0b7c29d84250cf5291638787110a5614b412a86bf045a1af4234855505820b2c010817b0c7614842878395133a1c5428b936b156a17242c588f506ea14ec54442558aaa0b04165802102f618ec290850f072a2674388870f057209546758d7f02be291455b8ab90d2e091454f4a45933a18ec12a855519d6057c6bf82c1059600840bd87150a42147434986cb1af6151434dc53906260c349b885c915511a4e38a87110d3509562aa82c1059600840bd899d0e2a1c4412a891d07124acc673815f029e46cc349869b8ea216dc56046938c7626745dd830d235e1724349801e84ab155416082cb004205ec31d85210a1e0e544ce85170d364dac8ca82550b221b2c47a837505be0b8c21292e28d37155416082cb004205ec31d85210a1e0e544ce87150e221a6c12a8ab7156a162c200469b8d364cfc4cec0210c7614b429585210a1e35e41ca91c5133a4e5c6d58217164d286e57485eb0731267601092b48c1f008495745558c76152429e85550c1d184656b82d88c1f00846ce8d790a42147428783950626471421245558a4218ec28b925b0a7a151c2a487150e2626746a18d7b1aee17242aa86110b22183c302860b157e044c59b46119aee148428e83131489183e31d85491a86148428b925b0a8e35ec29e8d770b921554296852b0e221c3c2c886cb1afe1af430788191022156c1848c428c1f18ec29e8d770a8e35ec2a4852d03f61c54389870f0ce618443078d7d0cca4e0c59681131575155638a87130aaa2f4452e86050c1e15649c7499d8a7a15244ce89f59a960d0c290863b0a2e496c29e85471b421c4c388850f072a0c345e18323178247943028526933b151c2a4899d06860b846a8499d8b92148431d851724b614f42a487150e2614745e88a5d0ab20c4c5c945558e2a1c4c3888bd314be15545eb4867819a00b2395c15f152d1c1697085988ddf155c082467b804219ec6ce463b8c761c14377872b10ce26743658a1b1b252676433872b0e0a18ec4ce85c91b0614f44fa499d8dde219c31d8691133a1cac0aa87050a56145c28782cb058e0b0415c8593067605946388337005a03342514a1b8a8e27d60af8cec90cf1cac37787050a5617c44fa85c910ce46bc4128b4d2482164c19d8337066a0e0423485c302961aa2433c6ef0e0a1cac36580631a6e151c43349f5953614f4395870500c6219e0af8cdc90831d4438a871118c62c0a395c6ef0e0a18ec395801f0ea221442e486cb10ce17c442086ef0c761c14395801f0b921d4436588670a7230fa433cd830a72364a395c63b0e0a1bbc395899d10ce27d46c185c90b2a1b2c6c9854719da20648fd91f1188d27d631d87050dde1cac4ce88670d2214ac28e85170a1e0b2c16382c1057214ec29c853d0842351c6c98ced0d96166440c833b069a47ec19b8c710212128c0ec881490cf17943498d930b2a14e4433499d8dde18ec62592e090cf17246c1472b8e561bbc38288670be21c4c0fd870f0a5a199c0fa8bed133a4d5a4d1c8250b2d26762dc8af690cf14ac19d86ef0c760cdc23485f10a5a07ec38787130e561994211870500420b2c160886702f615242a3853d0226043c8c78923133a17246a58da1241a4dfa4cec5170a3a108438a87130e22305c5fc8b39148a2f7c309912692471b2c61f48678dde1a44382871505820ae4433858b0d2e091455148678e0a1c543888ac10b72085c548472b8dde1c1431d86910e56214457886ed15920084388851d0a2e0b2c16088671b5e1b2c491853b0a7a354c21083f702f62af2491cda30b924b842ca48678a72151c6d18cf5103247ec8f88c5690a3007c2c587508e572b2438a87130e561bb43a886cb108214ec29c853d1aa233cc40c91fb23a6041459282d69083007c2e487130e221cd42a285471a9633bc40c91fb23a6042416d81d907e60622395cac90e551cd600f87510b923042395c81926b220bc6d185990a721b2c6d746ef8c761bbc90747258e4a17bc8e447259a7217b469646ef8c761bbc59a4705804218ec95846f3a4124802377c52d0a561c443878bf68097012c17b469982561e12340c7410ef119d624c83368c831a544f3463b8a5629a416582c105721cac565824905460674340462f86be0cd22e7c2a305820ae412280210e2a1c445b38b6b16c6162c667805f1a69154e20983ec85c3172429085170a1e0c7c1ca807705c20e2448e80ad24b6152465985ce815b008438a87130e220b2c160817b19ce057c56080ad157d0b8618f80770a42143c1ca85c90aa2008430187150e261c4416582c117d62fa430786050c222f748d78b2905c22d34212927f022206140bd854b12b20b8c2c88bbe8757148416582b9033a143c1cd83ab06761faa227c8210f610eae0c98be084bf0e2c392413186761c92056d36f029d01de290850f072a113c1d5807704be02b42a887150a3a0c6c174833b0aa6008438a87130e222c7c5da8bb302622e6a2e7c0210e2a1c4c3888b1f17a22f4c5df81318d96181448e81312565113e2a885210a3a0c6c227807704be02b46b587150a42143c1ca85538b920e245cd43ab80ee097c22780ad0aa2008438a85210a3a145c1ba83130aa6108c1d58d51068617245c943ab8a42) (ReplayFast.packedGroup 6 0x7ec389870f103a08e41518d390cca199c211830d0b9216e469880ad0e2a07ec3898577024e173c11c81f511ea208c912811f19f90c362e788f500ee02b40fd8b7f0932149c29a8d2d0fea0cb49bf83e1061a3482042c2c1057209142e780ad03f61c4c38780850cca145c33c8d390472247c03b80ad03f61c3c0f18b87065a14d233cc1fb0e1e1c4c3328077015a0b2c16382b90dda078c102819910c20cac29a4085815a1c4c38880850a2e18ac1f985cf0cf619e411c892a8cf314742878d210cf210fa33dc5cf11ea02b40fd87150e2624ac293823915ae34e433d86ed1a6221443608574925723d42e780ad167646bc69c92410d56247e03192cf15e1145e2e78daf25822cea042c0851a6e018c21d8d92810b1c4c0fd870f0cce0b0415c8245015a1c4428b850f059618ac31681991806021448f892b09460a8c56f492b80d602d248fcc03031e2fb48c948f58b9e2a3c6018c748b9f173c61493791b6d1d2648f82d88b9f02b40fd87150e26208c91285cf1b4a15dc093937b1a39173e2e780211b562b4c41091af104a02b416582c705820ae447a892b05f2254c67b87490b92157492b85968e930b2c16382c10572254c67b80211b561d246d988230b9e207c413871f266224a464e495391ea00846d587491b661c5438882cb058e0b0407f815f02f634f40f98a94925702b417448f58b9e00846d5807706760d7c63b816526b1173e0108dab0e9236cc2938ad70e2a1c44290851d0a2e355447a8da506262a4c2e78d9b08420fdc16a8ba50b162e8a47ac0ad03f6334a2e7cd551ae2149c56b87db0a4214742a882ff06260bd4211807705ae0b6419d83f307d612642e747498e92149c56b8b350cf22a4c6aa80ad0e261c442fd8cd88e93208c91287130e2a07ec0568577024e347409181f50e92288a3f1c5c90b2d1e86271828b251d10962db8424889f113c569478f92fe27cc04d8b6c8eff126c05b4761953a254c04d89b68ebf24ac4dc80a313691d6e019803108011ca606487290ea713fc3af469388e61c720f1c85103c519ee2e48c06875704cc090430d815a4a8a170c23b02a50b3617c899a81b30be41794077859a055406c80ad004207ec38a87130a42143c16582b9032e0e5c58c814f0f1a1e448dc91e500ee15d417c88410eb60b841798d6885c310042c58afe80ef02b403b80d9004235946498d9d061a213c5be8322859b0b8405683ab015a045c16582b9032e0b8401085210a1e0b1c1cb8b19028e0b346b48c87177a2f82166c2cb0572065c290850f072e0b3421180d9015a07ec389870f0cf619942fe8ca7195d19ee16582b9032e2c64166842301b20b1c1028692859b02b433d8117024e0b3233dc2e1015a0eae03b867a859b0b2c15c85210a1e0e5c056811703f61c54389870f0a2e0b1c16081470aea0be416683ab0ea619a4332876103ea17f43c28245093e2b8c6b84753815a1c540fd87130aea0be406c80210ea607d409187850f0235a49a08c868ea70b2c15c819701b2063c34943ab8042345463f8be715650b36290851d015a1c540fd8713022e0b2c16381470aea0c5415c81970a1e01f43bf843f0a42143c1cb80d9015a008428b841105da01bc1bd80cd059a1e3c68a8c7f17ce0eaa166c2cd0ea51dfe04180870a42143c1cb81fb0e261c3c28b82c10572199c21d85fd093e091405e877e8cf702b40fd87150e260b2c163867b027e15da349c0ad108a346c6b791ff0fc519b611c91b48c7717ac29340d99a12322c06c8d7f1a52181611c85f31455036668486051a523424645818d05960ae40cb85210a1e0b1c299839b01b208146ac8bbd167903660fd87130e1e03649418d7c81b31c540fe8aaf01b216dc568460b970a026c4cc4605a442305216fc479047648a2088c82f0fc902b616f80ad0a3a04442b585210a920c7216fc111015a15ac8c8414982be0d0c48a4111815a008416582c10222043c0bd41118c7600840a48d79015a049c30285490a8e14f40888d7b1aee172416f881910224dc42ae46058c7605240108d7919d6057c170c5210a1e0b2c15c839b05c1052605681490a7a1e82170c19912b1052605682cb058e0b842a381488aab1dc408342e1804215542a482e113ea3672170c6050c1602b42aa8549024e00841708d4f0cda1a4a34dc3450c691a4e296802103f61c4c38789db0ce636a433284230a4e1f6c9618d688cdb0bfc6b442e185c21816290863b0a2e155492d85490c09182e05685550222148431d851724b6152429580210c16369c2e4866c8c1700842f285e705be17246d58d8b2442345216fc7150e261c4416f8b390c0e305a302c0210e2a369c6a88c530b920d0c1848b928aab464405644258b72100216fc7150e26320a12ad273101902b64ce8555004218ec296852b0e2a1c4438785210a3a0b2c160817b04aa1af435f8469045a0b7c48e842502be1a4c0a687910f1646cc8f291fb015a46bc30281090c161a6c6bd46058e1e1c44295852d04aa1afc11682df123a008431d899d0aaa10940af814d23661af4234879123ca02b48d782c1059605ec34987150e2614ec2a2830d1af617243028abe815b0b04165802102f618ec212815f0d2624741c483250686162c6a08545015a35aa212cceb0712339a16fc55505820b2c010817b0c7614842878395133a1c54388851705be)) (q (ReplayFast.packedGroup 6 0x2792571ccb918be0d246654adb8bde17a48334ad182ba0412564c2ff25492b1607880f5002d2b060c985c2815f02bc069c4c501a5106e2308420882b105420d80ac957f0d7419b4abd8bee2a0255dc5fd0b021b1a55cc337076e0ce255bc5810bf21b743624ab589820dea559c16506922482557c8210ee52ab61dd85dc9557152420882ec923b130402483bf12392aa65658499154f14cc1f846ab86be0cca134c58504d10ae61db86010572180495c86ab07dd2a9620192709547101c21a83ea953f14742738336953b153494b4a9ba35e2d3493f4a958a4614641ba8a909527059c0824a9181fa03e40144a8f887e0222546cc45060e360206cc7db01b12a26646849918f12a0e0958a8325991e4e3c9810494d304ac48a4a5f996a0c046194a5d8d0618b2526c6cb0bca1c12109c213018d292604684b9071d291613086d6946f05540844a2b800230aa511c30905fe30f20c0c175023505f60be82bd030127d61c891fc938700c414380e2836f08740db814693730a44075843909d60fc24dbc35f138505ce0b9816d00ed26d60b5817100ed267613787f693331b7435f47bb8f76062222cc4590d1125fe1de84e7073925e61b28175005525de2a4811892b300f439f9394925724ac4a9c38d0722432a4a8c4c30dcd24ae79a83891e6d248e27486b70dfd247e0c886c70bf21ba248ec4e5015a115c22a804891eb1524431833705d2117427384bf077202b238ac4e50e29231e1a282d6917f150c2d948998d961872430d1870dad21461a28845a52a0b6a420c11b0442045a3fec30905ad1f1602180088f5b0f142ee4795a19e0c04860437d822e09ac08c437986fa14541bc476f89e61c023a8c30105ad1c9637586c68e371b342af44ed89ce13b41f84719892e4ae238ac45703c51c4e1c683268e2306e413280768e1f091405a46cf8b5a16bc13784cb0dc91b363ed882a8d8314bc29485b30b5a0f042ee46ab88aa19ee27680ac8c7f125c19b460f86860c8a2e7d19f23720bd431f81228ad711643464569887617fc1f6455b84521f12103c279040e4a02292c4bd2512492436c823b019114761ae93608a1f09cc2d486e68907120c0088015117d120e4a8801311310bc6099855f105a048a167c56b0ad10b2e0b2930723d2053a163c49725c90b061b882e88573130426383ee854b00b401481bb00b509362c0925c803f007c991424b803e1eb210bc01f090507ee00f924283c7007c3fe414d803e1dba081c01f24f902b600f852480ef007c167402584960ac4126401f829a007c01285f9187e01dc00f85850f2a0b1c15c820503c61c5438980ad1632040c33985c9042e2c52081c14d00ee007c2c28795146d02b603b801f0b0a29a43ca872515a646e405681fb0e2a1c4c15281030aea0be40c7891d1a0a2f6c17842a580ee007c2c28a690f2a1c9405681fb0e2a1c4c1528d1b1b462fd42bb42a580ee007c2c28a690f2a14742878217087e21120f1c60f029b01dc00f858514d235843ca80250bf2364c3928ad31042365c0a68d830ce61c6c2ad8307188d0536389871503f602b42bb812700ee007c2c28a690f2a365c3928ad3233e34445858122810b191c2e2402580ee007c2c287110e1e0b0415c88c680432f3c179401f8cf6007c2e7818f047233f200fc5cf0042053447a80850ea2007c15291af248219ec36686cf0b1a078c16082b9048a1c3c1658aa50d5605fc011802508ee064c00688df0e5225e233dc8f5235e46cc1528085003e1d442c6814e854b183c0a6411f88d22b82042c021010a1c6469a4085829a021436085f70b9e047c49182a4823f047c2e788f50d2e19ea152c2a500ee021429988f5235e20945a685930b861cd619d852187020cd2152c2a511ea16e48d788250296165208fc2b90a42143c1658199073a047a152c2c105720914152471980c60532360c6c1029919ee2c685b925d9053604285cf0042053438c85fb0bfe1cd433d93a88e6b1bb46d7467b829a021438c85ff0b9e19ec11c86cb05820ae4122814d054b1c5438882cb05491c660a685cf0042021438a871105960b0415c8d8b15e217dc6c982451a5a1b2c11c82a5971616e40ce8ae4829b02142e780210ea205342fb85ff1b261b2c6c5414d8ea2007c2e7802111ea1cd41528d8b0b1a34b411c88230e3e464c0a642a580421c6416082b9010a09142fd80ad0e2a07ec38985750ea2007c2e7807700421c3c290851d0596078c2c686cb25822a94152817e8e6b02142e78021108236746c185fb0e69210616082b9048a007c04285cf00421c4c387871b0bf6210469a8da71b5208e43398b909083172400f471b804217246c546c1986a173a33dc6ed1a7119e63058a16873302744bb40858732008404285cf05820ae469a824504722b6c01080850b9e34d411c88f523690e6601080850b9e0b0415c8d35048a08e41cc451795ca2b9c34a8ade8733008403b80ad03f61c4438782cb0572066495a8ae715ca1a5429a832f16210cae1cc85c4861b1c6c08442a395ae214a042c0ad03f614d42e78085151a23d403b82c105720a8c34a801f03c61634195824515b64bb2151c5cf010a2a3447a807705960ae41518199023e0cac57a815525d90a8e2e78751010a2a3438a871105820ae42dc82451715047e8ca8840810b173c04286cb0ea21bb416082b9048a) (q (ReplayFast.packedGroup 6 0xcec15f8519056e0cdc19985850dce335c3b78a91199603f407c82bf0592317c0bf801102ca01344aa869512ad165619d80fd01f20c7c0148ae288df03dc07c80b900a6332c07e846f02aa05940138c5e8b2717bc8d7446f80a603dc07c80b9012211bc65c875b18f111be02980f701f202e407e82c9057e164c0bf87551962024463c80f901f600c40a7879115ae11bc16d459381ee03e405c80530b16317c63c80431865162e07e80f9004d0e6e23f88070ec6031a1c7c5390d0615d210ac8370b81036e096936881af10b49ce409180a603dc07c80b90122085406b80db0a320afc3748ccb0b922bcc662414b8b2632e206dc0db071e094c06b8215012203dc07c80b900a6332c28882b70e0617f436285851972052c1cd858b0b2731e42c6c38d0fd50e6e28880fd01ee0afc29182c9142e22d44dd84b102fe0034394838d073627f20a5c0f705920adc2c6814b033a272a26ac2b7057e0b141648cbf0733018c655438f81b603dc4f084b101fa22b406b8215012203e405c8053199614442918519056e1c0c2e48cc5018216143578cb913ca09842c5858d13be479c1bd838d001a1ca2060c5fd057e146406040d7812203dc06b89e70b720e644df40d781ee03e405c80530122085415f8519123e16140c8869101b60b2415b838f01ae067407b89cd04ab064c63c40d7896232e466585c90b9a172c28c82bf0dd2308407b80ed01f609fc26a85b90b6e4cfc1cc890701ae26f431089c90c7209521ccc2c9056e06721c7c0f705920adc50c85b9033a271210ac05301ee03e405c8511056e335c10a83218e0208c6118869d0d2e2862118c64113c1085607b80f90172014c6658cd70a320afc373809101b6308450b89e509621a8c12986a5144a0854190823119550c8607b80fd116a06cc07682af088a032400780110e09085607d80f71216082c10c89d90caa2882048c05301ee03e405c82bf0a46146416480910dce335c2ed89e314261a7450e41b7855e06b622280c6812306b404880db00a603dc07c80b90a22148c16482b70bb61c0c4fd85fd036e1b243628585269106de66580f701fa148c16485db11661bac07c85bf106a20bc2c98595067600440aa802f18bd06b604880f70a220afc29185190592247c2ed8585072a27ea048c0db00a603dc07c80b90a460b2415b81ad0122176c50f85bd033a271a048c5230592176c07e80f71166287435781b70122271a0dbc0f701fa22cc50986eb199606141c080fd01f2170441a882f0b26165419d801106420554198802f1d0106b602980f701f202e428882b70d92064438185fd0d8a161409cc1831971036e07b80f90a460b2406d85db1275036e07b80f9127224c405c80530a220adc06d893f0d3a335c0c887030bfa1b142c28cb90272060e1c68c78827303dc07c8523269224ca06dc0f701f202e40298ccb0b92331407e888f076a06cc07d8903127224c461080ed057e146437386e915e61a444a0891f04fe13542dc85b70b0a32e499f80d7125a1884313893d126a114c31c880881af093c10881cd0f71024601a8c7880a70244055805281831c8437486c48123014c07b80f9012202844984091814e014e50a85230592024407d8a15122e014c5c18453043204e407c897501fa236407b89e101da0afc28c82c903660ed406d860b0dce1ba406b818304b209740608b2115421c9c00093a1148d035e07d891701fa236407b89e101f20a2c06b8287050601a43a38adf16822bcc00081b7148d060e0d98a4881b706cc229821904c2060c06d8a48830712f41da879680a704e450a80fb122e03e44ba80fd11b203dc4f083990a3e0b1407682bf0a322c440298215041608445238b4116422bc432a8b8100d20ed427181830dd21a2c2ad860b0c6e2d9425e84510f41060e07d891701f225d407b89e101da180c312862116ea182c25b844d10c104e650a852305921c34048c5db1701014e50a8b2516222c6407d891701f225d407e88d901ee27841cc851f058a03b415f851905920abc940838f0e9606b457a92890f0e2d945918a47000202445ba8b1f0dd21a3c30585510ada12f43f08139170203fc1da858d00a62a840068182964728545928b1116320e645914b2581ee278407c828b050601a432a8b40962303e450a897501ee278415f851904b209845908b110c152c8e07d891701f225d407e88d901ee278428f80ed055e4a040d6928915ea2d942ad8b1f16ea11340464af5835a114457a4b1f8c06187c30584bd0dad2c6607e88d9035e06cc5238af117012c5628f80f7042a08444d789d10c4a156a57fc51f058a03dc444887d0dea18dc34586030c3e2bfa329c511056e194c3814b118c421ba2378c0f701f2026c32a806901fa22c41da82530a3e03b43f792f9120a285c0c886031b6a1b5c43d86f10fe1195628882b70caa1c0a585c5230592176a57fc6d7142d2bd6001808e942b027c50a4af38a220adc35787210e05285607b80f9101b029449c442f901a200c21749978a220adc38043998d22144415b8701073124264cb809b1429241604d84bd142d19fe07b80f901f6242404d890484ab1c2c10c845304aa19fa578c523059215bc2ef439981ee03e40348519057e1a443738ae5073203dc4f080f9013225d2573c20b2552038a572c0f701f21a8c34b8678873303dc07c86950732) (ReplayFast.packedGroup 6 0x2b943f0887b10e221fc12e84db1416196c00386f10305097607e80f7002a08bc04d88b101da1fc41da86f5030618dc00340c3809a147c15f85190fde188455d86e4801f03f407b8015045e026c45882530cfe01342c4851f01da03e42919281055e2bd44f6825d001e030c3e18905097612dc3c78a030b420b740c1831d0aa201fa145c5710bb9030e07b8015045e026c288852307260e744fc400f81da08bc129928104ba33c443e87bf09fe03f407b8015013622c402685890a2203e415b80c3009e13ec00780110ebe1e3c2d481390db21a44190425d81fa03dc00a822f013622c4129804d0b1203e41d783b50f1e060c2d085a502721d7c007852481871efc3e184ff0186013a12ac4bd0db508be00a80f70132278203fc1b3076a01fa0cec3b5101e46c20c1c0f701f2265404d8a12800f03dc07c80150a220adc37f80690a3e0b14346867f01fa15bc2b6819d0306000400388e2833b03dc07c894b013626ba0c1cc590dda3152018c01500622e0a09cc01501ee03e433c40e181362592018c0f701f2242200ac04d01ee03e405c801518be00c42c0822f1972038426a92b908464b5c65a4015827203dc07c80b9194603840268031156e334407e82c9056e060c658819d0332063c2938ad704aa0b6c00980151125095616282bf05920adc1f983f725ca32fa0cec0f701f202e465180e125b5060e2c08abe827303dc07c80b91972060c09c80e10c6904e607b80f9017204e20c1c0f701f202e465c8ca3009a00c42c0833b068a32c40ce825d0306095212ec54102aa05742d78c9f022e15c417442558676328c2a082e905f232d417992d90fad067607088230e3e06740aa920a833b03dc07c80b9009a00c41a28cb10a820cec2c08523059217742d7414b8d5a4a5a070c0f701f202e40268031156e33442f48caa818b467c0e88124818317fc21d83f08063030407b80f90172335c28882bf0a320adc38080310dca03dc07c80b9195608e412a85168183265c01880f701f202e466b80f701f202e4655823919a217940c291b4806303dc07c80b919ae0314301814b018200c2064c83f0b8900c60268589058a03dc16480fb13c2245c5c384e3051603245c081b3076a00c4070876b09fe234c02885d1000215440a38a46806303dc4f082c9056e00c40ce8ade819303e44ba804d0b12097455085a30b4a2e145b684bd04c20044064425d81f225d4026858901ee02e4155825d001e16845c284bd01931b6c2bf80c8829703dc07c80b9029632aa0f0c45303c10e66376864e829703dc07c80b919ae052c11c8151236617cc8d742d38b0608be1b28336829703dc07c80b919ae08e4062804d058a0afc16482b70556052c1cd8c5e829703dc07c80b905560134006822f029632e2155c15501fa03e40178c5f0026003c4b9414b82aa0d9462f815d168e327a062c0f701f202e466b814b018a32ac07e80f701f208e4456889711be233c26b84b10516096410940c5857e146407b80f90172335c07e814b05561b941cc8c21009a03b416480fb0fee32ac11c88ad117a223444b88d709ae16a42d184b1089a0b4c46d83ad03e2202c0bc9249001a03120a5c0f701f202e40a58cd68733055407b80f90172335c02682c501fa0afc28c82c9056e0aac3728399193e057462f802f07370d9465c84730f4e32fa1ccc2bf0a3203dc07c80b919ae03f415586e502aa2d1a169c8d50d4623aa117c0f701f202e416282bf0a46146416482b7063e11cc1bb8cbf0123103c029c5fb07dd013607c839b01fa01340aa8026809b0e6c026833b1521013602680f901fa014c46a88e908de226a029c2bf009a014c07b80f9017203f428c80910dce335c117899705570aac34e869511bd0aae46e86a3120108be02980f701f202e466b804d029703f446c80c1847232aa048c091045e052c02680fd01ee03e405c80531996144415b8585161623dc38185c9018233120a5c0f701f202e4029814a845f013402980f701f202e407e82bf0a461464164891f11f2176c2c282d311ed02461cd800d009a03dc07c80b900a6024411782aa85a7109465c42ab81fa03e444b8691199605443c5882f055609842cc42ab81fa03e444b84b109ae03243ac8805073211f2117c09109ae0e6c006804d00a603e407e80fb04fa08bc169888a845f024426b869107360afc006804d00a603dc07c80b901fa14641178cb90b0a1d5448f8cb116160aac2588253019211fc4028758855709f426b869101fa03e4451846b08fe201c15580de88d7332c07e80f9057e146425784ab114e166444f86e91066187c5798ad7114a4cbc662422f857e0b24026805301ee03e405c82c501fa148c28c82b7063e0dd4237822f0b2a12bc255846b114e227c65f840f0dd108be1178caa8b2b11bc04884d7012209f4026805301ee03e405c8ccb1842144407e80ed0a460b2415b8595053e176c451858d084a172c2e68ae711521f0444a8703088e198c450459580a6037c048446f812209f426b839b001a014c169c4b104a60b4a1cdc04d00a603dc07c80b9199603f415f85230a320b2462f817f02ca0e6c1bd8ae311810e6e07b80f90172014c02682c9057e05fc6658c5f02ca03f445e88c308de1a4444882530962024426b831f073511be07e82bf0a321b9c66b869d1189013602980f701f202e423785951972)))) (q (q (ReplayFast.packedGroup 6 0x3d042f58f4293e741f42f5907a93db3eec4f3c5eb1f79079e0c781e72335279689c8537226d278e8a085372285278681f853d2281277e2fa85e9207e151c8a249d79f2a14f47fb46ef869a059c37749d1a47a165a1b9c36b06e5273e0af814e939b2abc3d849cb8ec61ffa4e4c9c90a7e14dc8a649c9a29614e48a849c7a28a14e48a049c5893a0b4a4dfc2b502f526f60c693989377127419b49af8be2435a4d1c38d10e51e4e096818f0f25265e11b919a932b19c4375866492af255c2a285411ff525d686e853721b5087e10f868e92e70e2c6478830915322a48184965884620c24b1c9630a9215048274963a22a150c81749579f9214fc7e3495592aa45a429d911692ab14e42a291129297252c2a1854722d9252e827853f20a124fe4a5853d127d252e4a58f8e9247248c29e854722d1252e29c8f92927f151c7fa4939927e150c49c493fa2ce14f4827493d8ff20ffa49cc537209924ce49985370a7245b2499d1670a7e45a2498c7390ef1248e8288539209923a6491854311d124b62a385451f0d248e7c385411f21245e48b853f0a8240da48bd0350a8a418a485c16502a12426484905b0a8645fa484c5470a7e4162483c90720b6152489049078a8e15148184905920a416c29e917a920b151c29c905692073b942a38e8c9203240429f85412241240688f854522fd23e6770853b1d7d23de77285391dc123d61a68167003923ae74485491d5123a62a48fc691b740942a490c2909b3e4c2a48fc88f271e4c9cc478991b62062331c8170cc504de09b87891099238e1a6892691bf494c17948dd828e045246dd1d3124d23662f485f32309235e2f4907291ab127419c48ad860222b2467c6c90f41231687285f322f9148619d852105e5230e39f803e91833f3411b90c8917b1bac2e248b58bea179c87848b3808200f2458c6cb08d522b69b187509153150482c45bf826a16fa453c30105e52296184813512291bbe29391af10322b5c41291fb0dde0b5a3bac7750b2d227e79c85f31edd226e2f885f51e85225e2f385f5204d22562f385f51e7d224e4d187ca91230c04618488f8b8602849cc488d825a04d470a46ef8dde165a445c2f905cd163e17f91fb23a6204408289270b1e157243ec3f30e910dce1b980ac90c304b40958dd6907f0334037483582561552419c515098e0a92016c027248e00b2407c26b02f509b60f9826d00dd2036184880690134af40c14807826a1d22070c26d04d6038415e826d04d6016c0134805826a041c00587310ef11fde111806e8fdf009c1e183748fd71b2c35447e1871247b23dfc469175d1e8608485990eeb20943ba4797870246f23c7c81923f647023c3c12d0aa91dbe3ae91f489770dd415240e1805a0f0c01340a9851a01da051c3590975027604e80a9125a028c4e840a98152038204ec963164202744e7476b86024a7a3afc3431bfd19ee19c8ab90cf51d6e29683ee8eb314b41f6474b871230c23a3c40d01a201ca394c0fb01f201b2370c4c30dc11c9e21d866a8e0b05dc0b780768dff063c9cc46f180be3cda36dc423258d1b6696286ad88462bb41f846978476466a34ac30105b119fe3bc81068cf3338c78946638ce2186a32dc4bf098e0cda32ac05f1e69194e16c91d5064d19060318efa8c7f07f43ea44d589aa3c9a31ccf730a6e3de2313c49707dd18863e982f48c333be4305c05f1e3d173e18092c88b9b125c19082b90671172e0318f3c8b7f041c309855e8b7304b40ee81068b6b055443345a383ba168640f8823165e209c90b861d0b2204222cdc33b10cd165617f8c6a8aff4c243e5456f8472145a2b6c23902a1156e09682ff0e91149602f8ef88a2f057c9098bc48a1f017c780450180c23bea271c30102561d2226ac0631e3d12ee1b180ac895f128c00344a987024d9a253c33b066d078607981e0833b1c340ce407f81ea01fa23fc0ef0f41081e127820688df23d419a446b8bce4c7a223c5e30c3111162f1924e86a709841a944258bf64b721d7c35d153d0eb638485b4871f15341c7439b897a29121ccc583157d05162a2939e82870514161814287270c4455243218b0a18fa160c165029d0abe25e87e0809b150c02641818a860602155c4630ab509762a082c084670a4c49142318996143a117c54905d108462e7855e835711a421183f083070c2416c413984e6132437340ed8722065458940cb8bd60e62061c4a90a12129a050cb4d0f01026e26186e480d306d40cb404d82ea045a018c52f0a520d5417483b9066900be2748700802b1aec122400f8dd209343724007802a001c0558007002a028400a800701ee03e40538930800f03e40038975002a03dc4064007802a08bc007802f0466001a017c0fd01ee0054117809b1162013407c870d0e12060c50b85a10b4627cc0178011183d003e07e80f7002a08bc04d88b1009a144407c82b7035606cc3af81830b36168c00787010e0617f4362400f81fa03dc00a822f013622c40d98183009a03e40d5875f0b4a27cc2d189050272094c2c482310fc221ec22280ca800f03dc00a822f0136094c33f80ed01f20afc28c800709fa1404223844d08a611445058a03006227b43298b1500d233c457f869115ca187c372400781ee0054117809b0cfe01342c480f9001e082c10c821113ae00c44e8865500d2030c09c89050322) (ReplayFast.packedGroup 6 0x53c4ad891311961e34008919f18c228ac0904a958a22148c1ca80fd18da355c6838c890722065446580431881294e2888523072a0b2415b819902aa03f407c82bf01f605fc014833b1446355c6838c8907220654935891311961e348dc82f300063102511cbd30b1a3212124c511057e146415b8248928b144415f8519056e091424f800683c3144415f8519056e078235cc51101ee03e428c80b7093e1ae446448d181ee03e415f82b70efe1c3a124c249094a001a464c581244d22be1c4838d19091b0e2f192da8b4f2c6c0a7459f831a2e3a194c1f30e5101a603482c9057e2a440bc431d87c601ba034c06905920afc0bc817b06e2347c16280f9057e03ec0318d450e5201bc20981f283c3090c57a410d80c234aa03fc3f3130101a608686610a32148c1688377057e03dc07c82b700fe07840348329000e02dc121406985a2147c291831d056e01a41da8c7d192204cc61743b581fa03dc45741e1821a270203fc2bf059219840bf85a7058a04340a385190a460b441bb85a90b4a234428f868f063a162415b8069138203f407b80f901f6295448689a9128a296452b88b7145a1c340d98219097a09841da828703c201fc26b84e114a60ca4527410d8cc20b4415f82c902fe167c2d385a511a205e4086851f058a148c464854d062a1b0a464c51f058a489c2bb868b0bfe2322468c2c9057e05e408681f10231043608687288cc32f340ba82d1152a234451180f901f61ca40378bdb02260f8c19483e50a6a0adc03482c501ee0adc07d8089040a153433085de94470b44464c51f01f2146407d872900de07c421045df93820b2429185df05a2147c18a8bd5119223bc64883911ac527065118c490602358a468c51f0a2203dc15f8523056e0cb42c28bd69193148c168851f062a288c2e488ef15d616f45db48af938223444648037115d234607e80f711a12f562918511073a0b4428f8315192a31346b38301072223ba5e6cbd506760afc164817b06ca2f3235cc51101ee03e428c84a1093e1ae405a4bdb8a3e144407b82bf0a460adc003824b04852f5e003824b04912f5628c852305a20c7c1bb837502ea0cec0aa8bd50b1a31ea5eac58d185e31f40c78a8297a7163463e8bd1831e0e242004bcd82aa31046748d0714d20c046ab4bc9812a10640374bc7882e107405642a383060a8c2224bc584522f0e0dc8146977b14f45de4bc185fe4b225dfc34523b12ef6945871102351b8e1c885c4841b1b8c4a8820d0dcd2eee22d846107d92ece79283891e45043e086810f0c652ec611d82391f09204613786e486170bbc18547a58a5214bc2d544b38a92045a225c1b926b5095e21d932a841b102c02941e5825a0bfc61682f318621f4c3ee91b9096647ec4089225020e157c0918257041a112c30981c703ca1e9432e83ff17570f5c56940a9843602a25d4c6dd0b022adc35f84e9097e12824e8c9d1029d2e8e3988ad700160b640458ba187e601c223bc12b246111d65d08ba308ea11dc88d4ba3a24611e48884ba19f9a3f0c2398fc09737427c840834d1d392e5e21c83f09717196c5c54b9589820ca42524889906e2ba23d9c8d30f651bb63768f94869f0d3c4444b938bf60fb42a28b76972317e4319862b08c6089434643bd80520ef415244c98b5e16ac13984c90dc92e36298852f066e0fbc1f884c71717115433d4b7796ee0baa5c4c3450e392e1e1a28324970b0f245c1c0cd00512e061e285aa96ff2ae4953833896fb091414880b696f7033405b47158e2a0d6c0a6833896ef0bb438a83ee96eb0d7c1744b7182ce042257bc18f15ed2dbe0f88bd495770334016469986021a62552c54d157524b61dc8aa4833b03d40ce407f8e1a01fa23fc70708fd2136496884c8b9b16142e6491d923a218a324c5e30c910d4e384835294bb14e452e4b2d8a722cb246cc5f511b10ebe2c183ae96db033405a4223844607ca5b5c1b904e605fa5b4c26504852d9e36e86bc96cb2cc40c147c5861204d43e24013a3e2004c0044b63825a2b3a590c1d9011601c252ec5f714b92c6658c8b2096bf1b749364b41a4fe2dcc1794b21a372467c1798b21024126ee2c289ba91ab161446a4b3d831e04842ab85c2967715349314b3985fe04b43c24b3785f219c42bd48138232046c09381551026048259ac3c10382176a599c5830e412cb62fb86830c552ca62c185da964f1b742d54b25867616ca591cb230b02160c8714b23a1f6161486e41bf837e016a45ec5310dba2adc35f86c1056a217a363c8bd0d8d2c860939350963f0a6c3814b198b8e170a58ac5f90499285e36e8a17156d2c4636e8632961707f49004aff868a3a8a57ac4a1000d2bce1a2815d124112be19d85ae848f0adc28c82bf048e12ba578c6cf02352bb62f785f521592b9e83885ef21451dd63ba8104834f069c33e4ae58f06048a571c18f139d2b7e11d9234957f07742b748cf83b2233a55dc683071e15ec0e08d008197207c42d80ca954b145428683bf09460cca54fc5f7153d2a862c29262953f1a0c3184a4983e229245a340cf819e0a92524c11902aa049c9b24a47831e475a522c6830cc928862f7905c8c5b1a0c08d8631027304e43164a199e86179479f4a178d7a285614987029427132c1bf4a0b871a0c8a501c6330c5615ae112856a93f743ac2f190e887cf1be41f3866693f3)) (q (ReplayFast.packedGroup 6 0x1a2a164c93124390b162a082ea857f0d742c185aa856f17943f5428ba3ca4d2a0f0c155033314fc5af4099a5a61f9200bc099002d065e17c8048821b17a456940fda556048a07cc12b020d03de2fd83ec80d3010c46540158fb2216c3ea400f947229ac01b89b2800f003c0034011833248d2007c10d11a2003c0868069002a347c6938011058a03f407c8523059225140cb8549022e009c63381e101ee2ad435c8bd70a9a051a07bc469064a1f9c4108549022e08bc1458d3302ca03da145c2f9024e16042d785c70ae2157469741e18a92045c29182c906760d241178d330b020a2c2d74197821a01a44a2800f002a347c6938011032d067e2a085b2832f003c66d82c501fa03e415f802718ce05740cb833b069234cc2a085810b661b741944197801e03de23483250fca47e4640921d186d01a624c849d0e1d0056007810d0a32148c0cb82d106ee349c0088c6708d203dc07c80b500d208b4359801515e62acc66d88bf1a6504360078cab021a0afc15b8243001e32ac23485110a32348c0cf81e10022129430086bb1a4e319c07b80f90a46146468f8377068a1d84192815d02ca1f9466d8d3323a623242a18581124e16bc6978563022d07860078d231956147c07b80f90a46125c69d823b0d76347c61b83150602277404c8970833f1aec0078d1f032f162c3308a9081f7108c4b9400f801e340c07d8c85032e1e6c8cf9200832f003c68180fb122603dc07c805f196a1ca405a81d9045a075a07dc00f03c203dc07d81f503fa2edc044400f83c203dc07c80fb000e003c18e40dd87c60222007c00f0a46147c36081e1062622bc0cb8511072e017c16282c9028e0adc0fa82050c6e15a41f984130bbe03746a48d75033e324206ec0dd18723104617819f871630c206ec0fd01ee03ec0cf832d02660bc445b890d13521e1433b87ab006613743a780dc865b294c683419f81fa03ec47089190002293a0cbc2c9056e07840cb8007001e148c28f86c10626125c457819f09320f34288832f076a2e54196432f80be2a220cfc511056e0cbc380819e865b148c2888bd4801f001c0f080f701f203ec18e800f03c21b040038913058a0adc0fa82050ad215342ff85230a3e0c5416280fd01f20afc28c82c9056e104c39486e503b207cc29e85350bb61264196858316520cbc0cb802902fe120a2edc5190a2203dc07c84a5016a08b40eb879d103d003e0f085230d82147c18a80070a220b1407e80f701f20afc28c82c9056e03ec30084970936296c03784130e520f8c0f98089002223240078375004e08140cb83970bb6120e241805f14be32c252dc1e1000e0b1407b80f9056e03ec2a68205063b0c740444007857e0adc003824301ee03e405b46c18d76078200ac2bf056e005235dc0f901f61044037467d882215a2123c35d0f8d07865e6824717ae018c6868b1b0e521aec6228c8d0d8219f403182c5048e0afc58d872903e6244c5eb86bb1a1a07846468c4501f603e403782f905ba296c08b801113761c3a546c39105e5296e16280fd01f20afc16482b7024e4674013818d18e2048402192aa8cfb0b1415f81f31b1e03f407c82c9056e08bc33e8127233a009c638804311df06341c88723807a4934090467d8676153408b857902aa19f42d28d99149a361a360cc8d188a343428f8511058a03f407b80f90a460b246c08a8d0636051c09988b71352010c0198c6f149e1d541cb41e19a1a0b1416481e10a9a051c08b815525b51aee16282bf0e522c6c2a481f28bb715342fe8523059209342ed467d8bfa148c16488c90bb5177e68b851f058a0b2407d868f1b3e31440a383070266243452b845304321c8c33e42478a3e144407b80fb151e091c489851f0a2203dc07c852305920adc2fb80b5016e1c3c35b86bb0d6612740cb872100220e5c18d858b0bbe14d40cf86c1115e2ad417445df8a8a14fc45785de848f2f5c5e9851f0a46091c5ed419f8a460b242ee82c5028e0adc0cf83b518fa30bc64888ef026629542db8a5a97b70c6c0a24bd38a3e144407b80fb17b62a3e5e98a8e97b7147c28882c50a460b2415b8247062622bc0a385dd073a067c1da8c7d185e32440998a55145a16ec5274bd5873a0cd22efc5df17a9091e2a6853903c3091c55081e097af147c28882c501ee0adc07d843f040a02225eacd49187233fc6a68133089d2f4e16282b704092af62c08abc979b018c6ae4b1b8a3e146421080f901f601ba387c24701ee03e415f82b70e1d091e2888246922717d44898c45122617a462889130bea17bc2f0841316360fb2489c5e90bde244c5e68dad082617bc2f98db525d2017c66a4bcd8bd217cc489843b0ad2104c6d8932b00be3342489c5f501ee03ec6868c8d032a2f3404481f5191a3574686851101fa148c16482b701f6067c1ce83911196244c0018b5a979b17d4646842303a635740768d0c976f10ec6b64b1b98aa10ec6224af5881e15a2473c34902ca2932241c3b501fa03e462e8c950906239a4e0c193143522be45789c11a7d2a562f78ac894a70e2c63e4a2b8ce60bc2511c33b124122be4e08d49060e30e2124d26b033346849004069849223444a2401180d2294c0ba85110a460e5416482b70332055454a8a2305920adc0cc80fd01f222bc5158c7d18ba063c4ad8011119528ae16482b7033203f407c80fb0326) (q (ReplayFast.packedGroup 6 0x44e42f9862917123b323e2c01325d2023402a84230a7e0bfc17a87d30e5a1d5c3148ed91c921f147af475785fe023421182f50fa6474c49383450c4214fc3148ef08c4317cc56440558a5a14ac24c85cd07dd004e04684230a72151c29f860300c6017c02a890120b245e47f586291dc6450c17f82f50fa61cb48fd91d3124e394c09a801284330bfc64d88e281b7116c037405580be018c046805501b6086421185470c423e346f6834b1fa1188602f8063011a015406d82190c0618a44818dc30846018c764834b861204d42c7862081b715147e186291d7d015610c85390a8e1514031800d01b640c40b38f471c5e441418b8143008604d418388b7144e06ec02a40db869a036c70183090ead036e1a68167114a38ec06d8e14843314e4031854720ae180c046805f1fd218a447b81670a8a4474728821906960c048a04629819a01f431442198a72151488e86030a560cec1a1834d14ae4572046c5390a8a180c295806300be154c4088915172a2e84046911d1ca208641a5833b069a295e19a83bd11ed0d2e29c854720ae151488e8a69214d08661808b7e811b20445d0805f00c6154c48a85470c060234483821906961d5e16b87c9233e1cbc7018f13207e403c61681330c470484004c03500110d2e295833b069a0cd41de8e8c811b20445d08b9500c6154c2a2808d1c5e47c43bc91fb0e722edc891849d13760cec7a3921d1d7e03345e480b701ce028a10cc2ff16fd023603185531022017c48a8b950a72151c2a28317028602345c58e14811b180c09a830923e222943bd8a510ee61de41a584410e5e2e8c1ff800b0c461ffc52b8757043202321dec0cd07792e865ca805f00c6154c29c85471fd23e3402f806317163e825cac05f00c6154c40889150a8e2e540af8f8c972b20440aa805f00c6154c48a860317422e540b28902976f17cc40c4ba180be018c2a9881102be24525cac0cd10ce2f240518493171b039c05b49158a72151c29f8603120241648bc8feb122a05545c688670676450c7b4839118592e3629f8547172a416248ace53061204d429591f1122a1dcc19d91b9066a0e0417991429023154c29f8063102214e48bc854720b22e345c590a8971b154c29f80631022457c02f8feb0a8e41640aa8b8d172b05747714b938be646025c6c603120214fc4338e530676450c7b4838b115920462a985390a8e15140318811206244740af806321062e2e0968b6317160412408c5530a72151c031805f10220cec1a1834d1fba45748258ed510ce39140aa909b23e22d8c5c5d1fb03a62062408c55300c620445bf82d70fa2485c29c8547207e45049028e3a96ff14e48a08b77861238ea314c06f0c5201b2408c5530a72018c408830105fe3942408c5530a72151c408806322ba412c3c481d5039e145a408c2d70f971f2c3f4934a8daf0fb4240814c88f7136c36b42758136204413a807288a30f1c02d42018412047410040f381e612dc23d4137876200142ab8136811f0a0c27080e28007000c1058451011d2d7e20482ed08121d6a5a1c45701592ca62f885f51f792c6e2f385f51c51154e2fd855284ab098412a4ab381e212f48c382ae952307042b887ac8d1f0c44938461f8c3e1a3a547c68701591c5638a8e7902ca3e4252fc2bb14bd1d96270876482fb06f42d2817f02fa0de41358976927b119c115868a8daf191c37a46338e1a47ba109c4dd04250aae36b893d10ed011e1df857305561a342fb80470c652a262ff843707e1297e15e826f04e6046c09f4a5b83263c9a529c263051e01da349c5f10d251a9e2f886a68eeb17243ba482980c601847d847b18b921ec42cb8825105128a603180611f71277608382d903b22e824e6c51d0a820e64081824690b33cfc44a85f31ed6120c7bf469d82ca216434e8150936b04d44e69204932b0cd44b8c103066d25161af832c92630e240c79228923b17b43ae930e8317062c0924465880611945dd852d05d5148e20785228e4706543914919877202b2489c12d1c1e0bfc70847958f2a0c1c18490ba921b4a6c841440182be1002470c18f26e61f5a468c77d233e47ec08381cf15a5232604a80ac917f2d0c08448af868621ee2f38b2e835b06b443d47f784ca090c15a81788fb3057475147ab82a21e6e3c591fb25311d8609580631c4d1d3e0af8ffa8e531fdc0f9471582ba057c74240078822001a388c4230a4e1f6c17b83911ebd194e180838b0ca51c3e1fc84d314511c160ae81088d830fcc2118bc084cf02dc1338244842b172410a8ad28d77396c70281dd1c491ae62fd840f000d1ace300824c8d4f11cc8f6467ba542416233bc0631f5919861c5883123da108c23483ea800f001c1f64625a44604822efc26300ed001e0038b768bb7001c5e345cd800e2e2a2c5c00716fd158e003867a8a47001c5c9451f800e2e32054c0070151146600387148a23001c5de4373800e0dca241c0070b99028e00380a288df001c3824415800e10521dac007136905ce0038172872f001c48e42b9800e0ae2197c0070e210cb6003846e803f001c00f4217800e085a0fdc00703f5078e00381e2829b001c0a64103800e040a194c007254d02b600380ac80ef001c03b40598a521b2c2f2881f104e21bc30b89950d4d008e0118058863b12cc4bb853d045e0bac2d285790afa153422f8625044a) (ReplayFast.packedGroup 6 0x59c4458edc85c7015402c80130a5a45b488a85e908221c441f640558a5a126402a83f080b30164171847d0606004c2a0852d248a104423483ed084625cc7bb85e906950c0e23e85410a9214ec17180590026018c8bf8d891b0a45e445485e903ba3da41c588190a4e47b48fd88170fb6041c1798831060615641e7861a88fb0164009806308fa448488f85e90a8614dc818911d03ba20648fd8107026a38ba268c5270fb614b436c447d8026198417183798a4e1f6c980852723ca14b41f88469232d0cfe083812d026a383a171c05900260b8c884910b0a8614dc2f4902d220e077440c91fb020e04b483f42e380b215042a4853b002645448a590430bd2077440c91fb020e04d471f4059867e0de402c82e30ef247948fd847d0026018c9be914488fb004c2969245082211a4247848507da0c9421a833b069202b417383c726fa2e0c767433f86f2016417191fb0026018c19f847d26fa3daa23ec8190be617bc29692450822126c2b48f80867f0164171877923ca1dcc8dc852d07160c9c234896500b20b8c3bc91e507160c8c19f8347064e1dcc8dc91fb0026018c02f881910620bcc2f985e909a2110c23e8d911b1a48fa1bcc05905c647ec1bc496592ca0fc21bcc01306f22064330c5ef0bd22e2412b912e86f3004c031937d224101660098063144e198429e8059224244742f48f47220a0e2c29387db05e60c1c71740598cc214f451380130a5a01641bc843b0ad24cac1f883f308d22e2490f8f4b16fe3d3a5c4c5f30bd244c21bcca270cc214f402c80130a5a0de489785ef0a4e3d2c3ed921f035620c21bcca270cc214f402c852d0bd220642938ad3102e1f6c42b837907e62dfc5c4842326560fc4234921f1e9d2e2641882f517120c1c71b84458faa071c2224b898a7a3d225bfc5e9235e490429387db1032205c29686cb0c3a072c3f584690c2f4c041f84379944e198429e85e90a4e1f6c02c852d26020fb202cc0130a5a441c88585e910322b4c8d7881710ae490402c910d0c2e0fcc1f792e907da11a4887842306f12a660e887d48c2f19cc2f484450c2e071c36587d5265a443a02cc52d087615a499583f107e6443c23480588cc3289c009852d00c640c481690370bd2206429391af102e1f6c920866107e62a641f8842310623c3254cc5e900c640c4234849b20762a5636587eb14d3072c30e46618a4e1f6c3308f0c944f004c296853b0a92289c53492450822245424d856903b24104822904915b6411c223c6cb274a111a534ca270a92295e031903e944f152429d8063144e241c82b8f130bd20e2c29387db05e60c1c7014a278a9214ec009852d248a104448a846909360fb42b481d908462b6c52b921f144e3c6252bc9731e29289e90f88191e363c7440b87478d96111a171c01300c647040ec81cf03ba1d1c29d801300c624548bd8a2700e60b8c72a91f102aa059c4338ee4944f004c03180cd1dca059c499c34926b12456296841107da1fbe03e80708e8f0c7c89087471c6a4b3484447478b1205540b38ec3019a219c3a387ee91170334433802d05c60af416181f300e51d5e2f487708c534e9430d43798faa07443f5434b8a4e1c743ed833b11160bd2046c41125d1004e3ab8379122a0d2c009808d0a8a10ec499910d0f4e18a42f7846915323aea499c013011a10ec1bc891506961d5c21185450f4e18a4234849b126617cc2f79132926725cc38e83491cd10de60468013122a01541a583790eae108c2a38545205e18a421d8ebd220644640b385ef173220642938ad3038e47ec3ed88570c9a48cc082491586960de4009808d0846151402f843b1f7e3f2c2f785270fb61efe17a83071bcd1bbe90f8efc86970de43ab8013011a108c02f86ef06960d0c48b843b1fb21e9c2f787be86972454009808d08761bbc1bc85390a8e151402f834b1f123f6404383171bd2050c7ce8135061207f451e434b811a004c37783790eae108c2a3852d00be0bfc31082f50fa6474c16c83f30c4e3e5c1a58df6922b004c046843b0dde0de4211805f1f9e2a547f246ef86f21d5c009808d0846015448a86ef05fe086417a87d323a60b641f992e90c4218a476f46ef922a0234009805506f21d5c2a389230bde40f431486ef1d8d248e21d913c922b0de43ab8013011a108c1a188a50be617bc48b843b1229245e17f8c9b124d24568ad88f788264ba2452c52d25e51f1629391d30b2f479499243798eae004c04685390a8a017c1bc8fc5087618a43d3805522523b0423491130bde2a621bcc013011a108c29c805f06f23f4c21d8ff70bde149c3ed91f51bdd0f2e9af806e86f31d5c009808d084614e429f85450c060154452913712461e9c21a84390c52126c24280ad1dae0de43e2834d02ce206429391f923a620bc3ed801b05ae165c17b804105f2171c1c083ca914b004c20987570026023429c852d07de4ba42348baf0f8b17cc2f7843b23151d5e009808d0a7214fc2a2860300be1d5c8928ff30f4e104c02a92e90c5211a449991891dd617cc5c44757802602342a3853f0c06017c20987c5122e3e44821805525d21d5c4a547c5811a004c29f84230c06017c3e28fd512ae10ec54a8ffc8f8b004c2a2853f011a108c20992e90f8a44b488485f31c66204629383070f691f16009853f011a104c97480550a5a0fbc23487c522aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198699586c125d1145e0e7802d001211f61a283a98a5a4bc207ec4690e3902ee0ae8a9680ff0af416181f2805b03f401680090026018c03f9161226a17a40ee847d22ba14dc8af8e45060202ec76a83a906761b4484d447d85c6391203fc0fd01fe0024009806300fe145c223847d1c76198419d834507523b2228bc0090a2e1b4e1c48c2c8a2f002417f80fd0026018c19d83450a2e07640ee8ee5102a219c1f98e5502aa04d43bd451780120d1419d82ff002603f403185170bd20ea4772451785fe0b8c1a2833b1b860ea607f886702aa1c8c1f988be80ff03f407f80090026018c03f8343068a278c1d4853722f63b840ee872307e61ca21d4c0fd0012004c031917f1dc607741d4407f81fa004c031807f03aa073c2f4917b0a6e145c8bf407f81fa0024009806300fe162429b89e322f607748538e510da30c040958a6080ff018c03f8dff22850ea607f8e530e4642a41f984e280ff0024368875f01fa03fc004801300c6017c6af8d5b088e45141d480ff1c7604ac03f87228da3018c36c908e87533b240b381090f421de436986d10e722b5c8f2801d0036470c41d8325018e0ea438746d98ebe002233dc3430f1103f601680090026018c07e847d0cf61b642f4916112123dac1a1825e8db314b42958529088a412c7ad909b244e0e440ca8a9b22bd19ee296852b0a52018c89a89df207e489c94f91428c230e347a9452187120d0c6164445871223f207ec063120a27842f480fd2096415c1c485370cf503f6296852b0a52489c29e91790ebe457205dc34d0db100b607e80090026018c308802d22f617a42228e50805b1e3c05d87350a7a14dc00482d1002614ac03185211caa380c016837f1b8626ec1a68167149a395a290c0bb0e6a14dc30880fd00120b44009852b00c60c0429087eb06fe00b448288178bd2149a3f5c0090c220c04290801313762364293478f8a6e1844004801300c645fc2f48e53088b0c042908526817714dc30880090a56018c243833706720cec1c080bb115a394a05dc4870a560cdc26680bb045a0ce41c0833b0a7a1844004801300c622b422285171c051cd629b86110012004c29580631572127446c8735066a0e0456991b9114e394c031852b1572127400486110e6a0cd41c0801311b22b4c8dc88a71cae39543a3c4690472207239ac01311b20d6440c852723f61484180853d0a6e004c03184451c06370c5b88e528e53394427190a6805b03fc16880cd0e460fcc32d84210a360254152806d0676076407082db03e61f441619217146e00b2391c8150e23033407087288c2303f403189e10026018c07f844701fa018c30885e9138d1b660b392d08c2303f4031878f13c50c0e06a80b681fb018c07e861106061b641718e3a8db30c0c07e80090026018c2f488d91caa26ec19d8661861204d453043038c220c0c52b46118012004c17f859311b2113a2c9c8d513760e0419d8c2c8a4314ac253c7db15ae0bcc39a82d688fb0bfc5bb444f8a562b4c3c491b90a410c0e07f80090026018c18189df03a617a442c82ff21560e445d343038a5a14ac2949227089e4af4181444f86760cd41c083bd089e3da472990a91dc6010c0998722889f0d3454d8e9f032a39ba223d03f03ba45121a5c75d114d0bc61848afb05e21e0c309861081fb073c0e381cb03b20024009806301fa150c222834b0f92467c57d90ab03ba403a1a5c52b06060d2c25344459c06077472a434b85a2154418b830903060fcc0398071016201ec59f433f87022352181c927060503f640c8823235e474c912924101fa0cec3c4830396ee0b5a07ec52b066e26ec19a8469077a0c0c19f80fd0d510cfe8578afb1cad0c0e16885510a9603fc8bf890311c6451207ec7eb0c2a060c7294059832646d2004c05900c603f407f853d0a92241c88e85e91c5e44148418f470266002207ec05900c603f448088a90bd20774181911f1c5e14dc171911c860714ec2a091791ca60b8e09a855481fb016403180fd2062241c29d85e920ae380c81f900f02660c1c227400995a6002490340fd80b2004c03180fd224217a40ee8e2f106a420a07ec53b00b2004c03182e3038e07748bd8f6b228a3954855888d060e03f45b1804302aa222c77242e382be14ec02c806305c63d9c72890a7031a11da171c1091716018c02c80130eae42aa004c72f23720c1c00482f280b3015402c830305c6150429b911285c7016402a8303067e25542f482e30696444c29e902f079f07743c7434b80aa14b429d8549209a49140ee849b0ade45aa19fd1030a7644da181c05500b20c0c88185410a920154009852d227244ec81e85e903ba4914208849b07da44fc22389228607015402c80130606258c1718541222e19840ee881923f60cfa181c05500b2004c2968303248a0fbc1f891170cc20fcc211843b10322b4c88c881710ae1112181c05500b2004c296846909360c0c1f683f30822445c330911b103246bc3658817248229a43544303893611a402a80590026108c18191170cc2446c21d8ad3235e1b2c88c885724822a64354430380b215241f184230936121424780550026245421a843b03b202b418185ef0b2620642938825102e1f6c17a82f905ce0cec1b4834b20a21d1c82a434b903247ec5cc810702ce155c76d8c191dbd0c0e2a4801322ee414c2f98b9902aa) (ReplayFast.packedGroup 6 0xc042f486d88a9714b41f683f3079e0024009805f0a963e9c7d285e90b45152e1e780090026017c2a581d9039e07747eb8df30a4e0c040958ba28a9714b41f683f3079e0024009805f0aaa3f5c2a58fd48aab138c6f88df30a9717a42d0447d879e0024009852d00be3fd47c78fa31fa6077423e83ed07e6138c6f7447d80be00247e983cf084610ec7fb81fd0d3237ba1e7c0090026018c02f847d079e14ec2a48ff51f1e3fa40ee84110ad23fdc6f78fa3054704ac15143cf88fa0024009805f1f923f142f485370a7a3f1c1e78f8688fb0024031805f08fa21342f4854b0aaa3efc29387db0ada108c3df456d80be018c004847d109a17a4474854b0aaa207c41391af24823efc29683f107da11a41f9856d1f9a1c643778fc08adb17a454a45558bd2017c004852d0a9210447c483ed084620446f0454b9f8615247c6447d80be00242a5847d12ad152e07f805f00c6004c00485510a5a16242a585551fda10441f685691fae108c80085ef0a4e1f6c17a83071be5155602f800908fb17a40ee847d0aa9145e24b924488fb04d40968de284db09b403843798aaa04d46f642f1825a0a8e0fe8734843314b429592e70ac5047e18487a0805b05742b64009823e0bc40168055001211f421182a30a2e0864700862106f2392436085370ef2391c083812d1c251886009811f005a015472585e905e200242d083f325d215bc72742198a5a14ac29492270a7a392472382190c42370431c8e4e8a2f0a8c016847d0846047c02a800900260c0417a86c10fa6474c16c83f325d20ea429342a3805a11f421d8435023e0bc402a8009002644ec28b8e3912461a2489f92e90c720fcc763877f05460d3489b82db0a7a1f4481e92170f991a2602a8e3922760b44296852b0a521a443c383f307de201c81e92270a7a44e43709137062e1a2436583090ce62ee2403c7710f9b041c095908c8f0f1dfc15186cb226e187429e885310aa40f456b921702120b6c0aa81670676219c763447d823e0bc401680550012004c296932b07da0fcc1d4847d227638e489f877f0d96187441387770f9a0b6c0c1833b069a44dc763853d10ce28dc81e477fa27227942a18309100e40f223ec013005a015408f932b075214b41f683f305e20024293881f0d82209c18083791c96226472743a98be617a48ba437985fe0c0472385371c91047e01680090a5a047c23e8379075210ec2b4932b07e20fcc234877f0be6149c26886c107160bfc1808dd70a6e37623bfc02d0012004c3bf83010ca61b0440b8f7e8eff004c72f8ddf0bd20e2c26843798bde047c1bc802c8753047c016800900260ea4368852709a21b041c583011bb90ea600483a9068a11f408f802d00264cac21186391dde14dc7798eed0bd22b2231cd32b019a020c3bf43a988fa047c016800900260ea499592e908460fcc48b82db0f9246e4418863887530ea4368c5f30bd2463223ec11f005a002400988a506861e3c2f985ef0bd24634995842323be3df208fc2f1005a00240098517023e1b4441d847d1d16229476685370f0e3b2a41dc52d0a5614a491388a510b11b4608f8013005a145c17880090a5a14ac29486d11076489c42cc47d1d9920ee42c883a90fb0c2409a8107155e157a42cce9b02ba402a41dc47d17323a2a3f5c34515ae479497546d1802600b428b88a50011165e2968ad70b2d047e009802d0a2e0024296852b0a52047c91386d1114a424a368c013001200b428b811f0a5a14ac29492270da214f44528e3f22960c243d0915318e615a23d0c1fd14551b4645291508a2f17cc2f785e922b2095c8ab411f85e2002400985170bd2004c004802d05e2145c3d0811f114a1b423c7c52d08761e3c2b446d185e20024009883b03ea0bc40168009002607f436881070ef21ddc56b88270fd60fcc39147eb8c3619c439391531c8614dc0c1914e8e4f14b42948726823f1e840e881f5005a14b4294900b03fa411c21d866f26560fc4375811f20911e863f58009005a2294178800900261e8441dd0931c2214dc8488723061204d443e47a18da21cd691581068da304b40958e3d0a6e38fa28bd0451c824254391812b07e626043a4834306122722178c02d0012004c29681d9038e073c28b86d10e6a0bc43d087eb03ba033440a806d07e6425403e83f108d247648ed833b1392219c0aa8b628fd7402c3798f0e8f433a2c0ee8ece85e314f4296852b0a52489c45291512126452c1788e3e8e6b1b440e7802d001214b429585290e6a489c29e86d905fe0c044528e588f1f0d0c1f983f10ebf11a48ec47358da2073c016800900261cd40ee86d906020bfc72d8537114a397239ac6d1039e00b400486d905fe0c047028537114a381a368c1cf038e00b402a800900261b4439a875f03ba38043bdc3010db11d7e02a90511c960c0485086c102562b9239ac0550a7a1b6417f83011c8d1b6636085268da3071c01680550012004c89d86d10a7a44dc71c82f121191b0629687db15ae1c3c17a45178a2e073c0e5802d00aa002400986c10da21b6402a852d267224e4394c2ff0a4e2b2456b870f88464ccc16c46d9839e072c05d46d1a276077481e46c18a2e073c0e5802d00aa14b42958529244e1b0499c91388d8314b42958529244e03fc28b800d039e072c016805500120b4499c89391ebe1e248da818d1735)) (q (ReplayFast.packedGroup 6 0x271e2ee82b504850aae25a82aa938323f4718812d1c1d1ed61c889c08c771ed431d498b890a10341f543318b0a125c1984981871a4bd438946af86ba14741d7895482971abc0a5488986a2064c444878c92cb20642e4923892af17fc1f8495585da0ba41dc85da927f064c3a4492383e201ca48bc0cd004d24569c091a112511cb69bd91a124151b7e36e86df06f51bf637e8ae881171cb48fd91d30016022c4ee42a18dba0a82489c2f3186246e45d549098766202a482c96b1316191c4c748e38dee238c3464901826a244a000c1a500024cf247ecdfd206604cc80448ef89b2136c536422b88ce08ac346428985120a141408a3a91d3406c031903091c70b0c2ee459d8996167437348bf9d4a3a7c75388f71cf522a60f184910f7922662c28330911b1f9c8dc92c48c2f1f6c30b488b86aa02b216ec5850c5e2dd490a83b905b921662fc853f162121562fc858116cd214e0338088909b07c45a38b6f178a18c241dc53b000d01b6066806c9057149c1c88a34902f14b4387c2ff0e1e49e2403c601000d20162a2840f05d51f3690a835f0a560cd23dfc75905d51ebe1af822e8f1f08dc91447878bca149a3bfc4e509490a56146829501691dee6ea80631b9d1dde1c593528e930e445a047278276045a076c1fd01d91bf65b982f68ddf0e2c67c82ec840f093c0e282070dc31ebc11e40a984c602a236cc4e7076e02b2197c6fd09d213bc1f5421d851a046c08c821d065d1a662a68a4485bb161420a82dd09220cda344c38b05e5146620892450a6614b419b851905d513c627884f51551146616e83ef07d614cc28c467f925200861c880208ce30d343a845bf8bc616fa336c5ef0bd2460a113c227028d18fe11c8a968c4f0c1c66391f08c43152c9cc81cf245d152e0968ad31032467c8fd854b0245186e0c68133238e48d22adc04306920b2a1bcc05f00c600242ad8fc30aa20de417582ed0c363f74176833b05d60be47e8825f1e01186e1df835b06be0f2c2aac09506350de602f80630012156c7e18ded1fa20de42aa8fdd16ea3a0c7808fa1008604cc477455580c6017c6f68fd1060e156c7e1841f1fda17a4222437980be018c2ad8fc305ba37b47e88307083e3fb42f483791e0211147ee85550659165e3a0803c86f3017c031855b1f863e342cb81451fda17a40ee83788b2f017c0318f8d0c36165c310461b85f2017c03180090ab63f0c2a8808b012a0c6c6f683bf100a0bb40ee861a8c43017c0318f8d0ab63f0c7d0812d27321df48fd810703b20774038861b883e3fb22dfc67313b51686038821b04d9165e02f806303263c022b6cad323722a322adc05f00c63f447808ded1f4204cc9c087830fb627d22aac06300be16147f8844f83260bc21e7c5ef10310bc62f9866c843317bc065c1fd15ed004e1c482f28013018c02f801300120f3c065853d05e208647f68fe90bd23f4433d8fdd05fe113a10cc555019614f4004801300be3fd42f48fd3079e086436c455580120f3c065853d00be086417880130aaa156c2b688171fc515b617883cf0012004c02f878f05c622922adc6c10b2e3f3a2aac05f002600241e780cb0a7a08642aa8ad70d820b647eb8de907e615a47ec87a11f39155629380090026017c2f985e905c6400c23ec43b0e310bc602f806300260024296852b0a52032c913853d1fe63fec2f483cf1fd63f5417f86d885c717bc2f490008433086417f9310843349447e940cb8012018c02f80cb1fa20f3c03180090026017c0658fed1f1a3e8410c83fb07f207746608cbd05c60bc40958dec85e30f3c03181070ee61de48dc919f15ae048c0fe82f505e60b5c26c83a3085d0b8e1808dec8433018c004801300be3fb40ee85e9079e0b8c3a48fd105fe0862171c12d04333fa429b85a11fd5032e1e7800900be032c1718f831f120bfc360878310a60bc41f9821915f6378210cc05f0012004c7c985e903ea071c0fe861b04323e52178c3cf00be00247c4801305fe1b0442e8f930a5a0fb42b484230c7e3e52171c013079e032c02f80090a5a0bc417f86c10ef220ac17183ed08460bd43e991d305b211f40968b390a97071c083447d9f4e16fc6f142e3879e0bc402f801300120bfc360878307e611f47d385e903ba0b8c6f1447d8ab6071c41c42f180be004c0048fd71f3a17a40ee812d05e2041c7ec87730eee15a48cf882707e6048c30d81f5043319c439340cb879e0024009852d00be11f429b854b084610ec10c85551fae3f547ce8fd90bd207740fe85a1114a0fcc7e7862701963f6a2aac2190a9610ec21a8439084611f429b83cf0012004c295805f0ada155437786211be617a44528deb01461e5c19a4621879e0c0409586990d82071c33f42198a9610ec21a8439084611f429b83cf0012004c295805f127e3e447c18f8913ae2b6c0fe88a51f161884051848304320cd46f080871f2e1b84240814d06021b2c5a246219f2239e41a68de123ea4adc3a845558012017c2b685551faa37a473f8fd90256059c0fe8ace8aab0f3c004801300be15546f986892001155602f8009079e1bbc009852d0bd207742aa862125fd1bbe6f88ffd0d1307f434c462188d22ebc3bd8dbb1bd60d340b38497149a37da2b6c3cf0012004c02f8fa71bc615b47ce45a3869a2cba2a5c47d0a6e0f3c004805f0a96378449f8f890adb) (q (ReplayFast.packedGroup 6 0x16243018691001e14d42b280e3040a03d435f8855003e02cc45e83a1078603bc03c829100ee068c001816914e62a2c52c8a43129a24443838449041629ac26f80f282d31f0412a8948800721dc43c84b911a6174452a890f1176000c52040f58aa2162434884f7053213bc42380ad25d20e841e18ce101df03bc27d80f510864a2436a8a6b09c226ca07ac0f509c222e48d88a6681eb26c40b489a681df03bc4a38a4f1172299c5318a6b097a11240ce40ef81ea03bc11940f581ea28c2077c0ef0f82202c4388449053e26a451689c3116d003e01b85f90a7e1b743158581001e159429a400f8bf214fc36e862b006e1a1c59685810b5608140078357015a124419c400f8bf21b7442c85810a7e18ac11285ab03de1624301869104020ab41d083c3001e0a6407781b514ca26b45288a6f14f613841a741b5836a136426e89aa836b08ac0da8a6b04672a142dd8a38845728c453180f58b7629c2077c0ef01ea22aa007c2ad074208ac01b853f040217e436e88590b0218ac1128b2d01c616ac0f785890c061a4435f801f01660a241c288ef001e0a3c38483130c8e250c51e8233147d0c4e1898a74870b299453e85b714f10d3e224880a855b00dc29f8201028a08ac36e85810b562cb410285f910b218ac11280e30d0e07bc2c486030d2202b426784e9092a1afc670801f0512003c1bb800d055a299451985bb14f10ab61478353129e191c4a1428f9516191c521422b806e14fc36e85810b562cb410285f910b218ac11281ef10aa2adc50b82930a1a11bc0a28376840b16042fc89a4840300dc36e85810a7e16ac2fc84f707da238a071d2fd051a081200fc28f003d00de36e853f10b217e43158225006e1a34115856b0a16038c58f8703052e02220f1c9670c8e25f2071c5f910b214fc36e862b044a07bc2c085ab006e15ac34686bf1722038c115826b13aa119a071c8550dba16042fc86bf10b207bc29f862b044a12740fd814502de274a059c0b119c100de36e85810a7e16ac42c81ef04d617e431582250d0a078c05980770df21afc42a8241098200dc2b484a0806f21642fc853f0dba18ac11281ef0b0216ac34281e3016649ec13580770df21afc1208ce110aa130436c829114a602a413b86370b12180c34884cf09ca003c23d81b3055211042d680f1096e08040718a25163a306c01b870d074e1d92071c7070dea221444388030eda1fc42188385074e038c50e420196a22fc458186f5069e0802154c4410f8221c443f829f055a200437a83b3055203bc071880b086208041c28b0485531c244a08a1f055227fa1d9c70916a625bc1548b5c836709ac112807704ee180c0d987c110e221fc14f86f517ca2844587803701c506ce5868c0b0b7a2f8a09bc1b3026d013e3e0835310f226144af88a1126e25ec27f8037034a0ecc027447b84d6089403b8277050b0a14104847b0dea263c5848bff17f6098410087a901e218ca23dc883110a4a243d4820112ba0abc583428596b22b342de8b4a801f0a1418986f51106221c944876d0f82290c4d9800f011e29aa189ca7d151629b4543894f08821c24154c3a715650a1653a8a310b7a298a0f1c35706c202b424886f710a902ce0f782b50bf214fc36e862b0d0a16042d580b306da0d9c05686f70d7e215424a8b68816717e429f86dd0c56160405989c90d7d06d6220880a816717e429f85810a6a02cc0f181ef036a05bc2fc853f0dba18ac34286370b0216ac2c486030d22194432b88550626275c24480b10db2025c1bb83a1050a2fcc5d68c0b1326112423f4285875a26144c885bb12bd02ce0f181ef02de17e429f86dd0c561a142c085ab0b121a4410986510cae215418989d7091202cc05886d906ee28344fb8937142227ac5078a0107421c3426f823388922aca109c5f90a7e49620f1c5f90a7e1b74315858113ae27240f785f90a7e1b7431592e9012e06e40da86850b0218dc2d585890c061a4442a88e30912125405880ad0db2078c1d082130cb214d2109c7690882084c11980ef09ba202c5a88ad50b7a2d82119c233125d084e10982a9050a11ec26d844111062214944880308621f044f882ef13f91f0625a86d4855328941d689408427110407784dd0506202c06f85ad053e12dc10982a90f811da649a84dd12d60a0c06f87690eda1ea4443847b14ea0804584496b92d60eb45ab4935926a0eb4503480b8e1212d440549d783de275615a8b6893a7144c28d8376938f06f42ee431386260efc5c0490985222da2405c80b25121b52221c0f5088624224d2c5090982285a14cc299003d04de104811d026d26262c086dd0bf206f40fd80770d8a1afc37d86f90912262428d85d30d19262654785dc91c7160436e85f90d7e215426084eb0166128245ec4c109ca02b2189c4630625177e42a8ab70df6177a2d6c989134a16f44b0446780ee02a41488088846727544e989d909b20e943848ab283df21640f788e310b207bc0cc85810a7e1b742d683c10bf218ac4eb84c1015a1a1c23386850a6a08cc35f88bd138d264e25b84b5132522f6058806e8467160411988bc93af160429f86dd0bf218ac42a8ab705261c0c4e4c6510a69238e0cc85810a7e1b742d683c10bf218ac42c82250a16272442a86fb11c6175403b49c98332160429f86dd0b5a0f042fc862b092a13a435f85350ac2) (ReplayFast.packedGroup 6 0x42a225ec33b243912e610088cf165900163c8878b0e722b5c8fd801b05ae001408244b58a5e19943318818891310b441843958a5a14ac25a839509121b5c1f744b58a5a13b2244c65b08ba02b2215c0091d66002421585290a5a14ac9138e88802b005493c408b81161df223fc12d031a481a233c135060e1c6c930442b8856002474b800908fe119c0968eb51d560bfc24487730f92041c5ce82d91d5e184c38d88168913467c090882123720bfc17985bb0ab911fe23f80091d5111fe00485411d6511ee1f992c888df108c2a944678a7e0024759445f88763ada22dd1c30686300222ac5ff07e21534017444d87222f641a8444383fa08e4008443f831e0bc2215c009085510c61808b4e88573acc29b8eb087d33e9429b8fa2802f057402192cd031a1dcc3bc873d0e72005c01c43c588b622f21d9c2391e790ec67bd9155071645c202bc3c300ad0b262f5882282cf0d340b382c915250eb6013802902aa288a1d3c16513a10e8633985e30c950e6e20f8070870b2ae419b836101590dde202843307d10d4e11d8888869f04cc9bd4329885600f218bc5e70be243fa18ac36f05cd0c4e2f485ef22ad0c2e0ca8a9a857f08b439242af8af62cd42ba42ad82664e0214bc481015900be34182330cd60a5c01742a983ba0a1214fc1951345084618381331042084214cc12b0e690a3e737815d1e250a262bd83c506290a1e17f8b49266a0bd2142c135020d09d6261827484f72ea4000427785fe244a0f1c58103c5098629c8aa4835b06b4925401f84c2007a0c0c5490301095624c8518846717dc34c422b8bde1b42105c5f50cd9081e22f861e840b150415f42018a722a7a0f7c5471491078e2fc8a1683bf1a0c2fb85390c5609bc54f41b58cd613bc33341b38a9a0c5a0c0c25d06e205d40268181152249a40d641b1878e06fa0d7c71f125106b62598bcb045e267454885b08347057c3bc8791020a04240a8814f041e06940ee81df04f61ee20cec3c700ad05e60b392cc8167064c0c780b2826f17bc09740f58bd24b6a06dc45501b503ce12481d325b5038e02f8dce8167018c793408f8832000203cc15f06862f42027c12b008b05743964037996e0412019c279040d007e1cd84bd0359003e9048838800317e436e853f0b0218ac0f78001037a003c29a85611559003e0f780010a7e216413585f90dba18ac11281bd00ee26242c085350ac2177428a850d0a361a3437c865710aa09ac0f883ed02f24d9c25040018bf21b7442c85810a7e18ac01b8b2d0b561a1c00081690d8a1afc42f82b503de09ac1b98044800713bc50a40018bf200dc36e8b2d0b02013c000885509de285a000c04f0bf214fc36e862b10b208940f785810b5600dc3438b2d040a003c00f80230a6a038c2b280f3000615442c486030d2222f427286b701660e8421f83cd25d2067404781af01ea12dc0198079026e0ffc3ff87fb0f46234c0d188fb162e00044924137889a112448d40f5974a2fe45ab88f3026e2c1a019c0f10c0612dc01981b101ea212c32e83ff089216ec5774033943a2ed447d8b1718360a1c01984490e0e1d92047c589097a0abc438887710f20a7c3fc88d31212068c04783ff09fa11244728aeb138627ba047cbdd140a2d5404788f0833b26e4301819d036606bc4cf85bb12c106ce3e0898d130616ec4ae419d90e221e414f88d3033a068e0d885d0833b261c4b6893b1146023e019808e809f17e429f86dd0c56216411281ef0b0216ac01b8b2d040a007c01180e30aa216243018691033a013c1d0850d06ae285c35b80b3036606d448287c110f2234c4f481fb034617444d0896d0c8e26420dac6dd0b0214fc2d585f9006e2cb410281ef0046013c1ab850d142e06742c4860303c506ce36e85810a7e16ac2fc862b006e1a1c5968205001e216411281ef0046285c07180f300060cec0aa85890c0606d40d981e3875a025c4f441b5a146163479741b383663d6489e8195071a256a0d9c1b31ec60e244cd889d130e25a409b895a836706541c8895a809f07bc36e85810a7e16ac10080b3006e2cb410285f90c561a1c056849109d206d42678859044a003c00f8023033a1c2429a80e30aca03cc001833b02aa16243018691028a0ddc006846f02de0d4c13b81b3041624143e084b5009e21e494481e311a60ec422188a28417390c70c8bd11c9906ce301820b050a0aa40d9420b86a624143e0804f10f2078c46983b1000a228a100c6dd0b0214fc2d585f90c5600dc3438b2d040a216411281ef015a14d42b285df02de080493883768403215436e85810a7e16ac2fc862b006e1a1c59682050b1506d627b84eb10a9008e1e18022833b21642fc853f0dba18ac11281ef003e160401b8b2d0a6a038c2b285ab0d0e081400780f3000616240ce81af973e2d4458188ed026e2faa0cec0370bf214fc36e862b0b0214d42b285ab0d0e2cb4102800f01e6000c2a8819d176a23ec6028bf9162e11241d28005035e00d4185874d00a106762fc86dd0b0214fc3158037165a14d42b285ab0d0e081400780f3000615442c4819d0b7623320cec1b101ea212c3db83a70b762c1c5868aef0882001418541698d8a13a435f40f5874e1742079c5810a7e17e4077c5670a69003e1db86d906522152001c5f90a7e1b7431580370d0e2cb42a885810b5621640f7826b044a)))) (q (q (ReplayFast.packedGroup 6 0x480a3d0c60105fe1604109853520021b040ee877924050f3e3af8f951fde1acc03c8ffc823f005408f8f831f360f3c7ce8f9b1f463e642f7867b1f4a084c7d3867303ba21f46f143cf879e1dbe3ad8fa0879f18043598fa51f3217bc3e283ce823f047c0f080148ccf10b42f692d683c317b4213842d25ad05265978a970676078208fc667023e3f147c3812d0f423eb208fc0150cce047c3b781488f4307f42f78ac282931d9c2f78fb51f5e3edc09682ff02911dbe2c082130edd1e160048fae8edf1b3c5698823103246e490b91d30b721dbc7f4854b1f651dbe3008535102e1db60048fb48b733f4c7eb85b91f5d047e7c78f8905fe047c7c887658686266a08fc2131f263e1408f8de08ccf00543b28fc30d663eb42f786668ecb00543b2876d0ede17bc7d780791f6d1dc60af8bd08edf04bc0658fb68edb1acc10c8fb28ecb3e3435987648ed3018c7da41379f4a04dc7cc4767825e3fcc2a58fb68ecb3e4409b8f848ebf018c7dd475b80c63e6238bc0091f591b3e2f785e31f711b362f6812f0d6b018c7db4667825e3f1a327c12b0d7119360958ac28c9715240b986cf2495138e0f88b47083e1eea119ca4d0d960cec951861c840315242fb81f1083e0804426414b8a9a051420f872106220c3c9498b2d03be132c2ce80ad029610f41194299a61e1b3499041798722065431240f78ee205e200ac82901ee0a646f580150a92162c7ee44b5896a13a432540159f823f7400a84e30aa63f8a325c6b526b9138e7ee80f70ad20fcc7e783011f6217a463542898a7a1c5a07bcf9f1fba03dc14c8deb1fca00547d884251fc6199c7ef83930a9217bc41d8aab100e14c47f3875b06763f8c2a48977096607a40aa868b149a15dc2d28fe081ef3f046f58fe51f6200547ee8f9f03fa0a247ef84e30c963f8c1f980f685133f043278fe31fca37ac7e7830105120fcc16c8ad727250a2614c864f1fba3e7c7d88fe50bde00541f683eb0a621934144875b824e1ae69049336851314f494581e90d160a22326c5130a1627a2271cfcf1bd60c1c3268a2a85333f7414c85ff002a0fb41f984e31fbe37ac7d88f8b002a3f742a984111fc63f040ee880c89c70a646f58fdd0bfe00541f683f305323ec47ee85ff1f1600547e7855310763f8c7e081dd09c63e7a144c2890aed0a667c58fe505323e7a327cfdd002a154a14ccdeb0c9a3ec400a8fdd0aa63f8c0ee82988c9b07f47d841978bde1dba00ac4231fba3e7c3268fdf0c9e3ec400a8fc10ebe3e2c35c8fe30eb63f3c7ee87d510ba1f6c208819705e91ae600a8fc108463e7c3268fdf0c9e3ec43af8f8b0a921ae47ee475f9f9e3f74096878505f2104400482ea802b193c3268fdf1f9e3e7c2118fdd05fe2ce43c28f8b024e2dbc7f180150eb5193e7ee8f9f0c9e3ec2326cf9f1fba3ec4327864d1fc617a457b464f83fa1d6a326c64d0a9a3f942118fcf1f6207f42f7881f0a4e2b4c42d87db233e193c17b85bd024919367ee864d0eb710ec7f2464d8a723f3c2118fb103fa17bc411881f15a6489442d91b90246193417a8127166d199e3d082f90d09192e5b28afa8bab060c59883aa8af70c24325438fa58a0e2456342218a9a1acc29b8aa10bfa1b74341838f04f629742bd85d50152098c11086670df31be403b47598a4e2b5c5ce474d89be3e323a4c1950e911cb60048f848e4f17cc7c242cd86760b321e9c389031e1b521e8c5ef1f090b561e982f507a20f642bf82d487a71f4c3eb91d30fd20b541e983248e4b0cdc55c8a128e3713945a1470d87121a6a385cdc51c660d14724426784ce02f2384c2b5057a0912383c2630489069e38581dd03b6069a381c5f323691bd60318fee8dcf057c0ae8eb28dc321ac83946d988e611e47d946d7824e24522e6c5ff07de17344ab46d5860e46dc1d546d18da208e411b8ffe8da343ec11d8fb683c7215427981e28ccb0fdc314421f8cca087c33746bf939e4844902419f8b06067a35bce151ca204b470143bb954e19d2172c3bb0a3905362a2840f084a053417243b98d3210440a682e6813715042c182050732026c2d7439585ce0bb41dc83948993160c26442738b5e16ac04dc27301351a66208875905d91a360c9818f1e491766556851d0bb112062408b5e8d0f438c36590dc8d0b10443df464b8b92192a137c2310dce09bc925466d8cda08dc11d90d68cdb3ebc11c8fda8cc710441f5465d837221a232bc14d16e9130e2a285fb1406130c0484315815a195c18a853b06351966204875b0cad0c5620483148caf102491b465182be2452325c3ab105a13ea319c61f08120cc448c82e885bb151416e461f86b6222a309c35d0a8225549b345df85f209722eec9cb018d174619d86928b77152440345b78a82201a10bc601015a085c5cb45b18ad210ec1f9875f12ad16b6446934a84a306340c5920100222cac128878304fa4794193832309ae12b406f85030ece018c370458b8bfe001a28fc4990a3d059e095816689ff270447e84ff026a421218bc5f5062d15ae839856780be3e822aec34d0ab90d8644982d6852f122c14b435786c20d5c0564565918208ec11c8fac8ac3017c754455da45a0b0227fc12b11f913f6799818d20d913ee099855c89ef373c0c68e0c89db1c9c03b44e180c2137e0318f8489b7017c7c144d9a17e01847d644cf9102) (ReplayFast.packedGroup 6 0x71e7ff85f31f6d04762ff92f3235e46cc40c91fb103e1e74569919f1ffe3edc368939b038e04740834387802a3e5c7c285f31f123e44950838b1ded05262f98fb8828701e40a481430b710cf63c4859515924e3419e834108820e1c21745b9802a134c2dc82a9098516e68d791b305521162269cff901923f4a1bcc3791fd1050e03c8537002a050c8d791b315a60f3c22c44b587e612d41f841438986063c1e780c90f1a050c7de44c39fb617cc7d744b9882615a222ccfdb0f8a3eba110cff101923f42108cff10be63eca0a4c0151f2e03247c4407980f219dc03c8015042205243b486b5068608842fa86d31f5d088633d881923a6337c6f441498422030c03c84df0292116c207806314521d647da4149879a17f413d822d002a05242fa8faf05523ed20a4c00107e60522108c0c300f2137c00a822108b214e41fc821088b7179c2fa8fb888b328a409b86b487f3057c1844221802a0fe42f385f51f5e08847dc43f98a6e2b4c21383cf831e0e2408f413787ee22ba03cc0790f4601e406185fd002a04dc1fc8717002a030c2fe8079026e0fe422c83d1079d116600a85fd07f22af400a876d025a103c17f83890d8207949c2440f9fae3ebc3ab85b887f314d42c083e11f8e3efc4258fc487c30f841a183f9025a057c3ba43f98ee23f4a1f0cff31faa0aa61c4818f03ca2e3a09bcf871f1e04dc7c883430da63e2209bc5fd0b021cb429a4079802a01e409b8fc31fda3f441548fed1fd60d0c1f08fb2855314dc0c78389023e04347d941a38686068c56b91e523860b5c307832507f20fec1d284d3262d04de03c80c3002a1acc1548137079e1c5c00a83d1868616c209bc3d1026e0d0c0af8bd125b63f5c2f48fae87c317a46ff43d18d660842154cf870e5a1acc7c88343031e3e241c4934b023e1f9a03cc0c3002a0aa47e180791f190c261a184b907e6116c96a86c903b2297203ccfd1044201e47f54221800208841f982f90e950aa606182998a722cec20987a70d622cb2108cfd51f6e0e240c7811f0f1a2b4c0a1c1d502a504de7df812f831e0e244e7878d023f20dc58c40c381861dbc061812f1f06047c00a81371f3a050c6f141f988720faa0a1cfa903f2050c7d341f99f523e8c7d582c9242e0aa47cc41379f5218044018136825f030c3b780c3023e3ea400a812f1f563e742f5853b25de104417682f9067618ec38e842308d2198a0a1cfab100a1fc4212412f81863ea43d080148187047c09780c3200a3e547dd85f30286152c7fb41439f76050c37a41d7883e4a4a0a1d0050be6084c80081dd106a37d2061c12f023e005414c81d7079a030c18481f90d3e08442f68ad3233e11cc42b814283f300543e085ed0d3e11cc40f87f315a6467c095933703f23eba184c0150d3e151420f85d105d9050e0a18de91be60c246f7842d025a116432441f98bda10b431d81f907c1075e14c812f023e103c1e882110fa62b4c8cf84c30ff6003c411879f1f6a3fd40ee823903ad130e0fe8de484231f4c26181fd15a63ed41088fae89871f4c32643d1823e04bc14c840f0f7e0f447f48fb3025a1ae21e8c12f023e0a641e8840f8f7e130c20787bf002a177c56991b925de0be40098de88bbf04ac977841105f2177c1648733242e002c59081068bbf04ac7de900303fa077439a44c38f7e084c207cfb30c9e37b21d0cfaf071246dc9bd429989be04bc7cb811f05323e3c7c281fd081e3e4c37683a0881f3e341e8c40f084a0244261877e85333e3400a811f08224bbc94982f90676266c7c442138bf620ea097c11f07a2177c0978ff7042640047dd82e30f7637d2109c12d0a8a084c7fe85c9031e057c4e789d10f1a0cec410930b05d104be00a87670d9a005408f83d10bbe1d9c09785ed0ed2109c0968a2900c60a6417c8bef0f53097473e412f842617b4352812e8ecf177c1e8811f002a211c3d488030d9e1d9a423c5df07a200541098843108e37bc6f4884b8b920e240c7888e908f1a942f78fb507a63eba421cff31be20f4c7ea48399fd23fac40bc12d1059177e08f85df0e9a163a3ddc823242e04ac3dd81068bbf047c1e88015102e177c366412f825e37c22efc0631f5e20e42ef891c907317b40318de51cfa04ac5f748178e9a37b409588171fd620b60c7937b2342273a40bcb151fda3ecc406c1dd0545202e908920a900311a421191e08e9b14ec40343d1823e00543a68f950c020f4440088038a824962400c12f1f21116631e864714fe116453b47c180c63792352c12b268d1a7e0318fbc823f047c00a87c1200a3f647d480c9831e0e2435180c90d421a942e28865064d03261c4818f1262054c34f80c88d47063c8da91ed0d460caa184c8391bdd04d61848285026a1ffe0ec8ba28ff720e47fc47c1823e1f043fccfab1f3a1ed477c47d59f6e3ee43ea8fbc8fe3108c17c863a8fab0d0c0af8a4c8fa7178c2f590028f8b063c9cd47c18f820052368c6d10fa63eda3e0c7c10f891f4e0eb8123020205423e2c7bf15ed1f060fe8faf1f7a063c1c48a1a8f7f17bc4f347bb83ba3eea3dcc0091f311ede1a292f08f5318043d1cfe906f23eca3d0c6b3026d1d7e2f78f98879f00247db41c98bde3eca08fc015023e3f647ca8fa91f960f3c7fb81c90b1f1d7c7f741c9825a3eec3d08ffd068619ec2c789270efa1f4441c92170392)) (q (ReplayFast.packedGroup 6 0x108c1f985ce88b7104c16344598256229c180862287c301841f04453831a273a222c12d0ca1040e1af862f066e14ec08182e8886717b42fa90d4884b14a44db835f12e218ba207d0e508173abc0d38f388673161455c83390a6215340f1872506fe1b1435e850914290f86241821082cf017c75790e7217e059c71143a1a1ce388c19ec12b0ca1085e0ae880b0211084602f90cc834f05742cf40c3834e002c00987a3018617d47cc40c3834e0054009800b04221e8c06185f50712116c7da821702623eb2108c1a7042217d47d7421180163f420f0c41f0001069e0d3800b002608447cc41a78186069c005801304223ed2061cf850016004c108400b8392002c0618fab0be63e62061c1c90016052420584c3002a030c1d0801305520cf47e685f31f59002e00a800b074214c429481e11f3a114c21241e1801614c4294801507420f840f0854b042d102e00580130a9d10164f687bf0be640121f0c0150742002c29885291f1210cc1c4938c8743004c0e4801509a63e8a10bc2a91f5d07862a583e08393004c00585310a52005422281e1042e07241d0842487c3001c7d643a1825a0f847d683a1102e011417c87a91f6d0f860d385310a5e14a42f480071f920e240c78793102e223c0aa8fc70b8e0a820e4c0150016004c22281e10a6214a40e442178a6214a422c41e183c2085c17f853106d70e2408e421783c214bc2948f9d07c2103c3c980010dba05540ae840b080a16cc73f836b042d07867da8fd309123fdc7d183890876255c0f081d508d224c2244cfd30bde149c3ed8389114e37ba22cc0071f89114e17f85310a4e16543ed83f307da108c9614445802600547c78f851f123e0c22285e903ee3e4a222c389235e2b4c2228b4d233e2cf2219c0071f0d10960038f9a87d306545744091884a200404841f78f4e20042a941e1a5be47b20e4c0071f7d032e0c7838915ee149c19587db0c8e4b12009c015001607242a680130ff23ea2009c54d002607842a6801303ee1efc06540139fb23f6c0c7801283c3032480241c9801615341f4858f002a002c2a681e10866072429387db269a032c7d941c9825e07220f0c00b0a9a00547ec81e11fa110ce7d486671f410fa600a800b0a9a10cc1f4444183fa0942219c43305c60e2434884411e0a3eec0e9825088830e242f78efb032a094421bc6450c860e3a219c3890a4e47b43ed930287d33e747ec8faf1dfe0de62f7830983fa1bca171c75f1f510b261a2815d17a10a0e1418502850b057496d42818826000210fc4d1109d0846031837883ff1d7424441318a8a107c0a282ed05f204c20e6c41107da200492241c787124cfa07ec0fd0cc5068e36782e31f7504be2f685f51f75047661882f307e61f5c06cc3ef0fd207fa061c7271f2d00be1c588a680270b2438f939b023a286a005c00b0eb600bc005801301863e84184821f0186004c0178309067900be0058013005e3e6c7d58f9d002a0e247cc85f3271900be005875b00163e8406185ff00163e8c7c180131f5600bc7d385e51f32077455f83e9025e14d2017c0c3005e004e009800b0eb5004e0058f830186004c2fe88031f4a3e840af8af51f4e3e6403cc1dd0bd22e62009c00b1f06004c0618f9b0bfa005403c8fa50b021ee429a407986863e647ce867b124e07343e8401380163e8c06185fd1f0600547cc80791f36200c29d8fa502be03647d085f515a620644118527237220bc38f91e5139e4aec19d82e91f3a0be400940d98bfa20ea03cc01500c61a446528ca11f421acc7d2807903463e9a03cc6b307f23e92005c00b00f2036426f845b034f2b4c8cf86fe81b3002c06c876880f3002c06c8079018600542fb81a700c6071c7de41f781923ef20d3c80303ee069c40b884283ef3e3c7f98fb502be17d496d41a7834e3e3a0d4c3711795069e7c48f910b92063c1c485c316f24cfc41e83d9239d002e06c8079018618dc21b8f8d197a3fa47e88fb3025a10cc1088ad31032481c561872f104247ec14081f71bda04b41838285001613ec2af84530352069a219c5fd0865087e2ff85690876102420183f1043e129221bc0790cfa030a19ec80501220cf4212421f89d2087a219c80310710cf621b84330636145425240d981b200540618079067a0054031869f08e614ec1108fae870f1c840eb841f03be1674596433d8bfa200c19e814b08b6208c38f838708b62b4c29d83ce870f2b8c7ea433d9f0a3e442fa93551ded08861c483cf0fce0c9a06cc0790186005406c8309044104be2ff8569087612d206cc53b002a17f440180d9025e0c2629d858a825f3fac0978fd085df04ac41640d98bfa200c29d8f91031e3e241e783890f1a1f9c191920b06764c3417480d91079071e03186a7023b0e247d74079823a01e40e3414388e6050a0e3c0150d3e11cc594852723ca208c38f8327071211620a1c52715ae1fd45a791ed05de4dfa08ec079023a3f340c785650e063eb208ec079002a050c08e81c71fd23fac108867b1fa1071e08e801500f2050c06183d1002a18dc7f98ccd1992071c19e8fd4823b005403c8143023a3fac1a18fd10422149c56b87511bd904760a18079023a030a0a4c3090292400a184c5e50bd23ef2017c5ff087600bc1f8411d802a0e1c08e81c702be0c243ea85f30bd2400a0e6c15f242e1c7c08481cd02a1) (q (ReplayFast.packedGroup 6 0x14dc59d905d00be07f47c6833f16b5022e0198005207d012e01980052041011618587490bd20be417f890716ea40c2019c4830066022c00280451e0223544dd838106760d7c7a38f53115a3752022c005011600cc02588d51376271424e838106be011488f815f031a053c3c6873d007e03545bd4045800a022c019804b138a01142c2812f01ee03cc729412fa28603ce0af80f2809716140258fd11bda03de180812b094e1e0c9c040459e72011402589bb06be42fa025c5851f8627340818feb088a3fa2022c18d0d223ecc4dd89c50676439c0af89cf0f221e2c56b91fb105e0b6c16b81090b32112412d8615055500ce0028033008a23544dd849d0572012c0978f4706ba3da4737828f1baa04ac07b81d523a104be0028033008a012c24e88d513760ae42c2818d025e3afc1ae8ee3139e1e348cf93991616103c47c8b3b1dcd04be0028033008a012c06bc15d01e5013e0ee84768097127446a89bb057242fc79c835d07410116241804e80670014025803311aa26ec24e838106760ae461688ad1c4639446ea818d11aa0e044dd833b115a127415c82d1025e01146e1815d1caa0774968810925aa0bf417d87730ef20fec8dc873d233e1ce417b803f16162b1426e8d95085d00ce045800501ae00cc38a81a3092e18041f883ef08760fcc0798f031cc23c142f785a2834703cc78040338096022c02784970c020fc4019842308760e0417b87db03c6068c293404f81ae022c002804e81af022c00284831f65012e002804b093a23544dd82b901ae3d4a151c12d268e085e0ea91e281af001402580d7093a23544dd82b905a23b240d39141025e01148a38447054638ea06bc49d11aa26ec15c90cc809f3a0c0ae8217039e4b6a025c0050116120c7e840338e320cc421a843906ad0016027804b000a00cc4dd835906c60d7c46a8381093a27142c282ef1e1a406c0c680d7207217f46fe86d520661c841ce84f304d10bbe019804f009626ec19d88d50702018c1db404f80c64074025c0050066013c4dd835f138a012c0318f331c3a0cf4861404b91aa0e044dd833b00c622b46e78e2702be4a341ee83d700950b2e86882ef1c3d013e0028033138a013c09580631e6a1944868404f80c6387a019c56109be1614002803302061584027842507fa0d7c19b84910c2618bc1c082cb02560ce42f38d131e063fcc213c18d0da90ce67fa874f0c4d0b2e6e48df31bde179c23f404f8b0a0d7c19b84910c5e1e144aa4033800a15842c2842700663bf40c68de702564e043c187810fb646cc4e78fc726ce0e0436a934f1f8a153c7e54033884e19040318391031e16143488cad19523794180812b09d211dc5ad91e302ae00ca002c339000a15842c284fb009e398c73c818d11aa26ec1c0835d1d123a442fa80d71d2617f454e8a9b1d1d013e0028ce309f6013c4dd835d06760014031818d204a0b2c0218dfa89f7013c4dd833b11aa0e0419c800500c6406c1dbc8ad1bf50ce600291f2809f158400284de808b161419c8504800b16140318005009e01144dd835d0b29011600280630ac239f2002c06309f61614002804511aa26ec1c0835d076e17f454e815d0b3a3cec3138dce8b3b069c2c78e24876f0edc7a08f3d0bda03dc6e743b7831a163c715934f0fae46cc4e78e26808b018c2b08efb0b1e3792002c06309f6001446a89bb07020cec1db81a7008a43044568e24876f3ccc4568dce808b04bc46a8381031a01148638e1d085a04ac312412f937623541db8585167614dc1bf8509073901164dd833b0b0a0112002c15d00c6158477d8fad031a069c7da812f139e0d340028de4825f158403185851f6e14dc59d812e8b2b399c3738eb30ca24a3409685e10bda3ac454e8eb689f7018c27d88d50702167227dc5611f5d013e031804f1e663aa42c78e1c809f15842c2859513760cec0228e67009e373a022c18d008a36fc0958121240e1e0c1eb87ce808b069c0ae804525b604ac2f685e709f638922cece1f1e6a3aac0958043031a2b44340803c8b2b3bec6f28e7d0b1f05740958914825f04bc96d4561879a0f8602f83e08abf0e0401e43e181160f82269c301094d12a60b2928c87c3018481041678bd23daa045c05f02ce134c03083e10116120c2c284a91e8e3d9c31789cd1baa0e047b4815f0c4d12a60c684a90c5e27341c0855f02561b5432891788abf39442228e528953063488e859f02be38bc88f84a90da9134e03081670b0a040c269808b80c20f842418f39031a388c0958301011604822a7c537167514a62f390c48a2f4e644e790ee89f738ac3908e2889d30c0496684a70ef1103e770860109f5059e0b384e90a2e13bc030840e8a2f13a40b380610a2e103e02f840f091b125c24645178ac2069c02f90c089f7145c770430b87220c2a274c16709d213bc29d8061100e4c52277c05f1e6513a6274853b00c213bc02f88071d5d13be29d801700be201c71144e982ce018402f84d3890642fa268c39117b2482a25ac4ef04d1122617c87c6849b057c946416787c2059c030848909a20932244c0e300be38940d38dbe82cf0f84030816701c60f840308167049b017c2448f3882cf0b4425a85fd0a9a0934269848902cd134e02f847d1c4512d625a84d180be122400b8eae896b017c6df8e231c56057424b87a70d8638a2244c719058e) (ReplayFast.packedGroup 6 0x2af47b440f580660014061803700c600242a580f50c723d9a07ac0050066030c31c8ad301963db4079c54d079d00de03180370bde038c73782571ce9038e0ae81d5039e0c3201bc0630a4e00dc3ed8e6f26024caa042c0451e8a038c00280330186011404286391ea5021607180050066030c00f8045010a03b201bc8230a4e1cec90b8ad723ca00da042ce6b1ea605741a292e911ee0fcc0428f5681db018c7ad80ed0c7239b2076c15d11ee03d47b040e380c6007a042c1dd25a9011602280050066030c00f8085003e001401980c3019a0634071838d23ca1d04193803f08d20c0a071c79102a607542934085831a018c0718639010a4572071c063001203cc31c915f0b02086459d91628007126c995843b0005035e0fd80e516d902160968620808b007c002803301861a44022808501ae0e2c128818d03a607448da40d7803e0114031801f000a00cc0618ec9265623dc21d8ecf1da217a418440859d8e018c76a932b084610ec0768edc808b035c00f403782ba0d145c38109003a0b6c16b84ab03ba076c063844913960ffa00fc01f008a00dc79e88171e7500de00f8045000a00cc061808501c6041c222803721a1041e096818d0b3e068c90381550dce47941ef859b0649038e22290dc810b007c02290ef08a6057c3c591fb259a3892022c01f000a00cc06180e3008a3cec0428f392656108c096818f1e6a24ac31240859e7604b43c9818f02aa24ac0428895268d02162c0819905420cec2e38872808b038c00f80050066030c0228085025a16040cd819527322e3c90387830efa1e040aa85e123ca47ec8d98b4d020e054c116818b02f2183430382ab0d8a24ac0d08a2f15f22c04114820683172adc504819882f343a424d838d0d8d0216872932b093610ec879800321e20214867404581c601140968195240e4e640f28782808b038c00f80050066030c1c68179116a18d4022928d067616d475841798b02000436e853f07e6107c860884506760d140cc85ab1d622e144e340e3803e001401980c31e6e436c09682110f061df42cf81a715ae47ec0aa8ead020e0764433881506760dc41f982db2179029e1a183d5175d00de1c5869121ce4cac0c68423106225cc8ef8b130fae12b439f8178803f007c01b80050066030c11e892b014e3cf40c7815f1506373a053c5510d22065407180a708a6057c200878d0316169c1a3873d02f30a0c01f40a78d22439c9958423014e20c2071c19502f215340718539023e08841ef8ad282f305e433390f8847b007c16540e381c6114c126879103cb0f7c8f2871281c743dc2f3812f1c4d007e01b80050066030c00f8f3502023d040718f3909364cac2118003258a08f479f40e38cce3d0200fc5370b02038c0d0801f1676079211ec7db272507962c0819503ca08f487586012656108c22682bf071d08f60ca838b0d22094421b80ca83cb11a424d871303ca43aa00fc01f020314dc3ef401f8336007c33390fd0bce04bc715401f831a0e2c348860300021b74581801f12b60fcc1c58667083e033486388511d6d038e071823d032a0e3486690d509364cac97483f30006434c2f186f325b64d1c195863d020218a2001cab70006215211ec54d0d664332071c5370b022cec0c6843301c646d40228469045a212475540e3925610cc8f64037800a00cc06180372656108c79b8691031a432c07190dd08a61e348dc895305ed038e8658f370aa2162449580a705ed00de0028f37006e001401990d9031a1544495817912ea038a0bcc18d049a273c1ee8bd881c715443488b23167643849a780a78fae1cfc8d98b4d07220d444948ac1007a171413f815b23621ecc11e4037800a432a019c0050066180401b80a701c605e4378833100be3ccc79d8411000e0fb42b4854508463d0479f867308cd05e607180a7006e00cc3008179107613bc198c60105730c041b540e3806e038a0bcc005006e1bc2053c655006f00cc00280a7006e0ae4300812b02f10ae60028033014e00dc02f86010572436c0c683310d7e42f486e83378a82001a15cc12b0c0220ec85e895305710cc6180812b031a4e0423b87ff0f050ae69c0921b114d00de02f86010572388471280371c3a0bbe208924507da03ee23480fa8573017c15c8601107638740fb8e29010a38ac2a686b307a2389a042c0851035029e00280a68573017c71040a7857204ac1778195071a029c9c042ef80be432a15cc05f1c3d029e3c1874123ca00fc053871282f34e040bc8783084647941f882ab88d21c4a0f2c0850fcd00de096838b05fe079401b8688851f17b42f390fc84f7179c869403380c24c5400280610066022c12dc38b01570634055873d007e0294053922881571e343f380ab246902160ca838b2372467c41b8831010a4802108c9bd21b507f61c88195023d068e0c687830f22145a055c0ab064d04be0ca928681ef04ac35b408b80be4362025c5f904f501160ae928c8067018410840058906022c01980051e26012c07b905707c23e344e29059008a40fa07bc033000a022c2c28103206240fc1f08f8d11aa26ec1c0833b115a380a045c00500663a34789818d0116012c7018043025e417407b9057060e04cc95640f78bfa00cc002858501ee2a74818412f831a00cc002805f16163e343c188d50e82157a07bc033000a1614180855d20b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1641ed84db1bf63a247c28f0b200e010c34b839103260ca226dc56d07b70f6c8158005200d0f6e1ed800509b5016624c848301820164814902b0bd6158202cc58d0be608e42af80591e35163680c8f1d0022153a2b6cbb10be6017c8d58f828ac3157c11c87b51e15157e2ab8dcb1cc60c042939339094e160c78b4557872222222a7ce0b1e3a0c042b644e1806e1384817454b9512028a28bc4230899138601b901b2012063c00282f120750ef6433923b10910d4e1a983bd063e030c03092f6877b0d4c28b84e107120ef41e7867889c313847014517806e23a2270c0631bf50d4e1a984e125ee3e321a9c3532096018c80f44a391aa26ec1c0833b11590f3e0c98301079e229a1a9c03711d20ef41a98dfb1e160c041c8819305e60f3e33f87d702aa1cfc459891686a7018c789900f072200141a943bd879e018c6fd8e89077a3c2a1e7ce031d1a3c4c1dec30100860e440c9895886a7018c701905f201e229c11c88e085d30d941de42cd88d203020ebcf0901923c7201bc2cd006e075c0e6901e859b0b3401b9021071204c444b8106859b075c80f8037806e0ba40e6c1cd082214b417682cd05d50ba60eb8037201a0fec7888e0106de413429d808d0b160f3c82a403780c6403c0c781d720960e2470183d320ae14ec0d0819b1e26017c00880c306a600dc7898e031d1a010c4658057033a0ba21d3c73f0e7a1f5c3f3884e86a7018c82590590eee3c4a190c35d06410ce62fa8a208427059449441d78672075c80383530426128a1a9c1d7200e0ce41d38352887f107c5e543a7829a128a1a9c1d72022401c19c85452026107c176921506763a1c0b293590bc217d4003900e83af0e9c19c835306ba075a1a9c3a7000a0ce421f83870426145c03183528a2f0014031854a887f063c002902503ae0e1c0a2821306be40a417c90211d124c3c5e782c0874f063c00283390a8a107c176921506760d742a7906120ca0e9c74a43398672401c80a843f20321234251c063201d10fe2f482071e110ce64e6818f000a128c19c85170bd210fc83288230e3e265c1608f970a6a3a5221fc4a3087e0ce214bd2ef07260c3c12880ad052e10e433145178a2e017c7c9451784aa018c82d4339800a0ce4812818f0a76208c38f82c11d122dd417c856d1e15128e25190150a2e27348094517884e17a48d78b4d2022172428b8f088947155c1ae84a30abb10445e54557800a109c2a7906120d241942f4830b1e39153e21f84268947001425183990136121c17285d9138e0af4372819e86a7403c7c6905d000a417c1a98f128a97417c82e85351e260e440c986fd15d210b441e8e8d0e8200f40218e0286a70e441a943e987220fa229ac35f019a0ef43aa82a50c5e0f1c29582e88a2f0e4456044a38a82160c251414d86ba09440a644a386ba0e641d784a30cb60bb20a6c14d0a390a1e29387db15ae0a1a282c46f05e913ee91a91a1270113be253852689d30e041994427884e40721cac35f08220e543e64427a00e408c7858391032a1b546fd436f8722109a067c36f019d137e06a803889bb17cc72b44cba3ca260225dc34d031a05942ae89d10aae2452255c34524e912260ae858c890307c4039401183aa074c00844798be6152a23bc5f30bea448a233c0631f41112e0319082888f05740a84445941647941c241d183a2007c82b43a78b920e9a14fc5c9053d10de23f90e485072bb483940cb8506032a219ce9915fd01760af805c885f0594499440f88f22b82201c06b06d5011602290e0880307a403b43fd8bd617bc87143fb80be00521fcc5ef0bc6437a1f0c05f20e10f6e02f8f9687af17fc29a43d588460faa1e7c44320a50eee3748190876f17ec2098218874308e48d54347868e27e21c2c7830f22291a1bbc1191786046a039c07306d70464225811a86c707a494543578bca1a921a3c5ef0be63e0219fc16f08a10cf687a85e521e10ce681385e520550cc62f985e91efd0c2611583088657431c2f590c8861b08e405d4309861217942f19100861343f42f590fe860743ec2f290f6859717bc2f490b4857f17cc2f490b6855708e447f42a98bde17cc85c42a3880618ca110c5f7044103de07f80f68543179c332409b86ba026a137c4cb04dd0a3e2c18384850717d4147425789320eea0cfc35d033d09461ad8480847b17fc1bb41b78b020a8200fc0ff003d011e114804681e303c40db42218a7a18b210cc5471099084602f907c8417222481c4207847201620fdc23902ba1eaa0f2c50d0975076e17f8b4083a3007c81f801f07a6380a0e7c05f0185068e19d8488831704b45f7417982ba0d1496a414b82560436468937a81eb0d1407a40c595a603148da410795a647b48dc83db05ed03d693a83d707be4762076d3930fb6229a065c20b13f501162f4917280670184061401f803e00cc02280cb00c6002415188071ecd032e07680450066007c002806301ea032c3a6853b1eda15340a58f6b079e0432065c033008a007c03180ed0bde001406580f58e9a3d6a076c0450066007c0318009100e3d4a042c86117de36e201bc37104ba033418782a48067007c0028033018601140768085006e018c7a3932b08464b5c2f7843b1e9900de04280050066030c00f804501da00dc07a81070c72018c1548f66820f17a42f780630c723db47b5854d07f2) (ReplayFast.packedGroup 6 0x8c61cf881923f6057c12692cd0ef5071e40c91fb02be0934966818f1ba2071c6e941ad8be217d487d41a3834611fc2e541a3a1de3dc43029188833b375c6ef84791b9d0216042819d10c22fbc739419da51a11fc2204085903247ec0af824d259a02120b6c549070a0e243ed91e50646068c179405780ae0674023854906ba091c5e581ad099205b43d6419d808e067402383170a9208c41ad91a7008e0c5c1d08f388463011c18b85490462018c1cbd1a71e6d08c60318047062e152406485b8833b0c5c2a4819d234e3d4a0cec54900c601a68d38f3480af067403482310a92066c02b835b04720e148f187db024e045c18e815505f20bcc33f83891eb50d6e2318f6e84630674034819b00c6015e0c081a10a9224ac0c783850fb6479417982f90f8e0cec02b934b11963cdc75680431c4106762a486ae808f06041b6841f168e05145b78ab103e2138c118804680d306041ad9149226a38ec8668ec90472063c8f18127063a3d4c0d0861103360674034435b8866018c2a490cb070a11cc8f287131e6902d61ad822f10c60c3c2ed4065816a02f40358065072e02222e3cf39088a436213fc193071a09fc1c245c595a6469c8cf8dcf069e3cea2dcd1a71e8516d603180611f6d09be13783170b37152419fcad31046467c38f8a46856f08e4485426f84de06e2113c86d21d243647d9823b0db20ada0dccb4716de0cfc0dc82268467018c87141198232045c0ec8155046509be20f814516de2ac40f881898ae609bc0c445118a92469a23bc11702762aea231c18d0a9207bc23144298a9210a2231c317234d10ce8a4806321ad10a608d897702aa1b5a155c5e705550b46168843287f311dc2cd40cf8a2a033a1cdc581164d01161fc8044839300140e44363827a1442154c2a913e50cc61988a18867f07c41cd413d827a0d8a119c5e50465011e23180468417082c0108f0e828717c40a1420b8416008419f903e83cb14240f24371871a1a8a1b6c54106d90cfe01091f284bb09741b880cd00520cfc433436d86da1074176435b86aa0d6c1ddc5db0d1e02b2172d2250b65082e010900b07764124002903d05ca411c80e820b01810b9601082e487770634178901c85cb0de480e42a790060eea13ec5e30419037e0c983910a4e20ac41181410e8210a438f803d007e273c8d8827d054e037a102c0610025067e10282e5033d047617f811c8b671f443ee870e82633abc2f381311d6916b62fd8a808a1f018c28745ab8b8e050225ac5fb0141125e2fa85e922410d361a68a4c88133ad42f28eb88547102424b8719096a0a8a10fc38b235e2b4c3f491b9043d169e41490d88b3f17cc8b244dd8bea137206cc301114e30c41a587d707e6178406c42e985d24d9a2ced0d90be2438a2cdd0c90be242fa1d7d0df0bca438a18bc317075d166671185f11c59165e1c088d512a5041e1c58106841b0e2c356926483bf1a0c2fd862b03be08322cacddb1bb22afc6ef458d8bfe02aa237c46f014915fe1c880a5266a30c2226c38b060246fa052c1930722113417b80a524a515e61ae855c8adb14cc0554561882206a2081c5850205109629784248abf14ac299800682cf17d40b340bf921647a40b140b9817e02e2111c83f044620522a7c411248a14b4176437f819a148c1bf425786be126402a82570cb2195c355407982ba01e2186c5f3061914760af92ca8a2f00244034503902a118403644ef86ba26ea274c05f1fa1138675685831d65016602c83ee89b70d14369447b8fc2149c234861687270c04995805925d10c561c9831487fb0ff487083fd0be645da20ac0610ed10f7e2c085f900021b740b4841482231f8c088934a87bb0f741ef91e088830574775419f833e271c102443f86e210fa1f4c0610d3d05060a08ad2879f17d44d743af91b243b42f290e8860f0c1c4da438f99be0d0c2bf437f88221c448fb435389320b4a0a6c4990b99026e0a6809a86831264565867515720e7428484f104aa02dc066837e859b0c0427742ab87ee168a13fc0430b2d075e2a68578813714741d7809b05ca0e72055c30101432b4c8dc82f5266a31aa01bcb0b01420fa2010c1d700420e2418f8353006e0b340558f0b1e120d040c7843b01824cac234878f001502ae1c4831f04fe002c15580ab200d0d067858f1b1e12017c26d847a8557082c11b8517257109fe0c9869107120f3404b932b084611348f085ad258a0e3c13f834105550b363488389079a406c786819304164ae4211844d23c216b4962838f04fe08dc25682ab8fae140c461420b863e11a424d88ff046e002a0ebc02106a600dc1c4820b0712075c0608469064e1f9c8dc88a71b96382c1558dfa83af0e2418f82cd03ee13840eb819305be002c1e78e091bf2110c6fd42cd9e3a40ac835901901561102105d01b20763c3411c820b059a23fa270c3090a9e1c3473182071d11136e996800a88f7063c9ce43db85b606ce17b833b09d100862708353004238041808f110722064c46f88a701aa1f5c3ed91b3169a054c2e2822d014a002c05e849b20aa1a842934059884611ea010c4e106a600dc0cd805909060ca41ed8025176206cc6fd8f851e16401c18080210d2d06ce02f80091f06378477b818f06de110c180839106a22b647c78f950f1a06cc08f43298932033455180b709e2020c051825680b3)) (q (ReplayFast.packedGroup 6 0x1c6c0c8400f804a001c00f820b027a1524024822f067600cc1b3831d0bb6049c09d803703da01dc37d800f0b8e05b4414400f83360684007822d23c5003e074829d001e021c3c184f923ca017c2348325002900de003801f04160124117803306ce176c2a4811b0b5216040a2813d082e2cec34585a50aea14c40b4822d006d00ce003801f0416012420e8417045e0514012813d0a921ef41bd84a1078200cc032868b0afa15d429785310d8a297c37440658066001c00f820b045e012420e802506f60f043de84a1028a04f42a485fd0a9a075c09d806503da1be41534065804a001c00f820b0a9208bc19d814500ca01bc21488950b8d01be214816680cb001c00f820b045e15240198049083a00943de84a102360dec1e081d7167649bc075812700ca08bc19d8549085214042e340658a92046c0aa836b045e0cec032809d00d32f4400a4065806e071456140378a92063c4094033800e007c1058549045a00dc12182b502fe045c09391e2804b001c00f820b0a921614019802506ba265202bc17309d900de15881ed06c50096003801f041600cc05a84910a1216140128549006e046c4bb807323ba19748d6819109e6226201bc007003e082c01982f90b0a009409e8549167602d4285868b092214240f692fb00ae0ad437d817f123e045c1168291024e00dc3eb87dd2366489409080b3032a399c4858f3c806f0bd41798423070213e2019c585004a04f42a48b3b016a142c3458247045e00dc8d284910a12161402b86fb006609a202bc24300ee1b1409d8117037a14c42bb4037856207b41be8a5f06c605a4019c531055d00962fc8145059e2dba007c123024207d40c2829c800f00cc0078aab004a152400385e1082201241df806500ae00dc034805f234e3bfa02bc411021620fa01bc033001e1524555802506be001c2f0841100920be419d803700ad0196019800f0822012455583bf004a0c5421c8663091e11a41af8549000e178419d871d00af005402f8396806f2b4c38e91b908d20f5417a4025801e1524019841100922aac1df80250636042c03884570cc6144c1e5806f016207b40578065010a001c0fa84690bc20cec38e8ad3233e1a340924025801e00cc2088aab00920efc042802506f6133401b807d00dd009609e841100922aac1df85490b16148c2af836d07760cbc0cd80d100ae00941e5807b01d20a72068c5490c9605cc5488116810b1044128825507960a5c08540378d0a1a641df812e801f00cc2918411001e15740d48367058a00dc085831b04da16840378aa308ae0aec0578088806f00cc007855d06ba0db41b383bb041610e419b85ff0bc214c42a0852301ee00da02bc48f03f1003e105803301be003c02b85150a1a02141bf8369094a153a02bc00f0066037c1058411021601bc042837f01a2015c29683ed248a10e4252408580661044291856906120212097c699156a198a007c0330a46037c105855f0822094433e8309025e0d54173869907720be4211862f254a003a097c25504a2148c208810b04da01c41e582c3101e0d7c994410b8822155434282eb05ce14b4085400f801e0d6a085c3c52489037e10580330822148c41d85e10a76162c14b81c701bd03f676985e51d9d015e20882ed05d60efc18d85130a162a8c04a845706f620fc4f4404f87520eba01bc04f15a6015c0fe8f3715a607f401b864f1ec503de2089293067620ec2f080fc81bf082c06f80f721a2087c79e40f7841603dc3778e3f0c9e454a07bc20b1ef23ddc4068dd881bf43748b68e49101a45ba045c59d0bea167a01bcdd3006e393202bce39025e3d42027d17521c63d947278195009d00ce07b80570066273407b4033841603dc019808b01be062c0a28ab105f20cec0ce810b118a17cc205410b8742042a0c5c3170346062c23c917b03f63b820c5ceaf031643920d1d17d03163ba20ced1652292097c7b740df8a8210fc18b80df021611e47b382052281042e21b8f3881bf0c5c8a482051edd022e019820b01ee150404580df21b245947ad823908860d448b1878d0a9a07f489a40df870e037c1d083711e71037e1428ee88117066c019820b01ee10fc12e81a3002600940d0818f01160e2416f8add046e43b2019c0df041603dc2a08033156210fc19d810b113617c42fa823309123ae2085c10b060e4c6c118403381be082c07b8541062e00cc41192250dfe09ba019c25d0065042e03190db03163ab206fc20b01ee0e1c08580df050a0672137c26f050a39c2183c307031639b43498e76860f3d743498f7484df4a34118815d26363b5a118c47f251a0574765420588fe4c6c8ae40df8aa2208c38f934702560a140c791ab1b8e36e417080de834745248a283571c7506767698ec706e239aa085c25d040903de13780f7021606b45c990e68217082c11880f7034610ca07bc23101ee082a007c8230e3e485c126815f033a062c007810b0e560714733419d8882111c73840f782be067407b8d13062e23140a28ab105f20cec3d8419d833a0f3c2fa85f10b320c1c87a423184620e1c10584630d4a394a231c5cb104648943b093808463082c1188387862e0e1c1cf423182be09344119217259a118c1c3823088c716546e744419eea08e479d4433a2f2439c23c9180833b20648fd815f049a4b340ce435ba1a23d548aa844322a5) (q (ReplayFast.packedGroup 6 0x258c99c8239217900460228483002100968678eab1e6a12ec8684011802214f42a3854300ca002400380b1004a01a4079404580de0114008853d0a8601ec86790d121960d0c14f8f3480f701bc0228007217501ce17283aa80df01ec0088543008a01cc03783d305fe1d94713406f808a004429e80650a8e43c42f190f300f601cc2a190ef068616c4037407b80f601cc02280110a860bfc86e87491e6d01ee02280110a7a436a039c07b014e01bc03980450022150c07f800711b602bc31c8fac815f0e240c785c924fe079c41e8f330e82132a03dc04500f5029e03980450022150c07f800700f6236c475931d02ca044203dc0110a7a001c8604073808a001c85e406f808a00442a3854300ca01bc03d8073015e0bfc87b8343014d02be008853d0a8e009403240a785aa43a203dc07300ca179c03780450022150c87380650022151c29e8521004901ce03280110a8e02ba037c0110a8e019400380b0808b0024008c011090601942f0801100de011400380732176434c86585e321aa01ec7558e1f070a2b5c8f2932521a216040ba804d167621040a390cf038212bc3fe407b8bc21fac1c24073800e004402280730022029c7108011014e01942f08393060200542bf8f3680e7029c85e4045802201942f0804500df104c0398218808b0194008806f008a029c189406f800e004403285e900f6032c037913b01de3b3c0268127042d03be1a285b080df004406585811676001c03285e900f617a42f080a722d201bc2d940cb800e004403285e900f6032c8a8913b068611147ab40cb800e004403285e900f6029c725839307f501ee88580a7222d004604e801101de16140328007019602c403d8b3b004a0bfc253838481e703cc8734069800e02c40c7806881e7063c2f390f700d315ec0344011813a004403240ef813a03bc03d8064815f02bc2fa85e922c103be04e8065000e02c407780f7015e03cc01240f781de001c03280b10bea17a48b0917b01e70bfc1c28389270d03be0038065016203bc057838507121f6c453806881df019406580f70bea17a48b080f301de0e243c687e70676265c1938fed08d20ef207bc09d00ca001c0588011015e0e241c280ef0fb647941a282f7064e0f6475740ef85160e12058c4970a5242fa032c065090603bc19f854300ca001c05890bb2196229486840ef81de0cfc29e854300ca180407b80b1041a3cec14383431e7903de077833f0a7a019430080b10e52436a077c0650c0211ec19f80eb800e002485e40d18826248a053c3850fb6479498240738c02104c3d38b4716de07c408786310d6203ba032c0b100ca0cfc29e90e50a8e150c873852d00e6161456988370b92063c96d91ab268e17040aa822d024e1bac661811480e7001c03280b1217e436419f85430a7a439c87283430a4e2b5c3fe8e2280cb034403280eb0162149c56b8073014e4342039c0b101d601cc1c4938d254243ba032c0d101d602c407b852b0a5a151c29e881923a6019479d8f35173a3cfa032cad3106e208c38f9225031a4a3491a920702aa08b4093811519861bac0c68103055a019410a90d082071b8c86740f7816217140588007234e3cd479b858516763d0498c891c81bf037c29e80e881d702c406f853d000e03a627e8e1d2522430206fc007234e3cca06bc343068a10aa068c543067d02d69b3897912fe0b4a059d13b22720aac76340b180120cfa04ec18f03dd021e0c780c480e714f419f400f827a14f41da8476800f001c00f800f100e1524300883b084e001c28b800f800e007c1058073001e001c038807b80f609ec866407b8bea17a48a24073800e007c2cd800f207e001c00f91f280df1c7c9128a46809316144a2400f800e007c105800f00e20124065806f00f6021c039802506de01a2039c01f04161524039406f82ce01ba03dc007001e007c10580710092032c2a4807b013a165c0ca80af02620e9c01e804300d102be86f85e721b1027600f820b0a92032c039c5f50bd20e141c887db23ca0bcc42782f922c2091c03940878a9204f423b808582d6035c1da407b939a01ca038c5f900e2021a039c9bb06aa00cc01bc39d11a9003e003801f0416152400780370bc2021404380cb00f601cc4958025031e1b540344087883e0862042c0370bc2001c00f820b0a92003c0068551020606840c0819b00e2032c03d854d00d224ac0c78385023e1f6c3c682f32416291c17c830502aa1e04117924b169a499c2e18745160501c62a4807080f717a42fa805f1fd901ce2128aa080e3107c0a28b6f03e24cea012c8b521c9003e024800f000e007c10581b900220094034836f00df225479c40699636388a032c30b1c4d0126003801f0b36082a019c5fd0a12124437b8268804b1054872400f800e007c1058025001e0c3c01980370bc2032c20f8b4716de2ac436f810e806f001c00f820b006e14449a24037800e007c10585110a1d004600881668067001c012801f0416152400782f9006624ac17987db070900ce003801f0416003c01981ed0bfa00942a4854d10060804188830f027a00dc43185db0dee10f493b866f0ae607d408b815500be09249a140378a9a17f400f820b067622a4933803702aa045c2b9813b07ce01da01bc05f00d100ce2fe854d10060c3c2a4811b12ee01cc32e8b6b0ae610742ed86f724ee) (ReplayFast.packedGroup 6 0x554116802716da010426f401d82560c043ff80f8803720648fd91af2366149c8f2873902ba2fbc34d8345003600745c38447259a0424094838300a2027c25882590ea6031a022c00f0416001c79990bb09fa046c09190c3008a043c26c8e1d0b1e0ba4754410f8246430c00f928d236a05742b283531d5101162c1800f0416007c02283f906562ccc0a690c1025a043a091c01f049a19442298045065604b43c690c1024314e42a681fc823f047c1ee808a823f0324876401380263fa208dc00f0236007c003901a8237001c85e90bb0192432208ac499047a152a089c5c906c104461c587dd0fda1b6c41840f38a9203ca087cf330aca13ea085c5810c02489a081d285093d03f611d85e5152d03de0d690e681e7148c074c60106420a8c16340d39d7217c475740d18876115202cc5e100b20fc2065c5fb015502d62c1851f0b5901be037852680e70e2c06c4045971243242f290c4804b3ae47338adf1cf90046180856d164a0b5a007c00f0a7a151c29680450022001c0658073016a009406890cf0cda186c70f40d181a214b441180ab0e3e379456f8e2c816b373c79a8331015501ce86490c50bca03a2012c00f008a015400885430a7a151c2968007004a02bc0348469031a01cc8678e1f21a20e3c865407380e608340558e20804b009405a80d1831a01ca065c009001d02d62938ad7016a0e2c71090dd0ce23ab205ac0b50c6a0d2c950870a816b42f4865834b1c41021e21c80e70111003e0078011000e021c8648f3309fa07bc07b90c4810f001c008804501d6003c5c4833e801f021c0078011016a032c3368e1f1e6a186c86740cb808a02d41db80870022001c0658f3b1b9e4c641988f3f026616fc05585ff1e81032e02283b7002206348d380738bc20cf403980d6816b021c0078045002202d407e8011008a003c05a808701963bec7a1823b01e502d62098b4716de1e9c2a980d10bf6043c13884e501a613144a880b5094903ce19891aa81970634043800f002207bc06591a7061215340fe8391070a1e343ed8adf114e38b2065c0110292469a043c04501d6003c008833f00be0522037c56d09a5003e022800f076e03cc0088087015e01a424c80cb00de0c241988569031a0fcc0818e1f0baa433a081c38b01b230ec71240f3808a00440078087015e01a424c83b701e6040c03785e90be64562037c01100dd040e0078087008a00440578069093203cc1db8103066217a42f9838b01b2397a081c011001e021c057806f80d211a45d78045002201a424c8469234e01bc41191ed02aa05d438f83b107660542079c045076e00441d48823234e48947ae834f1ba5003e022801101d6021c23b800f00ca01a40aa817508d212640728b6d045a03cc06589210686054418191a881e700442c380f3152d03f686990d71e6a03de2f291a681af38a42f28e2c819700440278396810f004402280cb01d6021c49580d701ee387c79a827f1d5503de022801101b203be0648e2c81af0044027833e810f004402280d7010e0cfc11580ef01f9021e1c480450022036404385e90be6397a079c5e1051208aa075c41303e21fbc2a940d780220ea419f40cb89322a8c06b828f0195037e4c584cd010602da06bc499087213c41f58267017a02dc1468852819712641a08533013b0fc41f78083080602da022c011008a027418b4045808a032c7118f39031a469c948853d21c9032e022801101960e847b740cb831a0312022c09d0089029e0f88b6f168e151c2fb8221014d0116003804500c6037a059d0ff1e7e2b7c7dc4045808a018c0088007016602d440f88230a4e209c9128ad7019606348d3928d240e14f40aa8127022a076406b80eb1c5a22c471340eb8f2a2d3a06bce29055a43c2065cdcf1e7e10c479a40b3903e149c4138ad7067e150c29e80b307ee2d3c16d80cb031a4a349038155024e04540ec82a108d615642c890ee81973cec4048dce816743dc75a84a91e7d02be15e82bb03da05c446e40a786ee08641148138808b0274022407b868a18245c340458022011419f853d0a86029c05780070a4e01ec56b80b30012089c87340b3a24646048be8cdf1cad02be00490d8814f0cfc02280a7015e150c008800700f60fa42398baf0b6902be0538011067e011400680ff000e207c41191af10de1c7c3f4807b08ea15940a883270e3a054c1d181870f321aa41f4407b80f607b4089806e814f0cfc053800921bd029e008833f0a86207c413804501d6001c1fb8061002a01ec0ec861d00c61a1a03dc81500da118421084bf098e01a40b8886680df01a44338469149501a60668b7d109101960f681710235011600880ff067e14f4022806501ae01a4215806f12063b8477486cb12c901be34981371de901a629e8543002212ac03491af0a4e1c748d9882515ae1a74463917905fe450a034d18122fa12ec7b740658a7a019476a8edb1dae0fdc4048dc080cb150c008806522ca45848af816506990196008854300ca03fc8d7852723662b5c034894b056e437a034c54301fe0aac5a7893905fe02ca032d175055645c2022c00700220cfc2a180ff008a019489189071d7e239c88f40658022001c0328ec308563b14239881d0e3a08e498e40658a7a150c008800700ca150c07f86930692018c46d4065a25a10bc8954045802203fc0038ebd2236)))) (q (q (ReplayFast.packedGroup 6 0x384c85085e30156208c300871f214a00b48384119897242842ff81188237403408d811fa1420044039411b808a426c08d8e1305322b9c2fc80aa8237046c56b8527023e426c2fa9070823f384c180811b0f9246e4282411ba13a17e4709818307e60862008c11b0c06384c18090a50bca047c85193930c7602ac63580f915ae108c29683f3213e41c41f582750022055431f411f8bca1634709411b8c02046670990710bd202aa08ac017066e427a087c23920e103e608785e5002e420407c8c6a821f005c840810f211903e600b9081211a0fcc07c810f8602384a07cd0710bca2b4c8dc908d05ea108c3a383ea802f04548528589211a043c1f080150b16428c2f580170a4642849c9881f0fb6209c07c812708222aac175833b05f20efc0d88a4d05ea16fc0aa8423213a245c4c587bd0775005e8068115214a41c400b856e822b201c087c00920e103f607e909a82030e441c6908c81fb0d0c85440f98a92046207bc54315e102865b781f1083e0bb40c481448137205403684610842142428a848700ea092a048c4d51e3e024479180a11e5e023479885eb10461c7c292809b1e5603dc1c082b71cca095c6e6834b1e4103de0468f3101423cbc04885eb0a4a126404d8f2b10461c7c5548333086a10e405182b71cc9026e0488f2301423cbc2c1809b0bf63c7c796805f1df21264565839907023c840768dcc81373c8c0508f2f011a3cc42f5809b01ee3c8204dc08d01360242074c06500d102467918f250122073479040919e4a3c8c0508f2f011a3cc42f5852715ae024473288c706023732048c0e90a5a14cc79180a11e5e023479885eb0122149c3ed860b1df23c946e6876b060247d479592bf18d6108c066833b07e60fac1528029079209ca074c08d1e62028479785eb01ee3c8a048cf2301423cbc04885531e3e108c0cb8dcc81433c8c6e685ff011a3cc42b48f1f0be610440558f20811b03bc791808d1e4212340e68f24811b023407780a108fa3c92050c0ef01423ca4077808d02020f4479540a1863e03bc7918601023a03bc5d940919e4a3c8c0488f20811b03bc0468f2d0142116c79240a181de023479681f71e45023604680ef1e5e3c8c30086030bc603e4050853b01d103e60778f211e5e178c791860101ef02ac6e640a188f63c92046c0ef1e463cbc79480a1011a3cb2050c52301de3ca47978f2101de3c8c17f8601014217bc78f408d81de18042f187291e4203bc046861881df003c00f820a81af426c007801f2095034e83e805f1f5503260078004816b017c83640b3a0de027e031908e80f715341eb4073808a426a02ac48309de420a029c4832151014600f80f8809f018c83e404580c641c201fc5ed0bea41ea012c4a3003b1b8402f84668037104c29c829903bd005e0ee85232141004e0e6906c8017005c009800b0d4a387a009c00b0036004c00f83cf2199006e0058017003e435c2f590d50bca12e486940178016004e007901c8017011407c801f002e149c8d78819236647ec0058013003a006c6e7928d063e057c0ae84e1059a36fa009c03f0b4e00fc007934508fe096c083801280372b4c8cf85270e621f6c095845917de399a005c04501f2005c8d791b30016007c00d806f009e17ec29387db0932014c1f883f3084606cc597401b801617ec02280f9002e02ac0124017801603e400f801700a20e7c02a801b00e605540af80f70b064d9c1b2853f05a62ccc27385af073a175c5564073831a007c541859880ab03e400f8051023e022a028c017001603e400f804500a2015403984b908de1012039c4b9068d01562f0801f093202d4029805907e20fcc17c82ff0602108c02a807308a6389a039c78d0f2246e456b83da80ab126405a83471e760454130833280a3011407c801f004a01442b483f312562242028c3fd00e60d1a012c01f01de388200bc00b01f2007c00b80d302ba006c0d3926b0f1a0094090839e8037226c44f4017808a03e4005801b003e154c211805102ba005c2688f42802f1e9c24c84130bd6007c2b48fbb068e005c7154051803e3ae42f5845e803701443d384690826180c00f801b00aa15a41fe405582ba0f348f5807b15e62efc17e84b704a6027c2ee83fe8037007c00d4051803e022c16480d2804b23142f890f48037043c756400b808a03e400f800b0036149c8d78819236647ec012801d803a373c028804f89ee38b41708de4804b20648fd852715ae009402a804f02ba4a349668dce804b46bc8d9801f016600940ae928d1e8603f477d40558a3e01541428ad31cce11fc0fe8eb0809f3ad475784311b7d006e005804501f2007c2f0831700360cc41c883290292029421183ed07e6224406b401b81f2007c20483310b1e035a005c04501f2007c027801b0016438c79b91af23662b7c02880148017011407c804f103247ec293801f003a002c7118e2d028638a2005c0f9003e003c08d800b04b603247a1411b808a03e4027803f903247ec293801b003a01446e7401b80363ab40ae928d1e6d006e00f803f0036043e0648eb8807f2b4c8cf91af2366149c8f287410fb60634946838b243e1a24989923524024e049c5815b02ae00fc25684d705fa0bec13c820918d231943e1404f808a03e400f804f01ae007c18b85e1057103e6007802080a303348d791b30a4e1d040c6928d246a) (q (ReplayFast.packedGroup 6 0x8c99588f7084601cc2f4926480af0e2c2a1807521060d149898c2d0fca429c8fc813d010a015c05c4089802e0244011838b08d20c9c3f391b9093601d40319083005e3852042c0190107010c70a4081802e02040114079802e008c03c80818d22025c0318e9f117e18042f4820d012101e600b8063041601d403c8073010223dc841408180020fcc01183450f960b6a011c09f0102402c03a907f0c02120c974849b2656042c00b83f300463a6c1a2808300e6215432f90970bde2cba041c5e90f6d020603a907f00c6423c24192e9002e0fcc0408179004e3a6a040c1dd050201ca03ac5b700ea001c04f800720de01d6003807503c201ca03fc3df06ce046203ac54109de005c2db806d80d24c6c04840698bce235a02dc00f0165015e11f824100ad0136048860105dd00e62dd852300e641f42f280bb20dd00de011801c8053002c8374027804e245c0918029007200dc5b6870900b500e60268029004e048c43389170072130405684eb16da1c1c15a805a809b009c0118503009a20fc20c807f15750136026807516d9013601480270a061c1c15a8aba807300a4424826300d100a6013812310ce00a42608495015a00e42ed80e48073009c433833b00fa008c014849d01de005c23483250fca474c09184c1092a02b41ba808f0e460fcc16d890c8053033405b8037005203a4013812301ce176a014c0cd016e03a44248241047e033405b80270246219c48b8023098e00a403b81f3038610640db80ad06ea13d446a4029804e0b0c55d4027804e0ac40148849048201a2014c03902aa01f4234802909d612545b6822d00da0cec490804c80db00a4286806c805300a428a84c100db0334152404d81162a5a014c0390046009c15882b502f600a4120858116da0a6c12e804d0bf22662026c2b30562008c03e81f3023500e6011802705620ad4174817a804f009c01c80e1006d00e6011820b02aa01f4066803903b20134161809303d605ec41f825d07e620cc210851b054a0cec96a80b117310136011803903b2009c0aa80cd03e601dc5e4810f01ce028c066804d015a20cc074404d8676008c1058515005203bc00b809102020264191402980fa00a201cc027006f01d40364029893e01a2013c155019a2db405b822d04ca0914234849d01de0482011c07d019a00dc0118027005205c40348039098214341ac849e807303340118029006e009c0b88069098205ac0ba808106ea124c05180db012a03740368b6d01520222011c023010600dc05784c1078602041ba81bf0099008e041803700462d1c040807d01360c5c1e18041001e024402d82b50e0e2db406a91af0e7e064c01c4083806e003c433810f02aa05d40b880dd01222db41168083014e0aa49654083806e055403e8317152d00de06680f90a360a942898083019e021448b81bf022e00dc92d40f981060334067808510ce048c05684c70982045441f40cf812607a40364083819a03e2040c0cd0102033c04180f9892a2e32041c0cd0106176c05680e5812a20fa041c36900520f1c11740818a6a1524032807d01f2091415a80cd00d2040c286805b045a11a400783ad002d01f6194863900fa101c2068411019a02040f280ad02460554041800f002e05ac0b880af08d203745b6822d023d037603a80e5080201b2041c07d0822033404081e508260204203840d015a048c31c810500da497c11280cd0436037404182b303b2082c0aa8109242e1c0441186690611037606e80b6820b01d45b68265137e0912040c6390826101c206841107e60334092815502ea05dc0b7820b00d21b9424783e507c60dcc014831908a21e9404082b301ca0a5409f8b6d01120a4c3378309127a15f44118527242e2b5c0848127020a0b6448086bb02561a548484127841613fc082408182ea082c0b7817702aa091403b8b6d0126020403681d9044a19ac1848b98824b18e44338abb06e60ad424780e704cd048e48b83c310cd01f641f80cd00fa245c4338075078602dc2478485119101f6974881504d601a42348155107e01d403e8b6d0aa608b4111800f0243005c08fc09102a21e448f28101064d046e40a841b00d9045603a80b6821f033401481bb10cd03e64248b6d09d6127c25f80e980ea20fa057c0e900d214f405740f780e6032e1fb887a8177087c048407380e602ea02cc30100b102ee050907901220afc10390b681433e9c83c80a10c02120c24d80c1212a005c165847a80b3016403740a180c642aa039c05f20f101160af87d8802f011484d908d00e617ec8508601214a03e484f85e1019642042b08045213601cc2f08601002e4292039c045213601cc08a908080e7011408d909a802f043c00b900d01763a7200bc073002303dc00b80112101005e0c0909f002e01ca008c011214203ac0394011808a426c008908c80e314f403880a0823315141cd85d307bd03de84681190a4641c484680f7213a42842f4805f002a384c408842326560244838844f214903de838908d01ee046608c908081ef14f400b909f100e157c55592ef0a4603dc2b8817d096503de85282391d3a03dc709815502a21e4439c8aab097a024208dd08d20e2047c2a9843b214617bc065c0731c26004406590a082333a7470983010232428c090811b0022429485085eb0969048670981210bf602ac2f790708243) (ReplayFast.packedGroup 6 0xa4839802f006e038c74f4037800e00a40068082805f001c839831f01fe00bc0e78007001a0162017c007010a3a7a014c0150052041c048402987ba005600380150165007e003804b0dba01fc0cf4015800e00a401b800b00c6001c005801f002a00bc1869148806f014481f402f800e0564764402b83aa02fa00ac007002a433401384e88053001c02d401580c2018c00a40218a8e120200dc0371d3d004e02c85668023176c30f886280130074003c043002200f4009804300aa0024003907702be02440d78094802700440468483008600240038017009e026c836401180860154004801b0022005c1c480128037010c0048e0c8023004402a806f00860024836804300aa0024002867d005500460218011000e001415485e5003601ca00ac0271f5d004602a80090042010c0088015012200a483685e5000a03cc01c804080530e440c980070a4e46bc41581410fb646cc21182f312520be40148685210d00a63bb81650b92005c84287af1d41008600880150086008404881930052179400284830122001c00b80950e3e273c02690868053064c00391af236624a44e78045210e0e5404540158022010c0398523001241b2008c0090022002c83a401180220054004800b012100561c8819303b500460038009001641da003c0550012002c04880150016001400387b520f5001e008800b000e41b42ff803a802300440059007002a00142f280888023010c003800920da004429387db0052005c048802f1c1900a600480290a6e0054002858300f600ae83d87b5012100460148009002a0aa406880108053001c004801500520aa4836907505fe15a41f982d90f9246e44fa80908053001c004907520da208c2939217026a3832003c0090052001c2bc80910056005a02ac0090051013e01c9006802b16dc00a403b9c1a02ac014401580760054000800f0c02013c38c808d0012108c7cc80a50051013e00780170012383415c8028807700540078001264d0056027801f002a000405a803a809f005480480438012002a00ac20b003e005401ec483002d0056000803b002a0a04046801f00e6180402f802904fa41ea01dc48301850056004801f0052120c2b480c1002e02341f984690ca63832008c00b000a17940394009801200ec00780eb0022010404880730bd20834300844f0009004601d800f0122064c01d800f002a009c74d8e110122010c00480110ab6424c000800527361e3439e80750079002600a803b0012120c24c8aa3009e19d455c80550ac602b41f584f1017a02dc384809300ce021a02ac49901bd013e01384990a66160c04e4015802a013c1ca8078809f01f401d805f009e015203ec03b002a017c2f9800f1f5611f41714055801e3e6a027c03b002a013c007805f00de378a00ac05f002a00ec027800f00be01547d580eb0be6003c03981cd001e11ec2ff8de3071201f202ac04f0076003c02f860103ee02842f4847a809f00ec007805f1f3900ee02f809f00763e74027866d098646aa01dc02100be027c0618055007611f47d5844f012100ee01d81d503a6473201dc18f0075015602f809f0186120c02a40858152208a02ac09f00be0214002900500aa3c1a042c09f00be1014061823901461cac7d285790b063e6c0428526814708e404f805f080a46aa04fc09f0146064c04840a9a42e1c7c38281cb088d029e18680048147027c0c6820b01de04340958ddf004e0c346dc409f813e00ec0ea81d32345027e1058027013e000447b804500e61e6c0a7409f85e2001204dd06f1c1a113483b4099801641b204ac38b0fba1fb44118831064e17840d5409381520872047c02705a1004e06c80128117087c00b408981d601ca042cf9d09a6378a041ce9f004e0072023c047037101f67d480ed1f3501660138e9e800b008c02c80172132386c00281cd2115016601180592116084412a8faa80b3034c84c849900b2386a03cc2510a32157c208825509160f2c232861f07720cd2029c0c900a501d60808bb280e3179c0394047808e01c202bc4dd0b31012e000804a808f0784023405586f2002a027c00f03910106007801680770314005400586020c7c048838b000a46ea015c411043e17841f680fb07dd008e02790ae800b013c85790990326005c1c5800521620d0c8598537068a3a9c19d802302aa00ec0888743007a0104015403b8a6617842d585ae8047053c8d9871f235e1784088400584ee4e3485785e10239000e00e80018006018c00180ef000a14dc03a858120da000424e88d513762cec19d803f2712078c83c400180ea03bc83680271d2e000c00b834501ee00041f980ef004e3a5c03a906d002e0d14011800307ba2cba001c0ef000a14dc2c08023000600ec24188d500aa2cec576838106963852001c0050a6e008c07780750b0241cc836848300f6000c00b907b00e601f42f1870d1d2d008e077802280a3018c005400580ea001424180ef004600ec836866120e900160288023001e007c8f980048047008c837405180a201d402b906d20ea01e400b84db0103009c74b407980ea164c836405780c6014401d89bb067623541c08055185a429a002c00f000a074406b403b804e020400b809100ae0354011838b00ea0214225834526261f9c39e803b00c6020a02bc0170122020403c8089004602140318056810b))) (q (ReplayFast.packedGroup 5 0x46105804700050036003820b00060d7c19685330a922dd490a845d00921094000802700ca24b4152831b002201ac945813b0ae604f403b82030369000600a800d0006082c003800f002600a402c8001215246bc8d982c1000e003c52d4001800e004c014800f215a000400290730472155c0484013800e003c00e8063001e024483d8063001e10b40ff8041139a004c0029077004e003c02380730f0e247439c82f9045e0cec74b81631c19004e3cb88d4801b001c00683390016403c2f69016801b003c01f8007001e0a0a001c0030132001c105800f0896000e003820b001e00340118017002601040018019001e179c03985470bea161401f90771676005483a82ff127e024200cc01700c6000c00b800f0032006c1f983f700e63e6401380208037001c020800f00462cbc19d89bb1f31006603080168007001c00780030045004e003820b001e00340118013000e003c00140138416003400b800f0026009c047801901962cbc03983f30041006600780270bea03d474b4013800e004c1054017800e003c0118019000e006c007801700d201cc00f833b01fa0d140cc81751d3d007e00a8007001e005c1c488ad1c29006e0078017000e003c00a8e15000e149c56b800f0602231c00d4019800e003c0118e15004a0052006c20b003e00340208007001e00648d791b320e608e40158059121642a42c18e15059a0052015c007001e15aa00cc007001e006200fc00704160034020800f0be20054015801d0416003c013806318d60c046de85a31c2e160c00f402b8416003402080150be2003c1f983f700e600a401380210b06018c00f4029800e004e007801c801b001c007800d002600662f990728027001c007800d1a1e342c8d785270fd22b5c0098059068a2e1c4638b2f0c6a11b42388449074a141c3b18019047241ca00cc007001e016431a8097235e1cdc8da8a9702c2031c00c80350121004e00391af0fd246cc006800f1f4208ec20782e10b7a2bf2006c00f10ea009c3498345001e4a72004c029001a018c0098099002a00a4006802b007e179c03980170be200142c2872120ea0bfc0048001137641dc19d815f022500ae009809919f60054014800d002e46bc39b91b3003e16142c1800520ee01740af8d131f322e6410780810b46111c9c588f507ea093c11a81a501e1007e1668e0c8027007c0148017002a00340488013139a147483b401381fe17c40388005028a0b7400982f9008a19fa00fc02900c60032009c35d1376007c3fb8198801b001c839802b000e0034009402b802e001c8398e9f00be3e8405389bb00020cec0298e15012200ac0424029800e) (q (ReplayFast.packedGroup 2 0xb46e1400b80c60012004c0ef00050016005800380120006003820b001e000c00a800100821524023806d00e5000600189cd000e082c007801100e601a400680910002001400991af2366113c1098e968027001c105800f099d0006003820b001e00440008033003a0004001820b0a922a8446a80310739) (ReplayFast.packedGroup 0 0x40018005029600240028001000e002c02b8e5700be37b4411871f004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36839 : (runProg 6 (evenMask 217) (s36839,get4 s36839 0) p36839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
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
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h67 h74 h75 h85 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s36839 := ⟨⟨⟨⟨⟨⟨Z158,Z3716,Z7486,Z158⟩,⟨(R Z1385 u11 11),Z5292,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2162 u10 10),Z5855,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2936 113),(R Z6798 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z3881,(R Z7589 u83 83),(R u75 (R u67 Z555 67) 75)⟩,⟨(R u32 Z1577 32),Z5410,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,(R (R Z6126 u71 71) u89 89),Z2326,Z2326⟩,⟨Z3078,Z6938,Z3078,Z3078⟩⟩,⟨⟨Z894,Z4903,(R Z7732 u89 89),Z894⟩,⟨Z1822,Z5563,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R Z6412 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z3261 u119 119),(R Z7075 u71 71),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z1146 u85 85),Z5164,Z7826,(R Z1146 u85 85)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨(R u113 Z2712 113),Z6630,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3501,(R Z7172 u71 71),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z288,Z3773,(R Z7515 u89 89),Z288⟩,⟨(R u96 Z1450 96),Z5310,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,Z5895,Z2183,Z2183⟩,⟨Z2985,(R (R Z6831 u68 68) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u9 Z625 9),Z4762,(R Z7609 u83 83),(R u9 Z625 9)⟩,⟨(R u32 Z1628 32),Z5459,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2343,(R Z6297 u83 83),Z2343,Z2343⟩,⟨Z3118,(R Z6965 u83 83),Z3118,Z3118⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5041,Z7751,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z5603,Z1873,Z1873⟩,⟨(R u112 Z2484 112),(R Z6496 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3331,(R (R Z7097 u71 71) u83 83),Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),Z5189,(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,⟨Z2030,Z5767,Z2030,Z2030⟩,⟨Z2774,Z6664,Z2774,Z2774⟩,⟨Z3564,(R Z7416 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z353,Z3826,(R Z7533 u99 99),Z353⟩,⟨Z1508,Z5359,Z1508,Z1508⟩,⟨(R u48 Z2243 48),(R Z5998 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3011,(R (R Z6853 u68 68) u99 99),Z3011,Z3011⟩⟩,⟨⟨Z679,Z4804,(R Z7691 u89 89),Z679⟩,⟨(R u96 Z1651 96),Z5504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6323,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3154,Z6995,Z3154,Z3154⟩⟩,⟨⟨(R Z1037 u83 83),Z5072,(R Z7776 u99 99),(R Z1037 u83 83)⟩,⟨Z1929,Z5658,Z1929,Z1929⟩,⟨(R u113 Z2554 113),(R Z6536 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3388,(R (R Z7126 u71 71) u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z1245 96),Z5225,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5793,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6723 u68 68),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3618,Z7445,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z3860,Z7556,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1535 32),Z5389,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R Z6050 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3043,(R Z6886 u71 71),Z3043,Z3043⟩⟩,⟨⟨Z748,Z4860,(R Z7710 u89 89),Z748⟩,⟨Z1752,Z5538,Z1752,Z1752⟩,⟨(R u48 Z2410 48),Z6364,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3205,Z7016,Z3205,Z3205⟩⟩,⟨⟨(R u21 Z1103 21),Z5113,Z7800,(R u21 Z1103 21)⟩,⟨Z1958,Z5707,Z1958,Z1958⟩,⟨Z2659,(R Z6576 u99 99),Z2659,Z2659⟩,⟨Z3456,(R Z7149 u71 71),Z3456,Z3456⟩⟩,⟨⟨(R Z1328 u10 10),Z5263,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2104 u33 33),Z5825,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2893,(R Z6779 u68 68),Z2893,Z2893⟩,⟨Z3658,Z7463,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3756,(R Z7491 u83 83),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1418 32),Z5297,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2167,Z5861,Z2167,Z2167⟩,⟨Z2952,(R Z6804 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3886,(R Z7594 u83 83),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1581 32),Z5416,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2331,(R Z6138 u71 71),Z2331,Z2331⟩,⟨Z3099,(R Z6948 u89 89),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4932,(R Z7736 u99 99),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5571,Z1834,Z1834⟩,⟨(R u112 Z2472 112),(R Z6420 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7082 u71 71) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u55 Z1155 55),Z5170,Z7836,(R u55 Z1155 55)⟩,⟨(R u55 Z1989 55),Z5747,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2734,Z6635,Z2734,Z2734⟩,⟨Z3515,(R Z7402 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3795,(R Z7520 u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),Z5328,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z5942,Z2200,Z2200⟩,⟨Z2992,(R (R Z6836 u68 68) u89 89),Z2992,Z2992⟩⟩,⟨⟨Z634,Z4767,(R Z7613 u83 83),Z634⟩,⟨(R u32 Z1635 32),Z5469,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2347,(R Z6305 u89 89),Z2347,Z2347⟩,⟨(R Z3130 u53 53),(R Z6982 u89 89),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z990,Z5055,Z7757,Z990⟩,⟨Z1899,Z5628,Z1899,Z1899⟩,⟨(R u113 Z2506 113),(R Z6504 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R Z7101 u71 71) u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1210 32),Z5198,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5774,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2780,Z6684,Z2780,Z2780⟩,⟨Z3575,(R Z7421 u83 83),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z359,Z3830,(R Z7538 u99 99),Z359⟩,⟨(R Z1516 u85 85),Z5371,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2253 48),(R Z6006 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3020 u51 51),(R Z6858 u68 68),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z695,Z4816,(R Z7696 u89 89),Z695⟩,⟨(R u96 Z1655 96),Z5521,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z6329,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3158,(R Z7002 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R Z1041 u68 68),Z5081,(R Z7781 u99 99),(R Z1041 u68 68)⟩,⟨Z1934,Z5679,Z1934,Z1934⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,(R Z7131 u71 71),Z3395,Z3395⟩⟩,⟨⟨Z1258,Z5232,Z1258,Z1258⟩,⟨(R u112 Z2076 112),Z5803,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u55 Z2841 55),(R (R Z6733 u68 68) u71 71),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3633,Z7450,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3866,Z7565,(R u74 Z501 74)⟩,⟨(R u96 Z1549 96),Z5394,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R Z6059 u89 89),Z2295,Z2295⟩,⟨Z3048,(R Z6891 u71 71),Z3048,Z3048⟩⟩,⟨⟨(R u75 Z769 75),Z4871,(R Z7715 u89 89),(R u75 Z769 75)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5543,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),Z6370,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3210,Z7021,Z3210,Z3210⟩⟩,⟨⟨Z1121,Z5130,Z7805,Z1121⟩,⟨Z1963,Z5714,Z1963,Z1963⟩,⟨Z2664,(R Z6584 u99 99),Z2664,Z2664⟩,⟨Z3463,(R Z7153 u71 71),Z3463,Z3463⟩⟩,⟨⟨(R u74 Z1347 74),Z5269,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2130 u97 97),Z5832,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u49 Z2902 49),(R (R Z6784 u68 68) u99 99),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3665,Z7468,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3761,(R Z7495 u83 83),Z262⟩,⟨(R u32 Z1425 32),Z5302,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2171 74),Z5865,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2959,(R (R (R Z6809 u68 68) u83 83) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R Z591 u10 10),Z4753,(R (R Z7599 u83 83) u99 99),(R Z591 u10 10)⟩,⟨(R u96 Z1601 96),Z5429,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,(R Z6146 u71 71),Z2335,Z2335⟩,⟨Z3105,Z6954,Z3105,Z3105⟩⟩,⟨⟨Z924,Z4950,Z7741,Z924⟩,⟨Z1858,Z5579,Z1858,Z1858⟩,⟨(R u112 Z2476 112),(R Z6424 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7087 u71 71),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z5179,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1996 55),Z5751,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2754,Z6643,Z2754,Z2754⟩,⟨Z3524,Z7406,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z308,Z3813,Z7524,Z308⟩,⟨Z1479,Z5333,Z1479,Z1479⟩,⟨(R Z2214 u11 11),(R (R Z5960 u68 68) u71 71),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2996,(R Z6842 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z654,Z4779,(R Z7622 u83 83),Z654⟩,⟨(R u96 Z1643 96),Z5480,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6310,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3139,(R Z6986 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z997,Z5062,Z7767,Z997⟩,⟨(R Z1918 u97 97),Z5642,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2512 113),(R Z6512 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R (R Z7106 u71 71) u83 83),Z3357,Z3357⟩⟩,⟨⟨(R u32 Z1219 32),Z5204,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z5782,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2784,Z6706,Z2784,Z2784⟩,⟨Z3593,(R Z7436 u89 89),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z378,Z3847,Z7543,Z378⟩,⟨(R u32 Z1521 32),Z5376,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),(R Z6018 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3030,(R Z6863 u68 68),Z3030,Z3030⟩⟩,⟨⟨(R u74 Z715 74),Z4837,(R (R Z7700 u89 89) u99 99),(R u74 Z715 74)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6338,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3175,(R Z7007 u99 99),Z3175,Z3175⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5092,(R Z7788 u99 99),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1946,Z5685,Z1946,Z1946⟩,⟨Z2628,Z6560,Z2628,Z2628⟩,⟨Z3433,(R (R Z7137 u71 71) u99 99),Z3433,Z3433⟩⟩,⟨⟨(R u9 Z1266 9),Z5242,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2086,Z5811,Z2086,Z2086⟩,⟨Z2866,(R (R (R Z6739 u68 68) u71 71) u99 99),Z2866,Z2866⟩,⟨Z3641,(R Z7454 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3873,(R (R Z7580 u83 83) u89 89),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z5399,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2309,Z6076,Z2309,Z2309⟩,⟨Z3052,(R Z6895 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4885,(R Z7720 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5550,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z6384,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u55 Z3228 55),Z7030,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1138,Z5138,Z7811,Z1138⟩,⟨Z1969,Z5728,Z1969,Z1969⟩,⟨Z2673,(R Z6600 u99 99),Z2673,Z2673⟩,⟨Z3488,(R Z7158 u71 71),Z3488,Z3488⟩⟩,⟨⟨(R u74 Z1353 74),Z5275,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5837,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u49 Z2910 49),(R Z6788 u68 68),(R u49 Z2910 49),(R u49 Z2910 49)⟩,⟨Z3677,Z7473,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3765,(R Z7500 u83 83),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),Z5306,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),Z5870,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2968 u50 50),(R (R Z6816 u68 68) u83 83),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z619 9),Z4758,(R (R Z7604 u83 83) u99 99),(R u9 Z619 9)⟩,⟨(R u96 Z1607 96),Z5441,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2339,(R Z6160 u71 71),Z2339,Z2339⟩,⟨Z3111,(R Z6961 u83 83),Z3111,Z3111⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5013,Z7746,(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1868 u68 68) u99 99),Z5583,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u112 Z2480 112),(R Z6440 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3320,(R Z7092 u71 71),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5185,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2026 u71 71) u99 99) u119 119),Z5760,(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R (R Z2026 u71 71) u99 99) u119 119)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6650,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3533,(R (R Z7412 u83 83) u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3821,Z7529,(R (R Z321 u3 3) u5 5)⟩,⟨(R u21 Z1484 21),Z5338,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u75 Z2228 75),(R Z5990 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3000,(R (R Z6848 u68 68) u99 99),Z3000,Z3000⟩⟩,⟨⟨(R Z667 u73 73),Z4791,(R Z7632 u83 83),(R Z667 u73 73)⟩,⟨(R u96 Z1647 96),Z5487,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6318,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3150,(R Z6991 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z1015,Z5068,(R Z7771 u99 99),Z1015⟩,⟨(R (R Z1923 u69 69) u97 97),Z5648,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2550 113),(R Z6528 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3378,(R (R Z7121 u71 71) u89 89),Z3378,Z3378⟩⟩,⟨⟨(R u96 Z1238 96),Z5217,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5786,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 Z2796 55),(R (R Z6713 u68 68) u71 71),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3614,(R Z7441 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3854,Z7547,(R Z403 u71 71)⟩,⟨(R u32 Z1531 32),Z5380,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z6026 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3034,(R Z6869 u68 68),Z3034,Z3034⟩⟩,⟨⟨Z739,Z4854,(R Z7705 u89 89),Z739⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5532,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6348,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3182,Z7011,Z3182,Z3182⟩⟩,⟨⟨(R u21 Z1099 21),Z5101,(R Z7795 u99 99),(R u21 Z1099 21)⟩,⟨Z1954,Z5692,Z1954,Z1954⟩,⟨Z2648,(R Z6572 u99 99),Z2648,Z2648⟩,⟨Z3451,(R (R Z7143 u71 71) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z1307,Z5256,Z1307,Z1307⟩,⟨Z2095,Z5815,Z2095,Z2095⟩,⟨(R Z2888 u119 119),(R (R Z6743 u68 68) u71 71),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3647,(R Z7459 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u75 Z545 75),Z3877,(R (R Z7585 u83 83) u89 89),(R u75 Z545 75)⟩,⟨(R u32 Z1573 32),Z5404,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R Z6110 u71 71),Z2315,Z2315⟩,⟨Z3068,Z6932,Z3068,Z3068⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4897,(R Z7725 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨Z2453,Z6400,Z2453,Z2453⟩,⟨Z3250,(R (R Z7069 u71 71) u83 83),Z3250,Z3250⟩⟩,⟨⟨(R Z1142 u85 85),Z5147,Z7818,(R Z1142 u85 85)⟩,⟨Z1973,Z5738,Z1973,Z1973⟩,⟨Z2677,Z6612,Z2677,Z2677⟩,⟨Z3495,(R Z7165 u71 71),Z3495,Z3495⟩⟩,⟨⟨Z1369,Z5287,Z1369,Z1369⟩,⟨Z2150,Z5848,Z2150,Z2150⟩,⟨(R u113 Z2924 113),(R (R Z6793 u68 68) u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3710,Z7478,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3719,Z7487,Z159⟩,⟨(R u75 Z1405 75),Z5293,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2164,Z5856,Z2164,Z2164⟩,⟨Z2946,(R Z6799 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z3882,(R Z7590 u83 83),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u32 Z1578 32),Z5411,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,(R (R Z6128 u71 71) u89 89),Z2327,Z2327⟩,⟨Z3080,Z6939,Z3080,Z3080⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4904,(R Z7733 u99 99),(R (R Z905 u17 17) u50 50)⟩,⟨Z1824,Z5564,Z1824,Z1824⟩,⟨(R u48 Z2465 48),(R (R Z6414 u83 83) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R Z3262 u119 119),(R Z7077 u71 71),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1147,Z5165,Z7830,Z1147⟩,⟨Z1978,Z5744,Z1978,Z1978⟩,⟨(R u113 Z2713 113),Z6632,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3505,(R Z7398 u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z289,Z3774,(R Z7516 u89 89),Z289⟩,⟨(R u96 Z1451 96),Z5311,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z5914,Z2189,Z2189⟩,⟨Z2987,(R (R Z6832 u68 68) u89 89),Z2987,Z2987⟩⟩,⟨⟨Z628,Z4764,(R Z7610 u83 83),Z628⟩,⟨(R u32 Z1629 32),Z5460,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2344,(R Z6298 u83 83),Z2344,Z2344⟩,⟨Z3121,(R Z6966 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5047,Z7753,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5608,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R (R Z6498 u89 89) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3333,(R (R (R Z7098 u71 71) u83 83) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z1201,Z5191,Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z5770,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2775,Z6668,Z2775,Z2775⟩,⟨Z3566,(R Z7417 u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z354,Z3827,(R Z7534 u99 99),Z354⟩,⟨(R (R Z1513 u85 85) u89 89),Z5361,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),(R Z6000 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3012,(R (R Z6854 u68 68) u99 99),Z3012,Z3012⟩⟩,⟨⟨Z680,Z4808,(R Z7692 u89 89),Z680⟩,⟨(R u96 Z1652 96),Z5505,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6324,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3155,Z6998,Z3155,Z3155⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5076,(R Z7777 u99 99),(R (R Z1038 u68 68) u83 83)⟩,⟨Z1930,Z5662,Z1930,Z1930⟩,⟨(R u113 Z2555 113),Z6540,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3390,(R (R Z7127 u71 71) u89 89),Z3390,Z3390⟩⟩,⟨⟨(R u96 Z1247 96),Z5227,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z5794,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z6724 u68 68),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3619,Z7446,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z3861,Z7558,(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1546 96),Z5390,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),(R Z6052 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3044,(R Z6887 u71 71),Z3044,Z3044⟩⟩,⟨⟨(R Z749 u11 11),Z4863,(R Z7711 u89 89),(R Z749 u11 11)⟩,⟨Z1755,Z5539,Z1755,Z1755⟩,⟨(R u48 Z2411 48),(R Z6365 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3206,Z7017,Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1104 21),Z5116,Z7801,(R u21 Z1104 21)⟩,⟨Z1959,Z5708,Z1959,Z1959⟩,⟨Z2661,(R Z6578 u99 99),Z2661,Z2661⟩,⟨Z3458,(R Z7150 u71 71),Z3458,Z3458⟩⟩,⟨⟨Z1329,Z5264,Z1329,Z1329⟩,⟨Z2110,Z5826,Z2110,Z2110⟩,⟨(R u49 Z2895 49),(R (R Z6780 u68 68) u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3660,Z7465,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3758,(R (R Z7492 u83 83) u99 99),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1419 32),Z5298,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2168,Z5862,Z2168,Z2168⟩,⟨Z2953,(R Z6805 u68 68),Z2953,Z2953⟩⟩,⟨⟨Z565,Z4733,(R Z7596 u83 83),Z565⟩,⟨(R u32 Z1582 32),Z5417,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,(R Z6140 u71 71),Z2332,Z2332⟩,⟨Z3101,(R Z6950 u99 99),Z3101,Z3101⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4935,(R Z7738 u99 99),(R (R Z909 u2 2) u50 50)⟩,⟨Z1843,Z5574,Z1843,Z1843⟩,⟨(R u112 Z2473 112),(R Z6421 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7084 u71 71) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1159 21),Z5172,Z7842,(R u21 Z1159 21)⟩,⟨Z1990,Z5748,Z1990,Z1990⟩,⟨Z2748,Z6636,Z2748,Z2748⟩,⟨Z3517,Z7403,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3799,(R Z7521 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),Z5329,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,(R Z5954 u68 68),Z2201,Z2201⟩,⟨Z2993,(R (R Z6837 u68 68) u89 89),Z2993,Z2993⟩⟩,⟨⟨(R u9 Z637 9),Z4768,(R Z7615 u83 83),(R u9 Z637 9)⟩,⟨(R u32 Z1636 32),Z5471,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),(R Z6306 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3131 u53 53),(R (R Z6983 u89 89) u99 99),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z992,Z5058,Z7758,Z992⟩,⟨Z1900,Z5631,Z1900,Z1900⟩,⟨(R u113 Z2507 113),(R Z6506 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,(R (R Z7102 u71 71) u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1215 32),Z5200,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z5776,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2781,Z6688,Z2781,Z2781⟩,⟨Z3579,(R Z7422 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z360,Z3831,Z7539,Z360⟩,⟨(R (R Z1517 u85 85) u89 89),Z5372,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6008 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3021 u51 51),(R Z6860 u68 68),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z697 u10 10),Z4818,(R (R Z7697 u89 89) u99 99),(R Z697 u10 10)⟩,⟨(R u96 Z1656 96),Z5524,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z6330,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3163,(R Z7003 u99 99),Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1044 21),Z5083,(R Z7782 u99 99),(R u21 Z1044 21)⟩,⟨Z1941,Z5680,Z1941,Z1941⟩,⟨Z2574,Z6548,Z2574,Z2574⟩,⟨Z3397,(R Z7134 u71 71),Z3397,Z3397⟩⟩,⟨⟨(R u9 Z1260 9),Z5233,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2079,Z5806,Z2079,Z2079⟩,⟨(R u55 Z2843 55),(R (R Z6734 u68 68) u71 71),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3635,Z7451,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z3868,Z7566,(R u74 Z504 74)⟩,⟨(R u96 Z1556 96),Z5395,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2300,(R Z6068 u99 99),Z2300,Z2300⟩,⟨Z3049,(R (R Z6892 u71 71) u99 99),Z3049,Z3049⟩⟩,⟨⟨(R Z774 u71 71),Z4875,(R Z7716 u89 89),(R Z774 u71 71)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5547,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2431 112),Z6372,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3211,Z7022,Z3211,Z3211⟩⟩,⟨⟨Z1133,Z5131,Z7807,Z1133⟩,⟨Z1966,Z5715,Z1966,Z1966⟩,⟨Z2670,(R Z6592 u99 99),Z2670,Z2670⟩,⟨Z3464,(R Z7155 u71 71),Z3464,Z3464⟩⟩,⟨⟨(R u74 Z1349 74),Z5271,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5833,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u49 Z2904 49),(R Z6785 u68 68),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3668,Z7469,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3762,(R Z7496 u83 83),Z263⟩,⟨(R u32 Z1426 32),Z5303,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2172 74),Z5866,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2962,(R (R Z6810 u68 68) u83 83),Z2962,Z2962⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4754,(R (R Z7600 u83 83) u99 99),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1602 96),Z5430,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,(R Z6148 u71 71),Z2336,Z2336⟩,⟨Z3106,Z6957,Z3106,Z3106⟩⟩,⟨⟨Z927,Z4971,Z7742,Z927⟩,⟨(R Z1865 u99 99),Z5580,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2477 112),(R Z6428 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7088 u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z5181,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u55 Z1997 55),Z5757,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6644,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3525,Z7408,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z309,Z3816,Z7525,Z309⟩,⟨(R u21 Z1480 21),Z5334,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2218,(R Z5970 u68 68),Z2218,Z2218⟩,⟨Z2997,(R Z6843 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z660,Z4780,(R Z7626 u83 83),Z660⟩,⟨(R u96 Z1644 96),Z5482,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6312,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3141,(R Z6987 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z999,Z5065,Z7768,Z999⟩,⟨(R (R Z1919 u69 69) u97 97),Z5643,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2515 113),(R Z6514 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3359,(R (R Z7118 u71 71) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z1221 32),Z5206,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z5783,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2785,Z6708,Z2785,Z2785⟩,⟨Z3594,(R Z7437 u89 89),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z379,Z3848,Z7544,Z379⟩,⟨(R u32 Z1522 32),Z5377,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),(R Z6020 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3031,(R Z6864 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z721,Z4848,(R (R Z7702 u89 89) u99 99),Z721⟩,⟨Z1723,Z5529,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6340,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3176,(R Z7008 u99 99),Z3176,Z3176⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5093,(R Z7789 u99 99),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1950,Z5686,Z1950,Z1950⟩,⟨Z2645,Z6564,Z2645,Z2645⟩,⟨Z3434,(R (R Z7138 u71 71) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u9 Z1270 9),Z5248,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2089,Z5812,Z2089,Z2089⟩,⟨Z2878,(R (R Z6740 u68 68) u71 71),Z2878,Z2878⟩,⟨Z3642,(R Z7455 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3874,(R (R Z7581 u83 83) u89 89),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z5401,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6084,Z2312,Z2312⟩,⟨Z3054,(R Z6896 u71 71),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4887,(R Z7721 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5555,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6392,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u55 Z3229 55),Z7034,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1139,Z5139,Z7815,Z1139⟩,⟨Z1970,Z5731,Z1970,Z1970⟩,⟨Z2674,Z6604,Z2674,Z2674⟩,⟨Z3489,(R Z7161 u71 71),Z3489,Z3489⟩⟩,⟨⟨(R Z1355 u89 89),Z5280,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨(R u49 Z2911 49),(R Z6790 u68 68),(R u49 Z2911 49),(R u49 Z2911 49)⟩,⟨Z3703,Z7474,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3767,(R Z7512 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),Z5307,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,Z5871,Z2179,Z2179⟩,⟨(R Z2970 u50 50),(R (R Z6817 u68 68) u83 83),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z621,Z4759,(R Z7605 u83 83),Z621⟩,⟨(R u96 Z1608 96),Z5453,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2340,(R Z6164 u71 71),Z2340,Z2340⟩,⟨Z3112,(R (R Z6962 u83 83) u99 99),Z3112,Z3112⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5019,Z7747,(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1869 u68 68) u99 99),Z5585,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u112 Z2481 112),(R Z6444 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3322,(R Z7093 u71 71),Z3322,Z3322⟩⟩,⟨⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),Z5186,(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119)⟩,⟨(R (R Z2027 u71 71) u119 119),Z5764,(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2764,Z6652,Z2764,Z2764⟩,⟨Z3555,(R Z7413 u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3823,Z7530,(R (R Z322 u3 3) u5 5)⟩,⟨(R u21 Z1486 21),Z5339,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u75 Z2231 75),(R Z5992 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3005,(R (R Z6849 u68 68) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4795,(R (R Z7688 u89 89) u99 99),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z5490,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6320,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3151,(R Z6992 u99 99),Z3151,Z3151⟩⟩,⟨⟨Z1028,Z5069,(R Z7773 u99 99),Z1028⟩,⟨Z1924,Z5649,Z1924,Z1924⟩,⟨(R u113 Z2551 113),(R Z6530 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3380,(R (R Z7122 u71 71) u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u96 Z1241 96),Z5220,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5787,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2797 55),(R Z6716 u68 68),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3615,(R Z7442 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z3855,Z7549,(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1532 32),Z5381,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z6028 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3035,(R Z6871 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z740,Z4855,(R Z7706 u89 89),Z740⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5533,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6358 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3184,Z7013,Z3184,Z3184⟩⟩,⟨⟨(R u21 Z1100 21),Z5107,(R Z7796 u99 99),(R u21 Z1100 21)⟩,⟨Z1955,Z5701,Z1955,Z1955⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6573 u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3452,(R Z7145 u71 71),Z3452,Z3452⟩⟩,⟨⟨Z1312,Z5257,Z1312,Z1312⟩,⟨(R u9 Z2096 9),Z5816,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2890 u119 119),(R (R Z6745 u68 68) u71 71),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3649,(R Z7460 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),Z3878,(R (R Z7586 u83 83) u89 89),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u32 Z1574 32),Z5406,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2317,(R Z6114 u71 71),Z2317,Z2317⟩,⟨Z3074,(R Z6933 u83 83),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4899,(R Z7726 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1819,Z5560,Z1819,Z1819⟩,⟨(R u48 Z2456 48),(R (R Z6407 u83 83) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3253,(R (R Z7071 u71 71) u89 89),Z3253,Z3253⟩⟩,⟨⟨(R Z1143 u85 85),Z5151,Z7820,(R Z1143 u85 85)⟩,⟨Z1974,Z5739,Z1974,Z1974⟩,⟨Z2678,Z6620,Z2678,Z2678⟩,⟨Z3496,(R Z7166 u71 71),Z3496,Z3496⟩⟩,⟨⟨Z1371,Z5288,Z1371,Z1371⟩,⟨Z2153,Z5849,Z2153,Z2153⟩,⟨(R u113 Z2927 113),(R (R Z6795 u68 68) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3712,Z7480,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3733,Z7488,Z160⟩,⟨(R (R Z1408 u83 83) u89 89),Z5294,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2165,Z5858,Z2165,Z2165⟩,⟨Z2947,(R Z6800 u68 68),Z2947,Z2947⟩⟩,⟨⟨(R u75 Z557 75),Z3883,(R Z7591 u83 83),(R u75 Z557 75)⟩,⟨(R u32 Z1579 32),Z5413,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2328,(R (R Z6134 u71 71) u99 99),Z2328,Z2328⟩,⟨Z3081,Z6941,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4916,(R Z7734 u99 99),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1825,Z5565,Z1825,Z1825⟩,⟨(R u48 Z2467 48),(R (R Z6416 u83 83) u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3264,(R Z7080 u71 71),Z3264,Z3264⟩⟩,⟨⟨Z1148,Z5166,Z7831,Z1148⟩,⟨Z1984,Z5745,Z1984,Z1984⟩,⟨(R u113 Z2724 113),Z6633,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3506,(R Z7400 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z293,Z3793,(R Z7517 u89 89),Z293⟩,⟨(R u96 Z1452 96),Z5312,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z5922,Z2191,Z2191⟩,⟨Z2988,(R (R Z6833 u68 68) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z630 9),Z4765,(R Z7611 u83 83),(R u9 Z630 9)⟩,⟨(R u32 Z1632 32),Z5463,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2345,(R Z6299 u83 83),Z2345,Z2345⟩,⟨Z3124,(R Z6968 u83 83),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5052,Z7754,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5616,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R (R Z6500 u89 89) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3335,(R (R Z7099 u71 71) u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1206 32),Z5192,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5772,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2776,Z6672,Z2776,Z2776⟩,⟨Z3569,(R Z7418 u83 83),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z356,Z3828,(R Z7536 u99 99),Z356⟩,⟨(R (R Z1514 u85 85) u89 89),Z5362,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6002 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3015,(R Z6856 u68 68),Z3015,Z3015⟩⟩,⟨⟨(R Z693 u10 10),Z4811,(R Z7694 u89 89),(R Z693 u10 10)⟩,⟨(R u96 Z1653 96),Z5507,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z6326,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3156,Z7000,Z3156,Z3156⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5078,(R Z7779 u99 99),(R (R Z1039 u68 68) u83 83)⟩,⟨Z1931,Z5670,Z1931,Z1931⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3393,(R (R Z7128 u71 71) u99 99),Z3393,Z3393⟩⟩,⟨⟨Z1255,Z5230,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z5795,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6726 u68 68),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3620,Z7447,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3862,Z7560,(R u74 Z497 74)⟩,⟨(R u96 Z1547 96),Z5391,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R Z6057 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3046,(R (R Z6888 u71 71) u83 83),Z3046,Z3046⟩⟩,⟨⟨(R u75 Z762 75),Z4864,(R Z7712 u89 89),(R u75 Z762 75)⟩,⟨(R Z1759 u97 97),Z5540,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2428 112),(R Z6367 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3207,Z7019,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1105 21),Z5122,Z7802,(R u21 Z1105 21)⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨Z2662,(R Z6580 u99 99),Z2662,Z2662⟩,⟨Z3460,(R Z7151 u71 71),Z3460,Z3460⟩⟩,⟨⟨(R Z1330 u10 10),Z5266,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2115,Z5827,Z2115,Z2115⟩,⟨(R u49 Z2898 49),(R (R Z6782 u68 68) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3661,Z7466,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z3759,(R Z7493 u83 83),Z247⟩,⟨(R u32 Z1420 32),Z5299,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2169 74),Z5863,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2956,(R (R (R Z6807 u68 68) u83 83) u89 89),Z2956,Z2956⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4740,(R (R Z7597 u83 83) u99 99),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1599 96),Z5423,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R Z6142 u71 71),Z2333,Z2333⟩,⟨Z3103,Z6952,Z3103,Z3103⟩⟩,⟨⟨Z920,Z4942,(R Z7739 u99 99),Z920⟩,⟨Z1844,Z5575,Z1844,Z1844⟩,⟨(R u112 Z2474 112),(R Z6422 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7085 u71 71),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1160 21),Z5174,Z7852,(R u21 Z1160 21)⟩,⟨(R u55 Z1993 55),Z5749,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2749,Z6641,Z2749,Z2749⟩,⟨Z3519,Z7404,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3800,(R Z7522 u99 99),(R (R Z298 u66 66) u69 69)⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨Z2203,(R Z5956 u68 68),Z2203,Z2203⟩,⟨Z2994,(R (R Z6838 u68 68) u89 89),Z2994,Z2994⟩⟩,⟨⟨Z647,Z4773,(R Z7616 u83 83),Z647⟩,⟨(R u32 Z1639 32),Z5472,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2350 48),(R Z6307 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3132,(R Z6984 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z993,Z5060,Z7762,Z993⟩,⟨Z1905,Z5634,Z1905,Z1905⟩,⟨(R u113 Z2508 113),(R Z6508 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R (R Z7104 u71 71) u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u32 Z1216 32),Z5202,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z5777,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2782,Z6702,Z2782,Z2782⟩,⟨Z3589,(R Z7434 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z372,Z3832,Z7540,Z372⟩,⟨(R (R Z1518 u85 85) u89 89),Z5373,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6010 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3023 u51 51),(R Z6861 u68 68),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u74 Z702 74),Z4824,(R (R Z7698 u89 89) u99 99),(R u74 Z702 74)⟩,⟨(R u96 Z1657 96),Z5525,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z6331,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3166,(R Z7004 u99 99),Z3166,Z3166⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5086,(R Z7784 u99 99),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1943,Z5681,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3399,(R Z7135 u71 71),Z3399,Z3399⟩⟩,⟨⟨Z1261,Z5234,Z1261,Z1261⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨(R u55 Z2844 55),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3637,Z7452,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3869,(R (R Z7578 u83 83) u89 89),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),Z5396,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2303,Z6070,Z2303,Z2303⟩,⟨Z3050,(R Z6893 u71 71),Z3050,Z3050⟩⟩,⟨⟨Z777,Z4881,(R Z7717 u89 89),Z777⟩,⟨(R (R Z1763 u66 66) u97 97),Z5548,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),Z6376,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u55 Z3222 55),Z7025,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z1134,Z5134,Z7809,Z1134⟩,⟨Z1967,Z5720,Z1967,Z1967⟩,⟨Z2671,(R Z6594 u99 99),Z2671,Z2671⟩,⟨Z3465,(R Z7156 u71 71),Z3465,Z3465⟩⟩,⟨⟨(R u74 Z1350 74),Z5272,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5834,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u49 Z2907 49),(R Z6786 u68 68),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3670,Z7471,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z3763,(R Z7498 u83 83),Z267⟩,⟨(R u32 Z1430 32),Z5304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z5867,Z2176,Z2176⟩,⟨Z2965,(R (R Z6811 u68 68) u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4756,(R (R Z7602 u83 83) u99 99),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1604 96),Z5434,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2337,(R Z6150 u71 71),Z2337,Z2337⟩,⟨Z3108,Z6958,Z3108,Z3108⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5001,Z7743,(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1866 u68 68) u99 99),Z5581,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2478 112),(R Z6432 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7089 u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u55 Z1167 55),Z5183,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5758,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6647,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3528,Z7409,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z310,Z3818,Z7526,Z310⟩,⟨(R u21 Z1481 21),Z5336,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u75 Z2219 75),(R (R Z5980 u68 68) u83 83),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2998,(R Z6845 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4782,(R Z7630 u83 83),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z5484,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6314 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3145,(R Z6989 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z1005,Z5066,(R Z7769 u99 99),Z1005⟩,⟨(R (R Z1920 u69 69) u97 97),Z5646,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6516 u89 89),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3372,(R (R (R Z7119 u71 71) u89 89) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u96 Z1229 96),Z5211,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5784,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2786,Z6710,Z2786,Z2786⟩,⟨Z3595,(R Z7438 u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z3849,Z7545,(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1523 32),Z5378,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),(R Z6022 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3032,(R Z6866 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z724,Z4850,(R (R Z7703 u89 89) u99 99),Z724⟩,⟨(R (R Z1733 u33 33) u50 50),Z5530,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6342,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3179,Z7009,Z3179,Z3179⟩⟩,⟨⟨Z1095,Z5097,(R Z7790 u99 99),Z1095⟩,⟨Z1951,Z5689,Z1951,Z1951⟩,⟨Z2646,Z6568,Z2646,Z2646⟩,⟨Z3437,(R (R Z7140 u71 71) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u9 Z1273 9),Z5250,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u9 Z2090 9),Z5813,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2879,(R (R Z6741 u68 68) u71 71),Z2879,Z2879⟩,⟨Z3644,(R Z7456 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z3875,(R (R Z7582 u83 83) u89 89),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u96 Z1561 96),Z5402,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z6092,Z2313,Z2313⟩,⟨Z3061,(R Z6899 u71 71),Z3061,Z3061⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4888,(R Z7722 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5557,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6396,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3234,Z7035,Z3234,Z3234⟩⟩,⟨⟨Z1140,Z5143,Z7816,Z1140⟩,⟨Z1971,Z5733,Z1971,Z1971⟩,⟨Z2675,Z6606,Z2675,Z2675⟩,⟨Z3491,(R Z7162 u71 71),Z3491,Z3491⟩⟩,⟨⟨Z1360,Z5284,Z1360,Z1360⟩,⟨Z2141,Z5842,Z2141,Z2141⟩,⟨(R u49 Z2913 49),(R Z6791 u68 68),(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3704,Z7476,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3769,(R (R Z7513 u89 89) u99 99),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1444 96),Z5308,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2180 74),Z5872,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2971 u50 50),(R (R Z6829 u68 68) u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z622,Z4760,(R Z7606 u83 83),Z622⟩,⟨Z1624,Z5455,Z1624,Z1624⟩,⟨Z2341,(R Z6168 u71 71),Z2341,Z2341⟩,⟨Z3115,(R Z6963 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z941,Z5020,Z7748,Z941⟩,⟨(R Z1870 u68 68),Z5586,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2482 112),(R Z6448 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3326,(R Z7094 u71 71),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z5187,(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),Z5765,(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,⟨Z2768,Z6656,Z2768,Z2768⟩,⟨Z3559,(R (R Z7414 u83 83) u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3824,(R Z7531 u99 99),(R (R Z323 u3 3) u5 5)⟩,⟨Z1489,Z5353,Z1489,Z1489⟩,⟨(R u75 Z2234 75),(R (R Z5994 u68 68) u99 99),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3006,(R (R Z6850 u68 68) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4802,(R Z7689 u89 89),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z5492,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6321,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3152,Z6993,Z3152,Z3152⟩⟩,⟨⟨Z1030,Z5070,(R Z7774 u99 99),Z1030⟩,⟨Z1925,Z5651,Z1925,Z1925⟩,⟨(R u113 Z2552 113),(R Z6532 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3384,(R (R Z7123 u71 71) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u96 Z1242 96),Z5222,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5788,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2807 55),(R (R Z6718 u68 68) u83 83),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3616,(R Z7443 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z3856,Z7550,(R Z405 u68 68)⟩,⟨(R u32 Z1533 32),Z5386,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),(R Z6030 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3041,(R Z6875 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R Z746 u11 11),Z4857,(R Z7707 u89 89),(R Z746 u11 11)⟩,⟨Z1749,Z5534,Z1749,Z1749⟩,⟨(R u48 Z2408 48),(R Z6360 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3189,Z7014,Z3189,Z3189⟩⟩,⟨⟨(R u21 Z1101 21),Z5108,Z7797,(R u21 Z1101 21)⟩,⟨Z1956,Z5704,Z1956,Z1956⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6574 u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3454,(R Z7146 u71 71),Z3454,Z3454⟩⟩,⟨⟨Z1316,Z5258,Z1316,Z1316⟩,⟨(R u9 Z2099 9),Z5819,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2891 u119 119),(R (R Z6746 u68 68) u71 71),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3651,Z7461,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),Z3879,(R (R Z7587 u83 83) u89 89),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u32 Z1575 32),Z5407,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,(R (R Z6118 u71 71) u83 83),Z2318,Z2318⟩,⟨Z3075,(R Z6935 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4900,(R Z7730 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1820,Z5561,Z1820,Z1820⟩,⟨(R u48 Z2457 48),(R (R Z6408 u83 83) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R Z3258 u119 119),(R Z7072 u71 71),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z1144 u85 85),Z5156,Z7822,(R Z1144 u85 85)⟩,⟨Z1975,Z5741,Z1975,Z1975⟩,⟨Z2679,Z6624,Z2679,Z2679⟩,⟨Z3498,(R Z7170 u71 71),Z3498,Z3498⟩⟩,⟨⟨Z1375,Z5290,Z1375,Z1375⟩,⟨(R Z2158 u10 10),Z5851,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2930 113),(R Z6796 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3713,Z7481,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3741,(R (R Z7490 u83 83) u89 89),Z161⟩,⟨(R u32 Z1414 32),Z5296,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2166 74),Z5859,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2950,(R Z6801 u68 68),Z2950,Z2950⟩⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z3885,(R Z7592 u83 83),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u32 Z1580 32),Z5414,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2330,(R (R Z6136 u71 71) u99 99),Z2330,Z2330⟩,⟨Z3092,(R Z6946 u83 83),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4923,(R Z7735 u99 99),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5570,Z1828,Z1828⟩,⟨(R u48 Z2471 48),(R Z6418 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7081 u71 71),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1149 21),Z5168,Z7832,(R u21 Z1149 21)⟩,⟨Z1988,Z5746,Z1988,Z1988⟩,⟨(R (R Z2731 u85 85) u119 119),Z6634,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3510,Z7401,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3794,(R Z7519 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1456 96),Z5317,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2192,Z5930,Z2192,Z2192⟩,⟨Z2991,(R (R Z6834 u68 68) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z631 9),Z4766,(R Z7612 u83 83),(R u9 Z631 9)⟩,⟨(R u32 Z1634 32),Z5464,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2346,(R Z6300 u83 83),Z2346,Z2346⟩,⟨(R Z3126 u53 53),(R Z6970 u83 83),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z989,Z5053,Z7756,Z989⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5624,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z6502 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3337,(R (R Z7100 u71 71) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1209 32),Z5194,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z5773,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2779,Z6680,Z2779,Z2779⟩,⟨Z3572,(R Z7420 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z357,Z3829,(R Z7537 u99 99),Z357⟩,⟨(R Z1515 u89 89),Z5368,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6004 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3018,(R Z6857 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z694 u10 10),Z4812,(R Z7695 u89 89),(R Z694 u10 10)⟩,⟨(R u96 Z1654 96),Z5520,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6328,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3157,(R Z7001 u99 99),Z3157,Z3157⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5080,(R Z7780 u99 99),(R (R Z1040 u68 68) u83 83)⟩,⟨Z1932,Z5671,Z1932,Z1932⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3394,(R Z7130 u71 71),Z3394,Z3394⟩⟩,⟨⟨(R u9 Z1257 9),Z5231,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2074 112),Z5801,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,(R Z6730 u68 68),Z2840,Z2840⟩,⟨Z3632,Z7448,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3863,Z7564,(R u74 Z498 74)⟩,⟨(R u96 Z1548 96),Z5393,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),(R Z6058 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3047,(R (R Z6890 u71 71) u89 89),Z3047,Z3047⟩⟩,⟨⟨(R u75 Z763 75),Z4867,(R Z7713 u89 89),(R u75 Z763 75)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5541,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),(R Z6368 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3208,Z7020,Z3208,Z3208⟩⟩,⟨⟨Z1114,Z5128,Z7803,Z1114⟩,⟨Z1962,Z5713,Z1962,Z1962⟩,⟨Z2663,(R Z6582 u99 99),Z2663,Z2663⟩,⟨Z3462,(R Z7152 u71 71),Z3462,Z3462⟩⟩,⟨⟨(R Z1333 u10 10),Z5267,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2121,Z5831,Z2121,Z2121⟩,⟨(R u49 Z2901 49),(R Z6783 u68 68),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3663,Z7467,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3760,(R Z7494 u83 83),Z261⟩,⟨(R u32 Z1424 32),Z5301,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2170,Z5864,Z2170,Z2170⟩,⟨Z2958,(R (R Z6808 u68 68) u83 83),Z2958,Z2958⟩⟩,⟨⟨(R Z590 u11 11),Z4751,(R (R Z7598 u83 83) u99 99),(R Z590 u11 11)⟩,⟨(R u96 Z1600 96),Z5427,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,(R Z6144 u71 71),Z2334,Z2334⟩,⟨Z3104,Z6953,Z3104,Z3104⟩⟩,⟨⟨Z922,Z4948,(R Z7740 u99 99),Z922⟩,⟨Z1856,Z5576,Z1856,Z1856⟩,⟨(R u112 Z2475 112),(R Z6423 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7086 u71 71) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5177,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1994 55),Z5750,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2750,Z6642,Z2750,Z2750⟩,⟨Z3521,Z7405,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3810,Z7523,(R Z299 u66 66)⟩,⟨(R u21 Z1471 21),Z5332,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2212 u11 11),(R (R Z5958 u68 68) u71 71),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2995,(R Z6841 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z648,Z4774,(R Z7617 u83 83),Z648⟩,⟨(R u32 Z1642 32),Z5473,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6308 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3133,(R Z6985 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z995,Z5061,Z7766,Z995⟩,⟨Z1911,Z5637,Z1911,Z1911⟩,⟨(R u113 Z2511 113),(R Z6510 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7105 u71 71) u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u32 Z1218 32),Z5203,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z5778,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2783,Z6704,Z2783,Z2783⟩,⟨Z3591,(R (R Z7435 u89 89) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z377,Z3842,Z7541,Z377⟩,⟨(R u32 Z1520 32),Z5374,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),(R Z6012 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3025 u51 51),(R Z6862 u68 68),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z706,Z4827,(R (R Z7699 u89 89) u99 99),Z706⟩,⟨(R u96 Z1658 96),Z5526,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6332,Z2401,Z2401⟩,⟨Z3167,(R Z7006 u99 99),Z3167,Z3167⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5087,(R Z7785 u99 99),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1945,Z5684,Z1945,Z1945⟩,⟨(R (R (R Z2626 u83 83) u99 99) u119 119),Z6552,(R (R (R Z2626 u83 83) u99 99) u119 119),(R (R (R Z2626 u83 83) u99 99) u119 119)⟩,⟨Z3432,(R Z7136 u71 71),Z3432,Z3432⟩⟩,⟨⟨(R u9 Z1264 9),Z5236,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2084,Z5810,Z2084,Z2084⟩,⟨Z2853,(R (R (R Z6737 u68 68) u71 71) u89 89),Z2853,Z2853⟩,⟨Z3639,(R Z7453 u99 99),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3870,(R (R (R Z7579 u83 83) u89 89) u99 99),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z5397,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2307,Z6074,Z2307,Z2307⟩,⟨Z3051,(R Z6894 u71 71),Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4882,(R Z7718 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5549,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z6380,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3224,Z7029,Z3224,Z3224⟩⟩,⟨⟨Z1137,Z5137,Z7810,Z1137⟩,⟨Z1968,Z5724,Z1968,Z1968⟩,⟨Z2672,(R Z6596 u99 99),Z2672,Z2672⟩,⟨Z3467,(R Z7157 u71 71),Z3467,Z3467⟩⟩,⟨⟨(R u74 Z1352 74),Z5273,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5836,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u49 Z2908 49),(R Z6787 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3672,Z7472,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3764,(R Z7499 u83 83),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),Z5305,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),Z5869,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2967 u50 50),(R (R Z6813 u68 68) u83 83),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z618,Z4757,(R (R Z7603 u83 83) u99 99),Z618⟩,⟨(R u96 Z1605 96),Z5439,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,(R Z6152 u71 71),Z2338,Z2338⟩,⟨Z3109,(R (R Z6960 u83 83) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5007,Z7745,(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1867 u68 68) u99 99),Z5582,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u112 Z2479 112),(R Z6438 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3318,(R Z7090 u71 71),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5184,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R (R Z2025 u71 71) u99 99),Z5759,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6648,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3531,Z7410,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z320,Z3820,Z7528,Z320⟩,⟨(R u21 Z1483 21),Z5337,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2227,(R (R Z5986 u68 68) u89 89),Z2227,Z2227⟩,⟨Z2999,(R Z6846 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4789,(R Z7631 u83 83),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5486,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6316 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3147,(R Z6990 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z1014,Z5067,(R Z7770 u99 99),Z1014⟩,⟨(R (R Z1922 u69 69) u97 97),Z5647,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2549 113),(R Z6524 u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R (R Z7120 u71 71) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u96 Z1232 96),Z5213,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z5785,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 Z2795 55),Z6712,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3613,(R Z7439 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z3852,Z7546,(R (R Z401 u68 68) u71 71)⟩,⟨(R u32 Z1530 32),Z5379,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),(R Z6024 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3033,(R Z6868 u68 68),Z3033,Z3033⟩⟩,⟨⟨Z738,Z4852,(R (R Z7704 u89 89) u99 99),Z738⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5531,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6346,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3181,Z7010,Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1096 21),Z5100,(R Z7794 u99 99),(R u21 Z1096 21)⟩,⟨Z1953,Z5691,Z1953,Z1953⟩,⟨Z2647,(R Z6570 u99 99),Z2647,Z2647⟩,⟨Z3439,(R (R Z7142 u71 71) u99 99),Z3439,Z3439⟩⟩,⟨⟨(R Z1276 u17 17),Z5253,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u9 Z2093 9),Z5814,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2882,(R (R Z6742 u68 68) u71 71),Z2882,Z2882⟩,⟨Z3645,(R Z7458 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u75 Z544 75),Z3876,(R (R Z7583 u83 83) u89 89),(R u75 Z544 75)⟩,⟨Z1572,Z5403,Z1572,Z1572⟩,⟨Z2314,Z6100,Z2314,Z2314⟩,⟨Z3067,(R Z6900 u71 71),Z3067,Z3067⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4894,(R Z7724 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5558,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6398,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3249,(R Z7068 u71 71),Z3249,Z3249⟩⟩,⟨⟨Z1141,Z5146,Z7817,Z1141⟩,⟨Z1972,Z5734,Z1972,Z1972⟩,⟨Z2676,Z6608,Z2676,Z2676⟩,⟨Z3493,(R Z7164 u71 71),Z3493,Z3493⟩⟩,⟨⟨Z1362,Z5286,Z1362,Z1362⟩,⟨Z2144,Z5846,Z2144,Z2144⟩,⟨(R u113 Z2921 113),(R Z6792 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3708,Z7477,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z287,Z3771,(R Z7514 u89 89),Z287⟩,⟨(R u96 Z1446 96),Z5309,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2182 74),Z5879,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2984,(R (R (R Z6830 u68 68) u89 89) u99 99),Z2984,Z2984⟩⟩,⟨⟨(R u9 Z624 9),Z4761,(R Z7607 u83 83),(R u9 Z624 9)⟩,⟨(R u32 Z1627 32),Z5456,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2342,Z6294,Z2342,Z2342⟩,⟨Z3117,(R Z6964 u83 83),Z3117,Z3117⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5028,Z7749,(R (R Z958 u17 17) u51 51)⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R Z6494 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3328,(R (R (R Z7096 u71 71) u83 83) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5188,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R (R (R Z2029 u71 71) u99 99) u119 119),Z5766,(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R (R Z2029 u71 71) u99 99) u119 119)⟩,⟨Z2770,Z6662,Z2770,Z2770⟩,⟨Z3561,(R Z7415 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3825,(R Z7532 u99 99),(R (R Z326 u3 3) u5 5)⟩,⟨Z1502,Z5356,Z1502,Z1502⟩,⟨(R Z2236 u99 99),(R (R Z5996 u68 68) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3009,(R (R Z6851 u68 68) u99 99),Z3009,Z3009⟩⟩,⟨⟨Z671,Z4803,(R Z7690 u89 89),Z671⟩,⟨(R u96 Z1650 96),Z5503,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6322,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3153,Z6994,Z3153,Z3153⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5071,(R Z7775 u99 99),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1927,Z5653,Z1927,Z1927⟩,⟨(R u113 Z2553 113),(R Z6534 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,(R (R Z7125 u71 71) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u96 Z1244 96),Z5224,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5792,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z6720 u68 68) u89 89),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3617,(R Z7444 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z3859,Z7551,(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1534 32),Z5388,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z6042,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3042,(R Z6882 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R Z747 u11 11),Z4858,(R Z7709 u89 89),(R Z747 u11 11)⟩,⟨Z1750,Z5537,Z1750,Z1750⟩,⟨(R u48 Z2409 48),Z6362,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3190,Z7015,Z3190,Z3190⟩⟩,⟨⟨(R u21 Z1102 21),Z5109,Z7798,(R u21 Z1102 21)⟩,⟨Z1957,Z5706,Z1957,Z1957⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6575 u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3455,(R Z7147 u71 71),Z3455,Z3455⟩⟩,⟨⟨Z1325,Z5259,Z1325,Z1325⟩,⟨(R u9 Z2102 9),Z5824,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2892,(R (R Z6747 u68 68) u71 71),Z2892,Z2892⟩,⟨Z3656,Z7462,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u75 Z548 75),Z3880,(R (R Z7588 u83 83) u99 99),(R u75 Z548 75)⟩,⟨(R u32 Z1576 32),Z5409,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,(R (R Z6120 u71 71) u83 83),Z2319,Z2319⟩,⟨Z3077,(R Z6937 u99 99),Z3077,Z3077⟩⟩,⟨⟨Z883,Z4902,(R Z7731 u89 89),Z883⟩,⟨Z1821,Z5562,Z1821,Z1821⟩,⟨(R u48 Z2458 48),(R Z6410 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3260,(R (R Z7073 u71 71) u99 99),Z3260,Z3260⟩⟩,⟨⟨(R Z1145 u85 85),Z5160,Z7824,(R Z1145 u85 85)⟩,⟨Z1976,Z5742,Z1976,Z1976⟩,⟨Z2680,Z6628,Z2680,Z2680⟩,⟨Z3500,(R Z7171 u71 71),Z3500,Z3500⟩⟩,⟨⟨Z1378,Z5291,Z1378,Z1378⟩,⟨(R Z2159 u10 10),Z5852,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2933 113),(R (R Z6797 u68 68) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3715,Z7482,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36839 ok36839)
