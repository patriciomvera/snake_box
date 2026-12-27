import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s12889 : Store4 := (node (node (node (node (node (lf 57349) (lf 1531963) (lf 1040463) (lf 8707538820807587446798)) (node (lf 81604190059559036492267526) (lf 1753288) (lf 3416479) (lf 9224317875248083648534)) (node (lf 122058542669966) (lf 133605092909203) (lf 3318163) (lf 122058542669966)) (node (lf 11879702697) (lf 1810525) (lf 5239505895649074839560) (lf 11879702697))) (node (node (lf 13221568645) (lf 8389107741) (lf 68727329169461) (lf 137448483930126)) (node (lf 44531361898505) (lf 1053955576194228362) (lf 3391773) (lf 107764085456946)) (node (lf 1026919682362613892) (lf 134704738771155) (lf 3244411) (lf 1026919682362613892)) (node (lf 102816619585683) (lf 16980353181) (lf 137448081276936) (lf 102816619585683))) (node (node (lf 110512261243017) (lf 12819325111) (lf 136905573990584) (lf 111062620389426)) (node (lf 10256777044239291965446) (lf 130306960629963) (lf 3424565) (lf 129755928952906)) (node (lf 12550791307) (lf 1761491) (lf 6641539518842936737816) (lf 12550791307)) (node (lf 134702859460787) (lf 1810641) (lf 7453124193896525578252) (lf 134702859460787))) (node (node (lf 1171595) (lf 104466222612656) (lf 1139548161054572732) (lf 1933420)) (node (lf 6107389983) (lf 14027448525) (lf 3260747) (lf 6107389983)) (node (lf 11611185293) (lf 1794139) (lf 6862963500321660567580) (lf 11611185293)) (node (lf 1499315) (lf 1941739) (lf 7748515293456293724172) (lf 1499315)))) (node (node (node (lf 1204357) (lf 12819325107) (lf 2007283) (lf 7231925395697705566222)) (node (lf 96216999387275) (lf 14027399365) (lf 3547567) (lf 7231925407792333471780)) (node (lf 1315079681179164676) (lf 1089988771796639890) (lf 3514795) (lf 1315079681179164676)) (node (lf 11879686289) (lf 8389369933) (lf 5534662808028219293704) (lf 11879686289))) (node (node (lf 882795696314450053) (lf 16980091067) (lf 139104933028021) (lf 111060741341206)) (node (lf 792713258540826760) (lf 59928551710789) (lf 3522845) (lf 9224281861844227407922)) (node (lf 1425576) (lf 990910679573217476) (lf 3441021) (lf 1425576)) (node (lf 1089971177462849682) (lf 14967070927) (lf 9002686722688942260232) (lf 1089971177462849682))) (node (node (lf 900812294652502148) (lf 12819292335) (lf 1702428837122097210) (lf 134152364916786)) (node (lf 963857191877664914) (lf 130305886822541) (lf 3506497) (lf 9224435001823744327762)) (node (lf 128654538801290) (lf 1777753) (lf 7526983234382605828120) (lf 128654538801290)) (node (lf 846777897163571364) (lf 1990885) (lf 107761535320076) (lf 846777897163571364))) (node (node (lf 24740957921293) (lf 1459212463588810756) (lf 1720444884831944766) (lf 7748371183765775745046)) (node (lf 1270064576834289674) (lf 14027432137) (lf 3457357) (lf 1270064576834289674)) (node (lf 15906218125) (lf 8255135819) (lf 6420223629252828135454) (lf 15906218125)) (node (lf 1515577) (lf 1941613) (lf 9224317869750525509644) (lf 1515577)))) (node (node (node (lf 872488965) (lf 1126004373065261234) (lf 2056435) (lf 7453367389375915655182)) (node (lf 113811198828687) (lf 972891882211803272) (lf 3211535) (lf 107763145932836)) (node (lf 125905692598437) (lf 48933972369477) (lf 3285391) (lf 125905692598437)) (node (lf 1466419) (lf 14832853197) (lf 78074452492296) (lf 1466419))) (node (node (lf 1122313) (lf 12684992669) (lf 9298262528114529304756) (lf 134150485868566)) (node (lf 12013723795) (lf 100344237589254090412032012) (lf 3440941) (lf 7748542345840383574084)) (node (lf 11879653541) (lf 1098999269854716100) (lf 7822122127965194256400) (lf 11879653541)) (node (lf 31339638579237) (lf 14967038111) (lf 97865662087176) (lf 31339638579237))) (node (node (lf 106507) (lf 17114325167) (lf 9298289549712696230074) (lf 134153572876356)) (node (lf 101165338640520) (lf 1695823) (lf 3227973) (lf 101165338640520)) (node (lf 59926672416805) (lf 14564384981) (lf 9150296712871999160344) (lf 59926672416805)) (node (lf 1098981675520925860) (lf 15906676933) (lf 129751768203276) (lf 1098981675520925860))) (node (node (lf 81000834017446539126980612) (lf 125908377215173) (lf 3219847) (lf 97866601611286)) (node (lf 14765490333) (lf 14027399313) (lf 3227987) (lf 14765490333)) (node (lf 1433647) (lf 138003676356819) (lf 7379454321087469649950) (lf 1433647)) (node (lf 12416639145) (lf 1639378441600868396) (lf 111060204470286) (lf 12416639145)))) (node (node (node (lf 4630618117) (lf 4094074909) (lf 16846315699) (lf 111060204470286)) (node (lf 927837191354310794) (lf 1486237360156401674) (lf 3195163) (lf 115459727441956)) (node (lf 125905692565637) (lf 12544308438262711230546) (lf 3408249) (lf 125905692565637)) (node (lf 168229171806259) (lf 16980353237) (lf 111059801817096) (lf 168229171806259))) (node (node (lf 92918464454789) (lf 4228341815) (lf 139654621479094) (lf 129753378816036)) (node (lf 1237015) (lf 114912724082829) (lf 3277107) (lf 9224317900536851087428)) (node (lf 12416524425) (lf 1777879) (lf 7600761203478323494936) (lf 12416524425)) (node (lf 11363716799950966136868) (lf 1827037) (lf 129751499767816) (lf 11363716799950966136868))) (node (node (lf 614411) (lf 1564849) (lf 14020088509751603462204) (lf 129755928952906)) (node (lf 118759605084296) (lf 13893197967) (lf 3457353) (lf 118759605084296)) (node (lf 11879686309) (lf 16711885013) (lf 8043564126041450856472) (lf 11879686309)) (node (lf 12416639127) (lf 15369543845) (lf 7748371178268217606156) (lf 12416639127))) (node (node (lf 7527046286980775231620) (lf 1026937276696404100) (lf 3293443) (lf 7748515298953851863062)) (node (lf 6375596047) (lf 185823237144659) (lf 3391829) (lf 6375596047)) (node (lf 1433743) (lf 1126021967399051474) (lf 9298140884738121613342) (lf 1433743)) (node (lf 12416622745) (lf 9298240007368016167084) (lf 6567716508253387145230) (lf 12416622745))))) (node (node (node (node (lf 90117) (lf 8254873651) (lf 16175169712) (lf 6567779558648170446862)) (node (lf 81605370651179753903570950) (lf 1753294) (lf 3449251) (lf 129752439291926)) (node (lf 999903581552427150) (lf 133605361344659) (lf 3375457) (lf 999903581552427150)) (node (lf 11879702673) (lf 6241820749) (lf 76974940848136) (lf 11879702673))) (node (node (lf 11074117765) (lf 12685107381) (lf 1675407238955171892) (lf 9224434964440348983310)) (node (lf 79724190736521) (lf 1053962173263995018) (lf 3440925) (lf 9224254840246463135794)) (node (lf 1026919682631049348) (lf 121510330785989) (lf 3277179) (lf 1026919682631049348)) (node (lf 133602945163411) (lf 6376087639) (lf 6567716504954852261896) (lf 133602945163411))) (node (node (lf 756688309946753156) (lf 12819325103) (lf 2056315) (lf 115460666966066)) (node (lf 118209782161559) (lf 121509793849485) (lf 3506487) (lf 137452510462026)) (node (lf 15772115119) (lf 14430134423) (lf 6715326495137909162008) (lf 15772115119)) (node (lf 134702322573477) (lf 1777873) (lf 78074720927756) (lf 134702322573477))) (node (node (lf 13624270987) (lf 1613893) (lf 1139548160517701820) (lf 1998964)) (node (lf 1270046982769180682) (lf 14027448521) (lf 3293515) (lf 1270046982769180682)) (node (lf 15906218149) (lf 67626072694859) (lf 8043555121041219354652) (lf 15906218149)) (node (lf 12819292311) (lf 16846250187) (lf 107761535320076) (lf 12819292311)))) (node (node (node (lf 1204363) (lf 138001528610995) (lf 16846332147) (lf 7748434229762512535566)) (node (lf 113809185431691) (lf 14564270277) (lf 3383707) (lf 7748434241857140441124)) (node (lf 1315079681447600132) (lf 1089990970819895442) (lf 3539297) (lf 1315079681447600132)) (node (lf 16174686381) (lf 6241755165) (lf 6567680476157833232392) (lf 16174686381))) (node (node (lf 1006706695) (lf 12685058221) (lf 136905641074869) (lf 115458787917846)) (node (lf 936845489248256140) (lf 42336231399437) (lf 3178789) (lf 115460666966066)) (node (lf 1491112) (lf 1098999269854716114) (lf 3473789) (lf 1491112)) (node (lf 1089973376486105234) (lf 14967070879) (lf 6567779555349635563528) (lf 1089973376486105234))) (node (node (lf 900812294652559497) (lf 12819292319) (lf 1702429936633724986) (lf 111063828348996)) (node (lf 963870386017198226) (lf 8707800064226900869260) (lf 3522881) (lf 137454792163436)) (node (lf 128655344107658) (lf 5973401685) (lf 7822131139562495524888) (lf 128655344107658)) (node (lf 1098981675520925874) (lf 1990891) (lf 111060070252556) (lf 1098981675520925874))) (node (node (lf 42334217707533) (lf 1459212463857246212) (lf 140204511576254) (lf 90170020102166)) (node (lf 1286173) (lf 16174948557) (lf 3490125) (lf 1286173)) (node (lf 130304007577765) (lf 121510733439179) (lf 6641584558137745408030) (lf 130304007577765)) (node (lf 3825655861) (lf 68727060930605) (lf 129751768203276) (lf 3825655861)))) (node (node (node (lf 2483101701) (lf 1548349) (lf 1990867) (lf 7748515294555805351950)) (node (lf 783713206245908618) (lf 1663051) (lf 3244303) (lf 7748542328248197529636)) (node (lf 125906229469349) (lf 51132995625029) (lf 3482023) (lf 125906229469349)) (node (lf 32439284441139) (lf 16980353243) (lf 82472499068936) (lf 32439284441139))) (node (node (lf 13745036271621) (lf 16980091053) (lf 139654621708502) (lf 97867541135396)) (node (lf 14161207443) (lf 100344827939109294114897932) (lf 3457325) (lf 111063828348996)) (node (lf 12416524453) (lf 1761367) (lf 7822338300747308433424) (lf 12416524453)) (node (lf 33538661834789) (lf 17114587343) (lf 107761266884616) (lf 33538661834789))) (node (node (lf 5033271307) (lf 1441185969646010416) (lf 2072701) (lf 137452107808836)) (node (lf 118757524684936) (lf 5302214671) (lf 3260741) (lf 118757524684936)) (node (lf 59926403915789) (lf 14564384969) (lf 9297870665461944008728) (lf 59926403915789)) (node (lf 1499191) (lf 15906676901) (lf 137448349712396) (lf 1499191))) (node (node (lf 6346382602072256233604) (lf 1026937276964864197) (lf 3227907) (lf 8707664925995200561174)) (node (lf 1302559) (lf 1728595) (lf 3277139) (lf 1302559)) (node (lf 1450159) (lf 138003676356811) (lf 6862963501421172195358) (lf 1450159)) (node (lf 12416639129) (lf 1639371844329504812) (lf 115458251046926) (lf 12416639129)))) (node (node (node (lf 4630814725) (lf 8389107765) (lf 16309182643) (lf 115458251046926)) (node (lf 1187857) (lf 1486237360290619402) (lf 3244315) (lf 9224317882944665042980)) (node (lf 810742502202318980) (lf 12544308438262509879364) (lf 3449251) (lf 810742502202318980)) (node (lf 100617462112403) (lf 14832803997) (lf 115457848393736) (lf 100617462112403))) (node (node (lf 110510650499205) (lf 4228309039) (lf 139654218825910) (lf 134151425392676)) (node (lf 30238650327047) (lf 121509793849541) (lf 3309875) (lf 137452107808836)) (node (lf 828759099802157192) (lf 14564384919) (lf 6198817661073102192664) (lf 828759099802157192)) (node (lf 101716973740197) (lf 1827033) (lf 134149546344456) (lf 101716973740197))) (node (node (lf 9597722763) (lf 1548473) (lf 139105067245789) (lf 134153975529546)) (node (lf 3959676957) (lf 14966972559) (lf 3162443) (lf 3959676957)) (node (lf 11879686285) (lf 14564368537) (lf 7600896311467144855576) (lf 11879686285)) (node (lf 1515703) (lf 1099008066820014244) (lf 7453286323483111211020) (lf 1515703))) (node (node (lf 7527046286980976582788) (lf 1026937276964839556) (lf 3318163) (lf 107762206408726)) (node (lf 104464276177038) (lf 185823505580115) (lf 3424597) (lf 104464276177038)) (node (lf 12819226767) (lf 1126021967399051466) (lf 9298239963929923944478) (lf 12819226767)) (node (lf 16711622837) (lf 8855504637150434525356) (lf 7231799294908138962958) (lf 16711622837))))) (node (node (node (node (lf 141837671120900) (lf 12685107379) (lf 16174940336) (lf 7748371179367729233934)) (node (lf 81605370723237347941498886) (lf 1646665) (lf 3482023) (lf 134150485868566)) (node (lf 1351717) (lf 1089990970954121427) (lf 3408225) (lf 1351717)) (node (lf 16174686383) (lf 8389369941) (lf 76974940848136) (lf 16174686383))) (node (node (lf 13221601413) (lf 12685107373) (lf 139104664576213) (lf 97866601611286)) (node (lf 114908697059465) (lf 1053962173398212746) (lf 3473693) (lf 7748542335944778924082)) (node (lf 12282355881) (lf 134705007206611) (lf 3309947) (lf 12282355881)) (node (lf 133603213598867) (lf 8523604055) (lf 82472499068936) (lf 133603213598867))) (node (node (lf 900803498022609028) (lf 12819325087) (lf 68727731871803) (lf 1458226)) (node (lf 118209782210711) (lf 130305886871693) (lf 3350935) (lf 129756465823826)) (node (lf 102266259734666) (lf 1827031) (lf 6862900447727854010392) (lf 102266259734666)) (node (lf 134702591025317) (lf 122060556402896) (lf 90169349013516) (lf 134702591025317))) (node (node (lf 1663115) (lf 1459212463857270853) (lf 1139544861982818492) (lf 2048122)) (node (lf 1270064574955225098) (lf 16174948559) (lf 3342667) (lf 1270064574955225098)) (node (lf 12684992653) (lf 6107586635) (lf 7822338307344378200092) (lf 12684992653)) (node (lf 1564855) (lf 2056427) (lf 9224254819355742208012) (lf 1564855)))) (node (node (node (lf 9799024772) (lf 16845889723) (lf 16443662547) (lf 97866064740366)) (node (lf 113811198713999) (lf 13490495625) (lf 3178765) (lf 97867541135396)) (node (lf 99517413531813) (lf 1089990970954113170) (lf 3178861) (lf 99517413531813)) (node (lf 11879653521) (lf 8389369885) (lf 7231763262812585050120) (lf 11879653521))) (node (node (lf 1543577607) (lf 12685058205) (lf 139104664461525) (lf 1228822)) (node (lf 936845489248256136) (lf 59928551710733) (lf 3309861) (lf 9224317890641246437426)) (node (lf 1491118) (lf 1098997070630109380) (lf 3506557) (lf 1491118)) (node (lf 1089973376620322962) (lf 14967038159) (lf 7748371176069194350600) (lf 1089973376620322962))) (node (node (lf 1138699) (lf 17114325175) (lf 9372081034555501002938) (lf 115461874925636)) (node (lf 963870386419859607) (lf 8707854109071898132620) (lf 3547567) (lf 137455329034356)) (node (lf 128655344124042) (lf 8120901717) (lf 8043492068447412797464) (lf 128655344124042)) (node (lf 1098979476296319140) (lf 16242262244) (lf 115458116829196) (lf 1098979476296319140))) (node (node (lf 42334217805837) (lf 117111747322053) (lf 3162371) (lf 7231925400095752077334)) (node (lf 1279072875734867980) (lf 14027432081) (lf 3162451) (lf 1279072875734867980)) (node (lf 130304812884133) (lf 138003542139091) (lf 6715371534432717832222) (lf 130304812884133)) (node (lf 8120639541) (lf 62129722466349) (lf 90169483231246) (lf 8120639541)))) (node (node (node (lf 4630585349) (lf 4094124085) (lf 1990835) (lf 107761669537806)) (node (lf 927828394321764490) (lf 1486237360290627659) (lf 3211543) (lf 111061680865316)) (node (lf 125905424130181) (lf 64327135158341) (lf 3309941) (lf 125905424130181)) (node (lf 168228903354419) (lf 14832853149) (lf 97865662087176) (lf 168228903354419))) (node (node (lf 22541129293829) (lf 16980091037) (lf 139654621708470) (lf 107763145932836)) (node (lf 14161436819) (lf 114912724082885) (lf 3506477) (lf 9224281871739832057924)) (node (lf 11342749833) (lf 14564384979) (lf 5829873772398985314328) (lf 11342749833)) (node (lf 64324987412517) (lf 14966972575) (lf 115457848393736) (lf 64324987412517))) (node (node (lf 122891) (lf 1564861) (lf 68727732084845) (lf 115462277578826)) (node (lf 118759605084310) (lf 14027448523) (lf 3293509) (lf 118759605084310)) (node (lf 11068316686594672459788) (lf 14564384921) (lf 9371657641756916432920) (lf 11068316686594672459788)) (node (lf 1396149973103861782) (lf 16443547845) (lf 7231799293808627335180) (lf 1396149973103861782))) (node (node (lf 7526974222789667537028) (lf 954875284611965060) (lf 3260675) (lf 9002812831175090257942)) (node (lf 2080563215) (lf 50033618231379) (lf 3293523) (lf 2080563215)) (node (lf 11879702671) (lf 138003407855819) (lf 8043555122140730982430) (lf 11879702671)) (node (lf 16711622839) (lf 1639378441399271468) (lf 1163278) (lf 16711622839)))) (node (node (node (lf 9463472261) (lf 4094009373) (lf 2007157) (lf 129751902421006)) (node (lf 9346855575561) (lf 129207314800843) (lf 3277083) (lf 137449960325156)) (node (lf 1026919682631073957) (lf 12544308438262711230532) (lf 3187075) (lf 1026919682631073957)) (node (lf 102816485367955) (lf 16980353229) (lf 1114120) (lf 102816485367955))) (node (node (lf 110512261111941) (lf 4228309023) (lf 1693419988130136120) (lf 137449960325156)) (node (lf 10256632915856673923078) (lf 130305886871749) (lf 3326259) (lf 115462277578826)) (node (lf 12550791341) (lf 14967038163) (lf 6346391613663047041048) (lf 12550791341)) (node (lf 134702591025331) (lf 1827025) (lf 137448081276936) (lf 134702591025331))) (node (node (lf 1155211) (lf 1548465) (lf 139105067245757) (lf 137452510462026)) (node (lf 6107160605) (lf 999913480378728590) (lf 3195211) (lf 6107160605)) (node (lf 15906250925) (lf 16711885001) (lf 8043708241229526974488) (lf 15906250925)) (node (lf 12819292339) (lf 16846266603) (lf 97865930522636) (lf 12819292339))) (node (node (lf 1171471) (lf 14430101705) (lf 3326211) (lf 111060741341206)) (node (lf 122056462221454) (lf 185823505596499) (lf 3473749) (lf 122056462221454)) (node (lf 12819226767) (lf 1126020867820241098) (lf 9372080983420424912926) (lf 12819226767)) (node (lf 12416524441) (lf 9298226494919463764140) (lf 7453160223793056235534) (lf 12416524441))))) (node (node (node (node (lf 1138821) (lf 16845873339) (lf 132506990543024) (lf 90169483231246)) (node (lf 81605370723245044522893318) (lf 1477229061658451976) (lf 3514795) (lf 9224434968838395494422)) (node (lf 1315075283132653572) (lf 981902380739747986) (lf 3490145) (lf 1315075283132653572)) (node (lf 11879686313) (lf 6241820701) (lf 78074452492296) (lf 11879686313))) (node (node (lf 13221798021) (lf 12685107357) (lf 139104933028053) (lf 107762206408726)) (node (lf 97316510998665) (lf 1679437) (lf 3490077) (lf 111062620389426)) (node (lf 12215238824) (lf 134704470319301) (lf 3416479) (lf 12215238824)) (node (lf 1089973376620331187) (lf 14967070935) (lf 8707538817509052563464) (lf 1089973376620331187))) (node (node (lf 900812294115631236) (lf 17114325179) (lf 1702429936701104218) (lf 129754318340146)) (node (lf 819742003801809042) (lf 121509793800333) (lf 3408193) (lf 137453047332946)) (node (lf 128655344124076) (lf 1761431) (lf 7379409281792660979736) (lf 128655344124076)) (node (lf 134702859460773) (lf 1925349) (lf 97865930522636) (lf 134702859460773))) (node (node (lf 1155085) (lf 1459208065542299652) (lf 2089087) (lf 6567779563046216957974)) (node (lf 1270064576834273290) (lf 14027448465) (lf 3391821) (lf 1270064576834273290)) (node (lf 15906349229) (lf 8255135827) (lf 6346436652957855711262) (lf 15906349229)) (node (lf 1499287) (lf 1925323) (lf 115458116829196) (lf 1499287)))) (node (node (node (lf 1089541) (lf 16845856947) (lf 16443662515) (lf 8707664921597154050062)) (node (lf 113811198697611) (lf 14564270217) (lf 3244301) (lf 9224173767756588924964)) (node (lf 95119098552453) (lf 1744981) (lf 3309933) (lf 95119098552453)) (node (lf 16174686377) (lf 14832853205) (lf 7748272096877392019464) (lf 16174686377))) (node (node (lf 1543626759) (lf 16980091061) (lf 139104664330421) (lf 129752439291926)) (node (lf 936845489248239752) (lf 59928551661581) (lf 3326245) (lf 129754318340146)) (node (lf 1384489) (lf 1098999269653364932) (lf 3359103) (lf 1384489)) (node (lf 1482805) (lf 17114587351) (lf 7231925392399170682888) (lf 1482805))) (node (node (lf 1006739467) (lf 12819226783) (lf 9372081034554964132026) (lf 1605700)) (node (lf 963870386419851410) (lf 8707854107422429315212) (lf 3178821) (lf 963870386419851410)) (node (lf 1417261) (lf 5973385241) (lf 8855148807692109463576) (lf 1417261)) (node (lf 1098981675319574692) (lf 16443613413) (lf 1146892) (lf 1098981675319574692))) (node (node (lf 80999653353768227677749252) (lf 125907840344261) (lf 3195139) (lf 7748434234160559046678)) (node (lf 14765236364) (lf 16174948553) (lf 3195219) (lf 14765236364)) (node (lf 8707709976289488437388) (lf 138003542139083) (lf 6862945487022662680606) (lf 8707709976289488437388)) (node (lf 12416639157) (lf 68726792233005) (lf 97866064740366) (lf 12416639157)))) (node (node (node (lf 2483134469) (lf 4094124061) (lf 16846315731) (lf 9224254820455253835790)) (node (lf 927837190414786698) (lf 1486230763086635018) (lf 3277079) (lf 9224281854147646013476)) (node (lf 125906229502117) (lf 12544200349672429731908) (lf 3252619) (lf 125906229502117)) (node (lf 168229171789875) (lf 14832804045) (lf 107761266884616) (lf 168229171789875))) (node (node (lf 40133315338245) (lf 1564735) (lf 136355683942582) (lf 1343524)) (node (lf 115460667523219) (lf 130306155323595) (lf 3227955) (lf 115461874925636)) (node (lf 11879653513) (lf 14564384979) (lf 6420169582758764707864) (lf 11879653513)) (node (lf 11363464596172608782372) (lf 1585318752055656528) (lf 9224317867551502254088) (lf 11363464596172608782372))) (node (node (lf 5033287691) (lf 1564857) (lf 14020088513050675216444) (lf 1654858)) (node (lf 972878684850667656) (lf 14966972619) (lf 3342661) (lf 972878684850667656)) (node (lf 90673421238059478307602444) (lf 14564368585) (lf 6862972505321892069400) (lf 90673421238059478307602444)) (node (lf 12416639155) (lf 16443547813) (lf 9224047653772882788364) (lf 12416639155))) (node (node (lf 7527046280383705464964) (lf 1026932878649892996) (lf 3285391) (lf 9224173760060007530518)) (node (lf 4228112399) (lf 1522266157846528083) (lf 3342675) (lf 4228112399)) (node (lf 1564847) (lf 999920078253867210) (lf 7379481342685233922078) (lf 1564847)) (node (lf 12416622761) (lf 9298240007368016167116) (lf 129751902421006) (lf 12416622761)))) (node (node (node (lf 11074084997) (lf 8389107757) (lf 66528305913909) (lf 134149948997646)) (node (lf 26939175854089) (lf 981897982156300426) (lf 3326235) (lf 7748515314347014651954)) (node (lf 1026915284316102788) (lf 119311307530437) (lf 3219847) (lf 1026915284316102788)) (node (lf 133602810945683) (lf 14832738461) (lf 134149546344456) (lf 133602810945683))) (node (node (lf 110512261177481) (lf 8523341879) (lf 16712114361) (lf 107764085456946)) (node (lf 10256777031044749778950) (lf 112713566560397) (lf 3391797) (lf 9224317903835385970762)) (node (lf 11745468555) (lf 14967038163) (lf 6420178589958019465240) (lf 11745468555)) (node (lf 103915996995749) (lf 1810649) (lf 7231763265011608305676) (lf 103915996995749))) (node (node (lf 13624254603) (lf 1515697) (lf 1139548161054703804) (lf 1720402)) (node (lf 6107389981) (lf 5436416017) (lf 3244363) (lf 6107389981)) (node (lf 12684992677) (lf 14564270233) (lf 6346391615862070296604) (lf 12684992677)) (node (lf 12282388631) (lf 15906726091) (lf 7453367388276404027404) (lf 12282388631))) (node (node (lf 43433863553039) (lf 1687752) (lf 3350935) (lf 115458787917846)) (node (lf 122058542669974) (lf 118211795902611) (lf 3539285) (lf 122058542669974)) (node (lf 11879702701) (lf 1126021967331868874) (lf 8043618180232095678508) (lf 11879702701)) (node (lf 16711622825) (lf 1040497) (lf 82472901722126) (lf 16711622825))))))
set_option maxRecDepth 524288 in
private def p12889 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c001800101ea01ec03f825704b603ec05e85350a7607dc0f885410a86034c071849908e2125405f80f107020e541cd854d0a960e8c10a40d38472055205ec0b90062034a03fc07b01ea00dc0198035013e028400a8011002600c40dc80d70a6a14ec2a380bd04aa096403f80f107360e7c1d0854b0a92154c09d810d0a7a087c1c182130a9e0bbc20383e902ad01fe05e825501ea00cc0188011002a028404f807b0372035c29a854101e20e041ca839b073e0e842a6854b0a92154c03f842103da111422b85290a56120c24284fb09d20c6c1b282b0842b0d2c17a83b7062e141429384f883db08dc00180010a8a038c12082470932150c2aa847103d6125412980bf09920d2c1d284870a0e0eda03fc383017a08dc06b8031002200540508033006e03d403d81b90172000c00082150a8a038c1238243093215542bb847100fe125405f834b074a0edc28185050916120429784e708d20ac41b48476817b03d401980310026004400a80a1013e00d403d81b901ae14d429d80bd045a03c41cf83a103da15242a9853d043e085a109c38307da055a0f6c1870a3502f6018801300220054050809f006a00cc01b80f500f606e406b85470a7614d4007854103da084c12e8231046a14f42a98217017a15241cf821b0a96108409d812307b20f5c328421b84da18d419883d7024507b60788261073e0e840c385490aa614f410d8216817b0d241ae83570aa2152c0f6841f070a02f210bc38907de055e0ab82b3096a142427541e98a3e125206bc031006601ec0dc80b900fa03ec07e824f04aa0ee41da80f101ad06de34d83650d2d055610a81eb032610a206bc53700fe14e205ec31d09f2120428c843c80f703d405c8033006a027c03e8011002602f4221807b03d2095c12d80fb01ae14ec0fb81f10a82150c10c85590dee08440c881b7098212fc241823b096214fc0aa813d0a79035e12d825703d207e40fe81f3042e15bc2b6856b042208640c881b7098212fc241823b096215a40aa813d0acd01ee05e844301ea02e401b8033006a027c00a8011002600c400780d7037214ec2a3807b0b9217141ec8131058e09841648541021a14f410e8245043a09b42a4838b01da129424284b302ae0fa41f78553085e117a164c23704320d342a5838705910d3610c823704da15241c582c981da128424084c704a607ac0f28542858f057c09181bf0446171c101854482b7145c24d407b806200cc05c80d701ea02f40dc815b00f509162a583870ab9056e0188033006a14ec12c813b01d6026c007851480f700c401980d701d600cc01a853b0886026c00a80130062003c28a863500f6097409d407b84c2061c0c7807b0a7a153c16382c90c72118c1f540bd81ea02e401b8033006a01f400880130062056c05e825701f6091429d81330b89091605c80d2817b056c05c8033006a027c00a8011002600c400780d7048a0d3405e43eb87d6154a1a6c00b0ba60f94106820b82ee053205ec00f0062004c0088015013e00d4019803702b602e406b824504aa03d40dc8547017a14f4232821d0416174c2e281cb083a10642a58387069910662e483d90a7a155c21785490aa60fbc2e883dd07f9082e10585d2817b00cc01880b901ae03d401a80130022056c0dc853b017a04342e240bd806200cc05c80d701ea003c0098011002a00d401b815b013e09140dc8003000215042e9820b0b8e05dc1f2820d0aee05342a2807f00ca037c0c980bd0b95082e10581dd083206b2122c0f5037214ec122853d043a11942e2813104c208bc2a9838d0abb055407686e9096511962e485c507b2048a122c1870b8a057c13041b9817203420adc0eb01ea02e401b8033006a027c04d807d0022004c018800f048a002c039807502b607a412b825b01f6034c29d81f703e215042a182190ab21bdc09e81690a7e08ec37384bf0aa606e420e84648ab308642ac40d383fa034a0adc09b01d6002c03980d702b60964068853b02c204ea0adc15b02ca098228dc10d0275128e07681b90946146c2604245801e09122adc4110799091602e800c81af01f407d824501be035a10bc21703d207e40fe81f30ad615b42acc193047210a625f81b6869b03b425184a70906121c27d852d063a115c1a685530852154206bc07d01fa093c1dd83ab076a035c2ac807f0ab9155e1ab82e904da0a42122c07d01fa091412783bb076a035c2ad807f0aad034e2b8835f01a51bde2b781fd0a8911961ce84648aef15dc37b853e817b02f424a847109ba0a6a37bc35f01ad1bd614c86f3895e13c2378c3e507991bbe1f383cc8dcf088437346ed8a2e124a375c3e705491ba628984a48dcf0e3412980ed098e149c2504477800603a424e847709c20a6a290c4f10a3b145c290451580ba058403944f587ae0f3223dc4150799108e27a842308f61452286c51d0a1912fe25f8481098e094a24bc511092d1b9636c829a88e711cc00244df8dae126a23cc00508f611e2248c51f092112be28b84de88ff11fc25746e3804a0afc13d46e1899e13b2367c0050d9e042a36fc50109e91b7628884f28db70bf40cc84f50a0212ea255c51d0955123628e848c8973144425c46d9800a137c36bc51708e51b5600d81068da31b4413344e38a02138a369c2a905311b4626d84cf8a3a133a367c4ab0a3a11b202dc05b0019) (ReplayFast.packedGroup 6 0x2122f6c28105c60a0a2e8c22b0391135620484d48b97008413a45c780560b4c372457f8386103c2184577857e0a7a2bac10b032e053c100814a80b70d04141401d803a016a290c2fb0a421122262c4c507520a8a205c40b079e1bc204ac2d90129012e09c856b00950236173808c83ef07dc0f7812a8ae70d9c17e42f180860124178834c8ae303d42f6435786ae0d44140433d86fa0dec1d4833d050510d621d8435067211020cfc3c9033e048a0b6c3b907820b720b5c16d02d609822b7c2f90dc209a2252c06305b20a821a9c2ef094a1012172c27f05060d4c1484185830a0b94177827e83c7078c096456d87b20482274c01f09d215ae0f9812a8ad301742b3c161029513a602182c909d1157e14882808a2b11b40f785148abb052c0a6815f02b215360bb826086b305841ac451982c60f4c1fd43598292052c28c854c811b060c04680aa848f0f9c128824709e9087e1ae8359043d1566114814a885b01941f3842d059d13061d383c506a60d4410f431b86360eb410f8351078910b601383d9085a0a8c260835707520e3c18b455787ce0b3c129855584fe0a0c1a4c3a70691154e0b183d307f90ec61d8824e8a9b008c0b084eb0a921534091455182e205222a7c14b0292047c091854b0446153a2a6c2230a99153e121854d830209822a5c12303ee047a2a4c161004613ac0fb812285df0bbc2024545803e04d42a24547872e0f122a2c11f04560482295c3d307c2057c12e814b000e048c117852a859f019415042cb859e0f04165446d803e11b22a1c3a5004601e408d82ed026a02b22a0c3b308d514de0fe80c6856314dc158448786ea121a112c14d044a052229fc173031e04a21a4c353069114f637982fc82cf059c29dc207029514d60948535029900de15d80368a7301941f384f50a6f04a429ac149048214b60f8852c820705342968148818b092c06283b1020514be12583b505ba040c17180c5050113e61f384f88a5b061c112826087f305e4049439d87f20fec117839d08c10b961728185080914ae1fe852987f20bae17584048a4f0eb41e2452386ea0a8a28fc1c3034d07d60fa844083ff07fc22044c5857a131228dc3470505146602e81490486052a22cc391072e0c2a0f4c07900ea062405641cf805e12440f4808708b203020e6c1cf04b607320aec149025204b40ae81f104c1145e1b082528a2b04d40954513882e1bc2288c4110de1037e2af857501be15ca285c027023d14261a1830c8a0f01840a4450586ca0bea257c4af0a07016414d45018036099a27dc065054513e6032814a89eb01940a644f380be0afc150444580b21112275c1610046047a274c01f026a012226fc01f09bd139e00d826a89bf04d408f44d980361b4226ac3cf0799134e153826688e311c426944d18dbe055c18a826905ef127417b416987c205a402e8148899b0f4c1e6442f809e10ba265c2d10529132609a8128898f0f7c02f82c5054113161ef82a08983009c13b424f849e040225fc04103fa03620cdc19b023512f6142828086ab0d5406c44b583a604aa259c30f0609075e09981d7025512c611781ca895300bc24a44a1845605fc130448389421344257829705a2120c14144a786b60352166c39705991296172827e8947070c0d444a184ca0a1414084838666120a24fc2f9093b0a14199828089370b8416e4499816a06b224ac473090212bc2214493851a0a02237c46f04d5123e133844388860a5a1b6c36d06e20f12245c3d504ed1226193830904f7002413d4487882e0c32242c4cf04cd120e17c84f109da12bc267829708860992240c46f04cd11f6141828105a20a14368829688eb00841468278889f0a2413f444d889e0f2c22644718dba0bf2237c4cf000911b609a811a88d300ac23c445388f212ec0ca43f588a60fd210bc1c50266085a214c3d90851119617680ac88c704c409441ed855207b222dc29b08b30ccc22bc2d1050511161b2827f05020b44199829b0de61082221c28505a209fa21ec40b08b61142217c02b013a004423983ed00e110b61ec827a8853009c0914425881613d2210c36505f9086610c84a28473008411c441f899a12a21f5c4c507d5106626284bc880f131424f43f18a2212721f6c517091d0016236800487d711f400243b788de001210fc027043d0e96011851484a70194375403584a60edc01a84ca8747053c1f8438380aa0e0a04cc06101310ac603082b0874311d4002438d82f204b21c5c09d01090e262888522870b01641b4829a81bb03742bf438381ea00bc04380050dae124a1c0c425085a0f321a6c18901550d26174839107890b2617880aa8187030c0f982c8863b0f4413d431b86a60eb418bc2e30789038e00284df01c50bd602f829e85930d5406a42c784ea09e41e882cc856305e40a6409982f2026210dc38d04360ac422c42b380420a3413b42b18a5a091628484a6847710241e64239851a012211bc28d008908d6032800c84630184006421f87b209e210ec0630019086e11080ec842f0f5c09042158a261362109c01d001907b600a82668373017c00641578a0213520aac057052d043617e80d7800a13cc288847481a70ecc1e240bd845a03c203fc39507520f1203dc3a900f60e3c1c8827a80f70b8c01bc28b078900d6244850a806702e401b8033006a027c050807d002a)) (q (ReplayFast.packedGroup 6 0x1c60388644842b18741e7861e80e301c439141a18552055a038c0710e4d02fe095812903a61212038c1a100aa006c01783a1092e001424680f500ea0f1c32b83950e0a1c940d98387017e0c6427f84fd083e085407682af02a610bc240807105be0a1a05fc34b069e02fa16dc34505b60a0a162c2830bda0f2416b83748343006c15484a881370a14222407580ea026c1e9863680eb17043a2801b00ea15bc1688365095e1412072c36509ee1394210833308ad01d603a83d301370684330407583421cec00d80750d29020e0b9870c80eb19b42fa866d0032006c0d082630c7217142b883cf0c76000c00080090016148c26382c506c20b4417d84ef09e212440ad808301ca026c07580748e771cec1f786568e330c5424f81b50e3110f6103843c8e771d0c3a381a1062a1cea3a3c7050e8b0c542e0c1a10e4d014602885c08e1b05dc3864705878e002c017805501ea0e8423783f1054e0a8c150836105a203a438283828e871cfc24f42f785ee0992336c3c7001612921f7c3c7001619b20d0c74307ae06841f7472d8552120a1f7c6570dea198a0d0c7410bea02e43a182f307ae02dc0d0802f00aa1ca42e780190e5906861e3800b0342159a039c0eb00e50ae615483ee845b08b41b9836f05711d0e3a182a90c6e006c1f74743878e002c31b86570036155c16c82d10bea0e0c0b8822087eb053c1fa459187e203a2242c171039d0fbe1f7844509b60a1424244a980ae12a2116c2a5045a0a8a2a1c02d0b2109ae2a1826a8e830b642ab46eb8aae1bac29c449f89ee135c24f45438a860bea39fc02f0ca1150621b824d849a150238ac339050110be0a9842e8cdb12942fa455586721c52252c4a505b215522a8c66d016a154239ec0b10cf91cd632080b50ca91b4e02c83650da50fbe02c83ee8cdb19b4059869e8c4b1cd405a86248deb0aa437a46258e6a02cc312473985e6064405b42c388f20b0a29fc65f016618b2201c53f0805086631b83d30cc107ae0f582188d831ce431b46958d820f4c34a47278e4e198239dc65b079e196239cc3d70cc51bd602c83650dea141618a85048e6f00642e2472581ea002c1d080e307e20804072814d06c21c9239ac62b0162190a399c3b501fd1cc635083d90d1918d600b86348e5f0c5438f472d855e11ba395c645016218b2240c2af00a21202394c3150cc51c9e1e786628e471c8c2fa464d8c9a02d431f4073813601ca392c2a50dd705c41688382872b0f1c005839500aa03d416884730d9e0a940ad814f06c2052c10080e88aeb006c3194551816219e229ac3a503060584004800b03f614d428a850303950b0e0da82c2872b01541e3800b0d9e15441c142c3895a12ec2ba40798012002c16186eb072a01e2391c00b0e3506860d082050df91c8633183d50c9d1c7e31880b10c911c760ed812c8e370f1c158c17905620e3238cc47f083215d20f8c129025a07c409d410b862a042a37dc1e7025515d600583c70ae9110e1b2805901ad011e37d804681a30344021439f8026165a1afc1e1086d034606880d506be011a0b2c3c9078e059436f407780e601dc1cf80f082af055c27184430a01127e24f8268833b002c0ce471786860a0215cc05f05720f1416a82a08e030aa424a446587920f1c10481ad04920532176c2050456052a116c2d7057107ee039846500f107460fd8440839b08b411582ed04ba08b411580ad00e506760e683c7033a07dc0a5822b03a1140e115822309f1115e22b850285db01e4176807285730ae4380470f84821c3a388c3c90e211c5614782808e270f040b682e48e230cd41ab83088a6f076429b812a8e1f090c096470d8e1a09821dcc3b907760cc2386c1db027204aa385c1f301a91c0e02e870289db094423544e7816a1c2a25ac47f08320be2211c1b505f10fbe1b2829885f312d4084410b836a006c17c842309da12ac267810b07de139a25ac12f096a0652385c1e103510e5e1c7839705451c2602c83ea8e0f0d942814551829e154225ec38f07890cbe26b84bd04d10cb619783bf06591c1610081710299119e0cc844b03a6119c21d451785a2145a381c1650a751c0616183c48a870d842a146ff854215562aa82a48a870a9c15140d781ae0bea0aec3e102b900ce01580328a6b05842a1407b80be01ea274c13509d100de1448036844314d4096421b8442086a1bfc2e106fd131615e84c48de705dc09445398a7204b2231c17308c512261ea84888aff0f84379429b87be0a6a2bbc3d70afd067e004819e812b018c04a45098166142228fc05f0aed059e1f2816687f301841fc44fb881e147a27ac3e709f507fe1ae81fe897f0f9c27a449986be12fa20dc41b09311bf6095812d026604c42a646fb83fa035229dc3e50a750dfe1e083c305c609dc13a83d506550df61bf83b906f91be60f3812c8def0d1c14046f382c6051a211c1b508460be2375c05f05451ba601786e48a7b104c1a0830c8a470f7c02f82c5054513ce29e829888a30f94228407b857e009427982a300f609da1bac00b07c60dd42918305072e1b861ab83c48adf09fc1418285066615ba31dc6e10c7512be25784f08dc30c5431a46df840a06ac005814a8abf17b42af46d786b6036234bc17902510b3e1f382ce83130624057465180aa0faa14dc2bd054500ce02b82d30536171c26e80330922) (q (ReplayFast.packedGroup 6 0xb1615f827685731bb41c542b1862a09aa133c2c5090d091602e82e8847f097c274414f87a6053a11bc0190c69087620984e6842b0f7c2624095804208da031c40d091100160028019001e0544006805d0b9d00ee00d8736800b00ec32b82b902a202e40318201043a0014133861c800b195c002851105720f9420881510172018c100821d099a099c10a81cf0c0d001632b81510172018c100821d065e1884017873f0886001418a8094843b0b6c03081790d2e05f4006814501fe061c08783f903db00e40f840bb80c20ac204ac6cd034a1b2a031c36500b202ea01dc6eb04c60bcc0a880b90bea087417b806305b208fc16d817d07c609fc19c80ff03da0a4401d809481db0914076434f80ba0d62197c36500b2080c05dc0e5080e106405d87088633007c090431180c21c6a135c4f709ae09aa17bc06309490ba61f28358850f151409a84df02b20a1a0bec1e502fa04b2143c6f304c10546179815084cf1cfc072415180e2099c20a83cd07c20542133c26700360424143863300e2053a133c26707c201c41e6841501c5099e08482af00e21054377800304ce196407281e1071a1cfc2fb42af82120a1e00186ae84cf191c058862e83d3015c23c41cf80360c54143849e839b03d40e741a587c213520d0c0f501d1053e1f0814e83271064072415b839a072a0aac315093d04361f5810d09ca116a0a8c0030cc1053e004800b02c6153a085c0570b8d04260c880e3860602da05fc39d024501e61d7846a80e7079c0f080b6800b135c272834e8007000c084807305e602d4312807907ce002c25280050bdd01e6084807305e6000c00d82af0e6901ce08480030216055403986250be6068439a80058036002c02a802f01ea11cc1db8005017e056c255812f0daa053c0a4814b02e2080417b407380f201c4084810b04ce01cc0f483cc80e7055403883cd0006006c004800b0be2015401780f508e60edc00280bf0dda12ac09786d5029e054c0a4814b02e208040d2808101c601cc2ed407980e2042c1e6841502160424133838700e20f34001801b001601e420884090cee1c7c397836708aa1344290850f0a4a0804223814b07fe0e8a085c2e90cbd04260388151079a104c0a881930216000c00d815506221af418c805502110c660aa861a8623186c0d0c2a90006006c254415187ce195c0a8800300360aba0a8c3e702161af41f2810b00060aa402c81a10976143c29281510d8d08fe16c82828327042c29f415180b20da41018299032e0664224844b09c206c411f83ff07e20fcc073815302a21b9a060c055005e03d406083a082170ba40854109805e03d41d083b7000a0e5405f83f10956074c097812d021205c40c982f78706145c074410b85ee0c5408542fd8e7e135a17bc26700e20f3420482f303d2196a174c26707ce195a085c003003606d408584b506660cba14fc36704060a5602a802f01ea16441d0426786ca0aa4001801b053e0b4414a84db09c2133c36e8267093a0bf214fc27f05060a1419984710a0107ae2a08432806b0c4c188803483d3105414f40c1892e0302001c0030c6d067e1cd81e88007000c0f58071033e0bcc14fc079016d07b61e083bd05d20de414f41eb8c6e000c32b8319000618dc32b83650da6136c26782a909c21b7417b831309720fc437a800900e20994222828503da099c2cf8019068e16842ca820303d50c66154807100120d9436984db09c2133c28686dd05ee0c3c1ba87288433074c18c41eb80b20d940f58218872b11e41db84bb039e06640b88201097d0e1e39e864086eb070c2bb83f502450a5e0b081228433066436d84bb0666138c26582828007000c32f419f833e1bba001c0b30c5a01c400180090c6e09942ce8297002a086214bc0550e8217d210cc00900e209942ce802d07d6135c10c42658a8a132409a84df025604840bf824900ff07dc130400386ea005400c80030c6e195c2e7859d0552104c1a0855505020a0c2f6828505a20a5c26d84cf04ca0c3c18283a900fe0b7405183a486eb195c157c341055d0d3e1548059091d0d2e17482e4817703a405d8198868f0f94212424d886e10cc1268282868b071c091415580160ac2048c2d302a901e60488078845b0f8c11641a38056194203cc0790a35067e0d1819f02be1bf2181c3450df2024428d83b5049d0c061cb8304855f0aa402c847c843301c400583e70dde0c04181828105460a1426940cd868e0d0405b4071819a01c439540918a360d1404886f8819b0d3c06682af06950336066834f06961bd410c434f819a1b0400d834b05721c9a0f5c0e703d6065a03cc0790df1033632b834b0e7203341a2434b80e214fa1a2c1e7068e01d437b431984020662157c01b0e31033633683c70016155c11082d7049d01e60f383470dee0b5c127807582561264066407180e20f4c330872300f201d405a8059055e0aa41eb83c70012002c25480190b3a173c09a81610ace046c28a822303950bee00c85d885bf0a040ff843680f301d4038872300fa0f5c1e382df0032005432b80b50016173c2ce822102c201e423680bd0a690b7e07a8055005e0f1c00583b7017e04440a4817107060b0e168805a80e301c431b42af802a00b4380407580ea197a038c07500e202d432f407180e21912143c47f0832108a038c07100361c8c01780550585) (ReplayFast.packedGroup 6 0x18c1a0841301620a042f6828303ea0db4133827304f9000e0018046833f0aa40cf428b8042124c14683f504fd018e1a0806283730d0c28480b3071d032e06383b10195066e0968415033610d2066c0cd08f501fe20a81e100fd018e0dc806301620c041414289881a102c19e8304808f104c1864045808e011207ec3b305b9032607e80c883eb10cc0fa843a832f080c0cb427d85c6034a13bc3df06b109b6004803304ed060e209818284cf104c170853d060a00cc136826684f30db41db41b9864e1034182407b80420032012c07b004a06e213ac0230371082e105826084e30b9c191426f80420a34137847504b209d416383c908b109be14485cb05c2113a12cc009006609e212ac2bb083d092616782b509e9091e00c80150b01090e00d82fa829b0b0415b83c481bb037c06d80dc8263006c00a85ac823f0924120825904aa05340a2406d826204cc130406b803e047a034c0690a6201ac2b2406980d201b4299423382e608a6102826083070fdc21940898066012600f800c8087001c02480430112060c164422180660d04177419f8036125203fc07f03510676121822880eb096403a40fb8cd20a5430240cd83c2092c01983c9063a07dc0d4407b8066002400582bf0dc60b1403d82f505660d5c14482d905ae067c1e2407b806601ec14e835081730c8419b830480670c1c1ec80330c6d02c61458335050101d60c6809280e30a2c38a4033819a197c18383d100160f541e383c907b20674110817700ea02e411980cd062203ec058840300660a8416b824707de0c1c1e880710cc21c84316866501ea11542bd83ff0af900ce0b8837d0065083e2a185fe80670c1c1ea83d1006617c432e865b0c5203d41b3857908aa1962019c30706ca111431685f500660a342ce413983fa15aa071c0e30d5a0da435240e386ca0d9c35440cd816a01d603a86448173083c207407583220c1c1ea8139032209bc18882ff060e0a2414580e300ea03341414075860e09c4144831103220f2413e830b07320c1405b80b9054606540e98074854712ec27186570bea07fc29f40e380160f1c0c882a105ae0a8c1e2836b01c50bfe18383c70012002c13a827f05020d5c17f8329072e05b2137c33b060e09bc13f828105c20eb419a83a88677064405b830704de002413f828106fe0eb419d83a9878a0aec188849a869309fc1d6837f05b908b6116805a860f01c432742a583821bf2123c24708d50a8613f83c700160a0c1528349054106b6183814a80ff01fc0d6437586ea033a0bfc17f030601da174c02109260a341bf82e904fd0dfe1bf844e874b0fdc21d418b87be062a1c8c3d107690dbe1f085188637006c13442c5804a0b1204bc205012d099600f826486030e441fe4185830a04a20a7c14f00190ad61d4836f05aa0f1214dc42d056a0aec260831b04a5087610e81e1083507961b2810a838307940ed8260837b06f40e0826084cf00241748280839b01540e6422d80ca0f9c2098341079a099c0f5822d06d60c02116c34105ae087c140421580ca0f7c1d2829b042a08b40c544398212003221bc01308d110be318862b062a189a212c6430c920c5431f441f856a0f1220dc07f08350e9616a844e80ff088c387824b00fd0a6615484d905310e1e1f5815486bf163c2c480050b15094600a859c81e302b41e080f08387070c00c80150b05070e2cb80110b91066e20f8251082a075c0cd846b00f20eec0f0835f08820f5c0e183870749066e107825103ae105420f819b037e118c130419b834e06ac092819a883f09440eb813d09421054207c1e1034d066e004819a86a30a0c2278350881303cc19980ce861b0d04186838f86120a0c2f683a9045b0e3c370405f80be08b21fec3a905c20f12174c3ad05d10fee12081230a5a0482177c3c905de0c321fbc2830bda034a191c28d04fd0c2e1d482dc860f0844121814884f70b4c02b86e88467117c119855884e70c8c139827d04f509ce13a827300120f24185427b860a0c1c1e4827a845308a4130420d841a09821d5c3ab02010d6e111824304c10d4637183510a3d0c5e17380ae843f0d7418b40fd81fa040209cc663036a191206cc0c9019e0d6c06c403d850204b4095800d007a157c1dd835d043e13b421c4137826e04e413043f5875a09dc17082e8863b06b40d4870f04460982177c283075217b418487110979062e15e83d1063a09cc003828b0512085414d83c507260fdc1fe818b05dd07ce1b184f281b307cc06c43f3851a1c5a1f1c3d504750f3e1ec850a876f105c18243b5857a0f7c1fb43af86d20a521d3c3eb05610ae615c8472872b005c367421f882210da0ffc2d30e0d074610f81ff03a20e521d2c40f09450cae0f0824b8256060409640af831a02ba07ec24b019603f2117c22f08c10ca6194848b06550bb602e8161028905961e3805d05da05921d1c1df0255068602a81a087370e6c1b283670d690e6e35c83690d6106de0db836906ce1a4a1ccc52f076a093c096420b87ce0194104820a872b009c2b6438b80ca0f9c2ae43878012048a1bcc3e10aa505be03283e70291025e0af81bf02960f1c1e58123001206aa049c0930e66025a0a6c16f07c2053207dc0b101f50dd619d80d9018d0d661fd83f704660e642304351871e0d441d383c4865f014c155829885d309e413b83510a8d)))) (q (q (ReplayFast.packedGroup 6 0x1ec0008031088a0394142803105260d940c8801d096a0c0c0da808b000a0a642d381a50b51022e1498191003a16ca03dc03100f60a4c0c8801d014901ee1f580e480c700ac0f4404181761a5c0bc806107ca078c0f8825d030e0842018c0030cbd006602983630556006424e81f2803b00740108031046200cc145403180620076020801d0d4d010600e80410d660014181867c8083007400186bc803b0074020828d00060ba4140827f006601ec047808b025a030c04a403180420a3400180308083000c00e8021051a00c61a48280803b018c020809b016205441b28031088a0a1400c801c8163018c023409b8d42018e020806300cf0c4413240638082000c16d817d060603fc08481ec80870f4c132404180c6010c020806704ca132409a830307ae05c409581d30c1a07fc26e84e1039a1b74282867480cf010c35040638086011e00186aa808b0f4c0b181228087010402184c9026a04ac0e982650112064c0ca81af027e11b2021c041026a04ac0e9800300861b1c1b48203033212ec25b84e30a3a0e14200844a8087010413284c9026a04ac044855506060114033870b0085011600f80030162179a020c04500060104071804700b2018c181809b0c06199c01785750219026e181801b01f9018e00180e30d16182c00d830304f619ba020c045008e018c04d83650006042402c869d040611140728407083203a40cc80f303a604ac02080c702ad026e00283650006042402c801b039e0c0c04d8203088a0394142840708320a6405980e701d2065c0cc81b3036208f410d81d50a42130c18980ec81370d9413985d7013602ca031c0030c36000c0848063036e1a6c1018303026203ea031c3030036000c0318203075e18aa031c00302120164340802f092a0aac13985e8808f000c022839b008e1a8418180e5080e185435d8203034219ea023c0030d72184c34f8203060619e407a829505a611da022c047008a0c0c03181578d1a001433540638d22011e022806300360c0c02380fd8c1a0d9413d8670808f0c0c00281cf06ca01642228685050a0f9426a804680c7011430a806306060d9413d867a80c7005c06c82730bc50116001869900061aac181805900b6018c1f48003008a19fa031c0030212016436283dd0ab6018c15582730b9d018e00d8157095a12ec211872680b7000c35b40478cd60a6434140458006186c3628699005e067a001c00306820a04110805b05b6104c28981eb06ba011402383410502016c20982210a2607ac1ae806304ca157a023c00306820a0416d805b0826088428981eb043e0d7402380b500160114209843f064a0c141c98431039217441118179028901160fa8045088103260ba80750251006600c80b28173008c14b40b385561b441974003845a000a022c25708d500fe0598282806f0a0414182d7006d00ee00786ea8007195c10e8003007e02e401d8267038500ee05c8341007e105c001800f052615541108045050217b4141836d04f205b413e803b03020cc41d2842b084e0fec22640b9807e02e413382930682016c059c5ed04a502ae2ca80130c6501160598003001e0a4c146826f063e011413880b30156097c0c684a7047102e620b805d02d21bc2058c24500ba00cc006403f86820a4c01f82830442000c058804705a2099420982f30192193405c86528193006c2ba80b90c7900fe14980b108260d0400180c9007e0b0c05c40c984a2194a058c413016100ee11b803b0b910056064801b002a16aa064c689002616ba02bc2470b7e00442c6403f84a218fa001c21d01920a4c1a0841300b60a042f682d1050a03f421d843303b60d742208063007e015c1c280b909b61824267800304d20934307405786820a04209829300b617b407e843306ba10ec0ed844100c6185c00181a50c4500fe1a084130526016c2f680fd08660a041ae843b03b61104031803f050a0b440dc805703a2095435186770d1e00bc0cd425580ae0a4c023841306820a04142805b05a206e41798369070a1b9426d802f099e15443338003063619cc126c30f02da0a220e8c34108260a4c02d82d101720d04209805b0bda03f4219828106ba10ec0ed844100c606941858305061e194c1a08281050a104c0dc800304d20bf434340b986d20e1410184e109720e24233403f868217b4140822104ca00fc03180b9052100fe1a085ed0502016c2098341049a0b7418581d1007d094e2af83bb05b903261108510816702cc1f980c883370fac37284d706c212cc18d418383c2066a075c263084900fe209803e81bb03ac06e41818682060a03ac18100e905fe12e817e846705dc119424381120a1a112c03308c904ee09d858b005e168a09dc02b005a17e2098c24304e604c200ec5dd003a16c208fc057009e177a06cc0330a21032620b850906860dc418480c901b21b5c12b83aa80a3016402a805081a7028c12a8248814b006c1cf40a385ae0dcc129403f867e0ee4182403982fa1a5c08f838d02f201840f38075012607c401c803f01460294118826d059a0962058c06301620d0402d85ed03ea05b40694139827204ea108c211028904de0bb813682d300cc109415d805a043208fc3e102f201841c68169044a047c0ae429d8056015c08641ed87f205e40308697031a07b4006427380ba084a05cc413077e0eec1bd80b884cf) (ReplayFast.packedGroup 6 0x2c03283e7035a140c08e404587ce002c2ad4037885a0a6c01b404187ce002c1a78065003e1bfc29c82d102e2165c01cc0390b91002e231800b010204cc12d8033838204aa005c3110082002c001800080170114032808907b216cc0018087008a0414398806501120f640198055005601941f386ff0a7209d400682d102e2070c01d8039074217842ea800b0bc90106043806507ce140c020404580060194044831100660f9c022861b0b6a1bfc29c827505a205c401c85e6808b01940448251010e0c441eb83e7008a0ac420c807500ca021c044825107ce0f5c1888045056201541d3802b0b62094400281a306061692022c2510b76187c0d18729093d010e06e80df0ac203842b1402d808a0d3a00bc05300dd00060008303002e0026036861b04a2010c00083d70c3e002418a8155083201d40268065070e01fc016835e80ff180439685fc80eb000401983c7001a045408c860d025608640a5406d80020f6430a401788c6005c0af846c80af04d41d14043800200c60eb807500610026021809f0c3e000c205800900ae000410b806d0e1e023a009c71305ca0b741dd85270abd002630d807f0c42000401185c3001218340218001004e01fc04f861f00460c0c0458013003200142fe4057813600041f0803f00ae0dba03fc09f0816187a004c00900fd010e0218000813f00041e9809f000e118c048c16307c2052c0a480850122067204fc09f0002107404d80a080af015c24d83ad0776157a050c3d302c60f8405f409f87ba00041e9855a8027000c009861280af0d2c13f401380ae185c2c686110bf60d8c009815c80930124000409d804a072a04bc1350631024609981f70239011e0eb808f08c6011a047c4630afe14ac2a6408d82f2141a038c0c7019e0d540fc8070810f118c032809703ae082a00fc1350112090c00f8121004a07bc0bc8126807f118c0b183d302de13e4042819d026604740e2803e810b0f4c0b1852906f1020e05d80008103118c03c838a80f7157403cc2070419016606882f100b20d3203ac1e109f608cc096406d804e085c0b583cf0852071c036406f80ba008c03740738a9612c2038c1fd023901be05c854902b5017e00e81c280b706fc0af86de809f013c2cd404580a600cc1e3801f02c201740b28569008a01dc0a481bb014e0d6a02cc3c301a9014e011816100ba025c02c83c7006608940a4804502fe014a02cc05d012e058401180b90a9213ac03b818d04c20824176817b03f602b41e080bc80a706ec130404f80221732025c0110ba5011e1048228808b02e40b0805d078e0f2408d8149024a06a2020c117035900fe1ce840505d60f041178378807b0aac2e740138526047c0094035800e0112018c1d7030500a600182ae804b08fc00040218082000200dc6d90121000600d800103c204ac096832b019a10540bb8143034e07dc0de843500f20b7a00dc0b10001005e0e0812b026e04b2009c0530b7d0006000863680170fc425c800a8003191400085f480171b7410183670ae6004c0cc400180160002009c05901d1002e01080130016000c02d801b0aae0b4429c817106060e0c33f400b8016019400180170212084c2e74017802e0c0c002862c802f005c35d8303053e19ea009c031004a01542ab82d10a7205c4015801300ca0f9c21b847307d612b425d86ed05f2021404381b10366028404f864f04d603e407b8034804b01940018439060600ec2d240218002002c0148021007a026c01f80250a72155c0b882d1007217aa01fc3df07a20af40c58391070209da01ec2150b7100a6014802180420a2c0198234805300a400b8013007900a601480250b9d00f601285848053013c0a980290056027421b8473095a12ec1f686ed020e01bc097812b0252074c0b8819901b60202014c02907ce0f8a014c1530b7606d403d8394802b089c0fd400b81b2002c023860d006200a400e801500aa007401f8333007a00ac2d8403d87d613dc21086a68053183401e80290aae0b5429c80a307ca01ca014c0a30a72093c11a8029007619c2014c53902e605dc11a853704c21c0c014403d8a7205cc05180650a220f6c0b3803d00e9011e005860d008e017c00e80ab011e04ec02a83eb01ca1a9a005c04b0016000c0048438809718dc000804b00bf01c4069404b800208d42ab853900be012c014405f8a7205cc0328703007a017a025c08d0096020a04cc03b0c55020e20885550a22020c15a83db040e1174228404b8a7205cc0bb80650146059c130804b051e01d60a6824880e7155404182b5087a0f12020c38d00e60102030c06102f2024c18b80af014a0262020c075008205e429c801d00c203240f8409581fe0262020c07502f214e400e804080eb02540308179071a1a5c38e81dd00ea040c13083cb040a06ac11581448003000432b40b187ca0332052c3bd01fd00f619c80d9038200f204dc185031e0d4a01cc02b007102560ef838c811f079c37c86fb049604e40654039809e00e2045c3df09a901660e984088073004415c400180b2000414980390116004c1498191003a0c0c0188365053a083c086408b8526064400e859c80f70c0c017400180b20c0c000803100f6022c016862c8117073c009810d092a0d8c15486630cca102c330407b8606000403d802d0cf5000602c8000805f161c01785928003)) (q (ReplayFast.packedGroup 5 0x16dc36485e90d7e00ac156801a801b000400f8005002e17d4004800b001a1b0c2de804b03c900362fa801306ce001c006800500ba16742e780110539004e0058656801300042884005800e003402e80410002007c09a806b00120012007c0070002007c2318163007e01cc01a40078006001c00f800108c602440058657003e009c327865f0cc2007c01180150552120c18a8663068e173c00c86648013000400f805700a6019c04b854501390016012805880030c4400f8005001a045409583d90052002c00985ed018a0ccc00086f3006e074c1e3811902960804011800f07ae005401981db060614ec00480c10cf9002600480210b65001600f8007005a04fc01c8177006e05040b8805d06220f64231801500160074002805f002600041de802f0202002201cc13303ee046a017c5b305a600e2004c03d092a00ac01781e7008900060018311003e000408986fb001100de1e483c7003e118c0eb805b04c100161ec8003003a02a4389801301de0ef40808377008616641ec864b07b2007438980ef07ae000c02f832d07a60b2c01b803b023604cc09280450cfa001432a403b835e044c09581d308a600ac30c40378bb603ac034402d80ba007c18883d907920f1c231801500161c742648129025a070c088811303a6051c100824104c2016c0018001005a166401583a109720664353402d87920f1c00f84630e3a04b40948111028e0904130805b00060f5c03c83110226000410081d300ba0f6426481c3002a002c0108597007a125437c806e8043000c015806309760664010839b021a1a7a010c03d00d9005600a801f8006008200ac04d0016118c00f8037078e0c440448049007601440b08023005a00540d64037809a00dc011800c806f013401b8243001601440bc80410d2e043c0a2838d0482079c0304037801604cc2a4869700a1007e026800b07ca00dc12b8133009213ac00f8051011a05e409381d9012606241de82e70129012612d8463009a002c188808900a2058401181fb01e201da014c0290091014e0148272808b00a41ba4041805208c2006c0290019002e02083e70106000c17b800b0c350106179802107ce0bdc00585f4807f0f84042403182b200c201dc55d010500de23183e500f500a618180288067118c1524029800600a2018c15f054900a605b80b500620082005c045000601941f380330266157401f800b069e007c01b804104a201f404386ff0a720b5c014870f027a0494080800d00e208ec037803b00a60a9c27a83610132015406b406f80fa00ac017405384a2014c01dc03b085d01b6075805380aa11ba019c08708c6014c0af803280a7) (q (ReplayFast.packedGroup 1 0x140018047001e053a002c0070081000e0028003003e000400a800b001217d400b800d009e004435e8001003e001400b8003009e0da408585b48023) (ReplayFast.packedGroup 0 0x3000e000400f803300620d12001c007003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12889 : (runProg 5 (evenMask 217) (s12889,get4 s12889 0) p12889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h55 h57 h67 h74 h77 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u16 := (R (R (R (R Z6209 u10 10) u52 52) u74 74) u116 116)
  have u80 := (R (R (R (R Z6210 u10 10) u52 52) u74 74) u116 116)
  have u64 := (R (R (R (R Z6211 u10 10) u52 52) u74 74) u116 116)
  have u128 := (R (R (R (R Z6212 u10 10) u52 52) u74 74) u116 116)
  have u13 := (R (R (R (R (R Z7196 u10 10) u52 52) u74 74) u77 77) u116 116)
  have u83 := (R (R (R (R (R Z7221 u10 10) u19 19) u52 52) u74 74) u116 116)
  have u99 := (R (R (R (R (R Z7259 u10 10) u35 35) u52 52) u74 74) u116 116)
  have u123 := (R (R (R (R (R Z7281 u10 10) u52 52) u59 59) u74 74) u116 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s12889 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1466,(R u55 (R u51 Z2804 51) 55),Z7063⟩,⟨Z321,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z3331,Z7382⟩,⟨(R (R Z774 u77 77) u80 80),Z2125,Z3756,(R (R Z774 u77 77) u80 80)⟩,⟨(R u96 Z1232 96),Z2348,Z6713,(R u96 Z1232 96)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1535 32),Z2965,(R (R Z7162 u52 52) u116 116)⟩,⟨Z360,(R Z1920 u97 97),Z3452,(R (R Z7691 u52 52) u116 116)⟩,⟨(R Z933 u81 81),Z2165,Z3869,(R Z933 u81 81)⟩,⟨Z1292,(R u112 Z2390 112),(R (R Z6763 u10 10) u74 74),Z1292⟩⟩,⟨⟨Z187,(R u96 Z1599 96),(R (R Z3104 u116 116) u128 128),(R (R Z7240 u10 10) u74 74)⟩,⟨(R Z538 u9 9),Z1958,Z3566,(R (R Z7803 u52 52) u116 116)⟩,⟨(R u85 Z1082 85),(R u123 (R u99 Z2229 99) 123),Z4924,(R u85 Z1082 85)⟩,⟨Z1340,(R u112 Z2478 112),Z6893,Z1340⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3207 u128 128),(R (R (R (R Z7278 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R u13 Z634 13),(R u112 Z2058 112),Z3666,(R u13 Z634 13)⟩,⟨(R u85 Z1127 85),Z2295,Z5091,(R u85 Z1127 85)⟩,⟨(R u123 (R u83 Z1401 83) 123),(R u113 (R u85 Z2714 85) 113),Z6994,(R u123 (R u83 Z1401 83) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1503 85),(R u123 (R u113 Z2921 113) 123),Z7118⟩,⟨Z329,(R u99 Z1845 99),Z3339,Z7512⟩,⟨(R (R Z907 u17 17) u50 50),(R Z2133 u97 97),Z3763,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1241 96),(R u48 Z2362 48),Z6732,(R u96 Z1241 96)⟩⟩,⟨⟨(R Z87 u74 74),(R u96 Z1549 96),Z2985,(R (R Z7180 u10 10) u74 74)⟩,⟨(R Z400 u80 80),Z1930,Z3458,Z7711⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z2184 u74 74),Z3876,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1304 u81 81),(R u112 Z2429 112),Z6776,(R Z1304 u81 81)⟩⟩,⟨⟨(R Z191 u67 67),(R u96 Z1603 96),(R (R Z3130 u53 53) u57 57),(R (R Z7245 u10 10) u74 74)⟩,⟨(R Z560 u67 67),Z1969,Z3618,Z7826⟩,⟨(R u85 (R Z1091 u81 81) 85),Z2242,Z4928,(R u85 (R Z1091 u81 81) 85)⟩,⟨(R Z1354 u74 74),(R u113 Z2508 113),(R (R Z6907 u10 10) u74 74),(R Z1354 u74 74)⟩⟩,⟨⟨Z261,(R (R Z1736 u33 33) u50 50),(R (R Z3234 u59 59) u64 64),Z7313⟩,⟨(R u13 (R Z644 u9 9) 13),(R u112 Z2067 112),Z3675,(R u13 (R Z644 u9 9) 13)⟩,⟨(R u85 Z1131 85),(R u13 Z2315 13),Z5194,(R u85 Z1131 85)⟩,⟨Z1413,Z2734,Z7021,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1515 u77 77),(R u123 (R u113 Z2930 113) 123),Z7129⟩,⟨Z346,(R Z1870 u116 116),Z3384,(R (R Z7525 u52 52) u116 116)⟩,⟨Z922,Z2138,Z3823,Z922⟩,⟨Z1254,(R u112 Z2376 112),(R (R Z6742 u52 52) u116 116),Z1254⟩⟩,⟨⟨Z141,(R u96 Z1559 96),Z2997,(R (R Z7185 u10 10) u74 74)⟩,⟨(R u65 Z446 65),Z1946,Z3530,Z7741⟩,⟨(R u83 Z1016 83),(R Z2188 u74 74),Z4761,(R u83 Z1016 83)⟩,⟨Z1309,(R u112 Z2434 112),(R (R Z6833 u52 52) u116 116),Z1309⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),(R u96 Z1607 96),Z3156,(R (R Z7254 u10 10) u74 74)⟩,⟨(R (R Z612 u74 74) u80 80),Z1977,Z3635,(R (R Z612 u74 74) u80 80)⟩,⟨Z1108,(R u112 Z2269 112),Z4934,Z1108⟩,⟨(R Z1359 u74 74),(R u113 Z2554 113),(R (R Z6912 u10 10) u74 74),(R Z1359 u74 74)⟩⟩,⟨⟨Z270,Z1752,Z3320,(R (R Z7347 u52 52) u116 116)⟩,⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R u112 Z2074 112),Z3701,(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨Z1148,Z2333,Z5198,Z1148⟩,⟨(R u96 Z1444 96),(R (R Z2756 u50 50) u53 53),(R (R Z7045 u10 10) u74 74),(R u96 Z1444 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u32 Z1531 32),(R u113 Z2937 113),(R (R Z7146 u52 52) u116 116)⟩,⟨(R Z352 u67 67),(R (R Z1896 u33 33) u53 53),Z3443,(R (R Z7546 u52 52) u116 116)⟩,⟨Z928,(R Z2159 u10 10),Z3859,Z928⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2386 112),(R (R Z6756 u10 10) u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩⟩,⟨⟨Z179,(R u32 Z1573 32),(R u123 (R Z3050 u115 115) 123),(R (R Z7210 u10 10) u74 74)⟩,⟨Z512,Z1954,Z3559,Z7753⟩,⟨(R u83 Z1023 83),(R u123 (R u99 Z2223 99) 123),Z4913,(R u83 Z1023 83)⟩,⟨(R Z1333 u10 10),(R u112 Z2472 112),(R (R Z6869 u52 52) u116 116),(R Z1333 u10 10)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R u96 Z1645 96),(R Z3184 u64 64),(R (R Z7267 u10 10) u74 74)⟩,⟨(R (R Z617 u74 74) u80 80),(R u99 Z2016 99),Z3656,(R (R Z617 u74 74) u80 80)⟩,⟨(R u85 Z1122 85),(R u112 Z2280 112),Z4974,(R u85 Z1122 85)⟩,⟨(R u83 Z1394 83),(R u113 Z2558 113),Z6952,(R u83 Z1394 83)⟩⟩,⟨⟨Z298,(R Z1762 u97 97),Z3325,Z7355⟩,⟨(R u13 Z739 13),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3708,(R u13 Z739 13)⟩,⟨(R u85 (R u83 Z1186 83) 85),(R Z2344 u77 77),Z5305,(R u85 (R u83 Z1186 83) 85)⟩,⟨(R u96 Z1451 96),Z2782,Z7057,(R u96 Z1451 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u13 Z1485 13),(R (R (R Z2888 u116 116) u119 119) u128 128),Z7084⟩,⟨Z322,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z3333,(R (R Z7383 u52 52) u116 116)⟩,⟨(R Z775 u80 80),Z2128,Z3758,(R Z775 u80 80)⟩,⟨(R u96 Z1235 96),(R u48 Z2359 48),(R (R Z6714 u10 10) u74 74),(R u96 Z1235 96)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1546 96),(R (R Z2971 u50 50) u57 57),Z7166⟩,⟨Z380,(R Z1922 u97 97),Z3454,Z7696⟩,⟨(R Z934 u81 81),Z2167,Z3870,(R Z934 u81 81)⟩,⟨Z1296,(R u48 Z2402 48),Z6768,Z1296⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1600 96),Z3105,(R (R Z7241 u10 10) u74 74)⟩,⟨Z548,Z1959,Z3578,(R (R Z7807 u52 52) u116 116)⟩,⟨(R u85 Z1083 85),(R u99 Z2230 99),Z4925,(R u85 Z1083 85)⟩,⟨Z1342,(R u112 Z2481 112),(R (R Z6895 u52 52) u116 116),Z1342⟩⟩,⟨⟨(R u65 Z233 65),Z1712,(R Z3208 u128 128),(R (R (R (R Z7280 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R u13 (R Z639 u9 9) 13),(R u112 Z2061 112),Z3668,(R u13 (R Z639 u9 9) 13)⟩,⟨(R u85 Z1128 85),Z2312,Z5097,(R u85 Z1128 85)⟩,⟨(R u83 Z1403 83),(R u113 Z2724 113),(R (R Z6995 u52 52) u116 116),(R u83 Z1403 83)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1505,(R u113 Z2924 113),Z7121⟩,⟨Z330,(R u99 Z1846 99),Z3341,Z7515⟩,⟨(R (R Z908 u17 17) u50 50),(R Z2134 u97 97),Z3764,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1242 96),(R u48 Z2363 48),Z6737,(R u96 Z1242 96)⟩⟩,⟨⟨(R u1 Z89 1),(R u96 Z1556 96),Z2988,(R (R Z7181 u10 10) u74 74)⟩,⟨(R Z403 u80 80),Z1931,Z3488,(R (R Z7712 u52 52) u116 116)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z2185 u74 74),Z3877,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1305 u81 81),(R u112 Z2431 112),Z6795,(R Z1305 u81 81)⟩⟩,⟨⟨(R Z192 u67 67),(R u96 Z1604 96),(R (R Z3131 u53 53) u57 57),(R (R Z7249 u10 10) u74 74)⟩,⟨(R Z562 u67 67),Z1973,Z3619,(R (R Z7836 u52 52) u116 116)⟩,⟨(R u85 (R Z1093 u81 81) 85),(R u48 Z2243 48),Z4930,(R u85 (R Z1093 u81 81) 85)⟩,⟨(R Z1356 u74 74),(R u113 Z2515 113),(R (R Z6909 u10 10) u74 74),(R Z1356 u74 74)⟩⟩,⟨⟨Z263,(R (R Z1737 u33 33) u50 50),(R (R Z3261 u119 119) u128 128),(R (R Z7314 u52 52) u116 116)⟩,⟨Z671,(R u112 Z2070 112),Z3677,Z671⟩,⟨Z1134,Z2326,Z5195,Z1134⟩,⟨(R u32 Z1414 32),Z2749,(R (R Z7022 u52 52) u116 116),(R u32 Z1414 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1519,(R u123 (R u113 Z2933 113) 123),Z7130⟩,⟨(R Z347 u67 67),Z1871,Z3385,Z7539⟩,⟨Z924,Z2141,Z3830,Z924⟩,⟨Z1255,(R u112 Z2377 112),(R (R Z6748 u10 10) u74 74),Z1255⟩⟩,⟨⟨Z152,(R u96 Z1560 96),(R u123 (R Z3046 u115 115) 123),(R (R Z7204 u10 10) u74 74)⟩,⟨(R u65 Z447 65),Z1950,Z3531,(R (R Z7742 u52 52) u116 116)⟩,⟨(R u83 Z1017 83),Z2189,Z4869,(R u83 Z1017 83)⟩,⟨Z1312,(R u112 Z2435 112),(R (R Z6842 u52 52) u116 116),Z1312⟩⟩,⟨⟨(R u1 Z201 1),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3158,(R (R Z7256 u10 10) u74 74)⟩,⟨(R (R Z613 u74 74) u80 80),(R u55 Z1993 55),Z3637,(R (R Z613 u74 74) u80 80)⟩,⟨Z1114,(R u112 Z2273 112),Z4935,Z1114⟩,⟨Z1360,(R u113 Z2555 113),(R (R Z6916 u10 10) u74 74),Z1360⟩⟩,⟨⟨Z294,(R Z1759 u97 97),Z3321,Z7348⟩,⟨Z724,Z2083,Z3703,Z724⟩,⟨(R u85 (R u83 Z1175 83) 85),Z2335,Z5211,(R u85 (R u83 Z1175 83) 85)⟩,⟨(R u96 Z1445 96),(R (R Z2757 u50 50) u53 53),(R (R Z7046 u10 10) u74 74),(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1532 32),(R u113 Z2939 113),(R (R Z7152 u52 52) u116 116)⟩,⟨Z353,(R (R Z1897 u33 33) u53 53),Z3445,Z7551⟩,⟨(R Z930 u81 81),(R Z2161 u10 10),Z3861,(R Z930 u81 81)⟩,⟨Z1283,(R u112 Z2387 112),(R (R Z6757 u10 10) u74 74),Z1283⟩⟩,⟨⟨Z180,(R u32 Z1577 32),(R u123 (R Z3051 u115 115) 123),(R (R Z7212 u10 10) u74 74)⟩,⟨Z529,Z1955,Z3560,(R (R Z7758 u52 52) u116 116)⟩,⟨(R Z1041 u116 116),(R u99 Z2224 99),Z4921,(R Z1041 u116 116)⟩,⟨Z1335,(R u112 Z2473 112),(R (R Z6871 u52 52) u116 116),Z1335⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1648 96),Z3190,(R (R Z7269 u10 10) u74 74)⟩,⟨(R u13 Z621 13),(R u99 Z2021 99),Z3661,(R u13 Z621 13)⟩,⟨(R u85 Z1124 85),(R u112 Z2281 112),Z5004,(R u85 Z1124 85)⟩,⟨(R u123 (R u83 Z1395 83) 123),(R Z2574 u116 116),Z6984,(R u123 (R u83 Z1395 83) 123)⟩⟩,⟨⟨Z299,(R Z1763 u97 97),Z3326,(R (R Z7356 u52 52) u116 116)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3710,(R (R Z771 u77 77) u80 80)⟩,⟨(R u85 Z1188 85),(R Z2345 u77 77),Z5308,(R u85 Z1188 85)⟩,⟨(R u96 Z1452 96),Z2783,Z7058,(R u96 Z1452 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u85 Z1497 85),(R (R (R Z2891 u116 116) u119 119) u128 128),Z7088⟩,⟨Z323,Z1818,Z3335,(R (R Z7385 u52 52) u116 116)⟩,⟨Z883,(R Z2130 u97 97),Z3759,Z883⟩,⟨(R u96 Z1236 96),(R u48 Z2360 48),(R (R Z6725 u52 52) u116 116),(R u96 Z1236 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1547 96),Z2978,(R (R Z7177 u10 10) u74 74)⟩,⟨Z386,(R Z1923 u97 97),Z3455,Z7705⟩,⟨(R u83 Z967 83),Z2168,Z3871,(R u83 Z967 83)⟩,⟨Z1299,(R u48 Z2407 48),(R (R Z6773 u52 52) u116 116),Z1299⟩⟩,⟨⟨(R Z189 u67 67),(R u96 Z1601 96),Z3115,(R (R (R (R Z7242 u10 10) u52 52) u74 74) u116 116)⟩,⟨Z557,Z1960,Z3613,(R (R Z7818 u52 52) u116 116)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R u123 (R u99 Z2232 99) 123),Z4926,(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1348,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6903 u10 10) u74 74),Z1348⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R (R Z1733 u33 33) u50 50),(R Z3210 u128 128),(R (R (R (R Z7282 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R u13 (R Z640 u9 9) 13),(R u112 Z2064 112),Z3670,(R u13 (R Z640 u9 9) 13)⟩,⟨(R u85 Z1129 85),(R u13 Z2313 13),Z5158,(R u85 Z1129 85)⟩,⟨(R u123 (R u83 Z1404 83) 123),(R u113 (R u85 Z2725 85) 113),Z7000,(R u123 (R u83 Z1404 83) 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u85 Z1507 85),(R u113 Z2927 113),(R (R Z7122 u52 52) u116 116)⟩,⟨Z336,(R u99 Z1848 99),Z3372,(R (R Z7516 u52 52) u116 116)⟩,⟨Z920,(R Z2135 u97 97),Z3810,Z920⟩,⟨(R u96 Z1244 96),(R u48 Z2364 48),Z6738,(R u96 Z1244 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1557 96),Z2989,(R (R (R (R Z7182 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R Z404 u80 80),Z1934,Z3495,Z7717⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z2186 u74 74),Z3878,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1306 u81 81),(R u112 Z2432 112),Z6799,(R Z1306 u81 81)⟩⟩,⟨⟨Z194,(R u96 Z1605 96),Z3154,(R (R Z7250 u10 10) u74 74)⟩,⟨(R Z563 u67 67),Z1974,Z3620,(R (R Z7841 u52 52) u116 116)⟩,⟨(R u85 (R Z1094 u81 81) 85),(R u48 Z2254 48),Z4932,(R u85 (R Z1094 u81 81) 85)⟩,⟨(R Z1357 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z6910 u10 10) u74 74),(R Z1357 u74 74)⟩⟩,⟨⟨Z267,Z1749,Z3317,Z7343⟩,⟨(R (R Z697 u10 10) u16 16),(R u112 Z2071 112),Z3697,(R (R Z697 u10 10) u16 16)⟩,⟨Z1139,Z2327,Z5196,Z1139⟩,⟨(R u32 Z1426 32),Z2750,(R (R Z7039 u10 10) u74 74),(R u32 Z1426 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1520 32),(R u123 (R u113 Z2934 113) 123),(R (R Z7131 u52 52) u116 116)⟩,⟨(R Z348 u67 67),(R (R Z1892 u33 33) u53 53),Z3424,(R (R Z7540 u52 52) u116 116)⟩,⟨Z925,Z2144,Z3848,Z925⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2378 112),(R (R Z6753 u10 10) u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩⟩,⟨⟨Z153,(R u96 Z1561 96),(R u123 (R Z3047 u115 115) 123),(R (R Z7205 u10 10) u74 74)⟩,⟨(R u65 Z452 65),Z1951,Z3533,Z7747⟩,⟨(R u83 Z1018 83),(R u99 Z2217 99),Z4904,(R u83 Z1018 83)⟩,⟨Z1316,(R u112 Z2436 112),(R (R Z6863 u52 52) u116 116),Z1316⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),(R u96 Z1643 96),Z3163,(R (R Z7265 u10 10) u74 74)⟩,⟨(R (R Z614 u74 74) u80 80),(R u99 Z2004 99),Z3639,(R (R Z614 u74 74) u80 80)⟩,⟨(R Z1116 u21 21),(R u112 Z2275 112),Z4936,(R Z1116 u21 21)⟩,⟨(R (R Z1385 u19 19) u59 59),(R u113 Z2556 113),Z6922,(R (R Z1385 u19 19) u59 59)⟩⟩,⟨⟨Z295,(R Z1760 u97 97),Z3323,Z7350⟩,⟨(R u13 Z735 13),Z2084,Z3704,(R u13 Z735 13)⟩,⟨(R u83 Z1180 83),Z2338,Z5217,(R u83 Z1180 83)⟩,⟨(R u96 Z1446 96),(R (R Z2759 u50 50) u53 53),(R (R (R (R Z7047 u10 10) u52 52) u74 74) u116 116),(R u96 Z1446 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1533 32),Z2946,(R (R Z7158 u52 52) u116 116)⟩,⟨Z354,Z1911,Z3446,(R (R Z7556 u52 52) u116 116)⟩,⟨(R Z931 u81 81),(R Z2162 u10 10),Z3866,(R Z931 u81 81)⟩,⟨Z1286,(R u112 Z2388 112),(R (R (R (R Z6758 u10 10) u52 52) u74 74) u116 116),Z1286⟩⟩,⟨⟨Z183,(R u32 Z1578 32),(R (R Z3075 u59 59) u64 64),(R (R Z7214 u10 10) u74 74)⟩,⟨(R Z533 u9 9),Z1956,Z3561,(R (R Z7797 u52 52) u116 116)⟩,⟨(R u85 Z1070 85),(R u99 Z2226 99),Z4922,(R u85 Z1070 85)⟩,⟨Z1337,(R u112 Z2474 112),(R (R Z6873 u52 52) u116 116),Z1337⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R u96 Z1649 96),Z3191,(R (R Z7271 u10 10) u74 74)⟩,⟨(R u13 Z622 13),(R Z2027 u119 119),Z3663,(R u13 Z622 13)⟩,⟨(R u85 Z1125 85),(R u112 Z2285 112),Z5031,(R u85 Z1125 85)⟩,⟨(R u83 Z1397 83),(R u113 Z2712 113),(R (R Z6986 u52 52) u116 116),(R u83 Z1397 83)⟩⟩,⟨⟨Z300,(R u99 Z1796 99),Z3327,(R (R Z7371 u52 52) u116 116)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3712,(R (R Z772 u77 77) u80 80)⟩,⟨(R u83 Z1191 83),(R Z2346 u77 77),Z5312,(R u83 Z1191 83)⟩,⟨(R u96 Z1456 96),Z2785,Z7060,(R u96 Z1456 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u85 Z1501 85),(R (R Z2892 u116 116) u128 128),(R (R Z7089 u52 52) u116 116)⟩,⟨Z326,(R (R Z1843 u35 35) u52 52),Z3337,Z7391⟩,⟨(R (R Z906 u17 17) u50 50),(R Z2131 u97 97),Z3762,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1238 96),(R u48 Z2361 48),(R (R Z6731 u10 10) u74 74),(R u96 Z1238 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1548 96),Z2984,(R (R Z7178 u10 10) u74 74)⟩,⟨Z391,Z1924,Z3456,(R (R Z7706 u52 52) u116 116)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z2170,Z3875,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R Z1302 u81 81),(R u112 Z2428 112),Z6774,(R Z1302 u81 81)⟩⟩,⟨⟨(R Z190 u67 67),(R u96 Z1602 96),(R (R Z3126 u53 53) u57 57),(R (R Z7243 u10 10) u74 74)⟩,⟨(R Z559 u67 67),Z1968,Z3615,(R (R Z7822 u52 52) u116 116)⟩,⟨(R u85 (R Z1090 u81 81) 85),(R u123 (R u99 Z2235 99) 123),Z4927,(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1351,(R u113 Z2507 113),(R (R Z6906 u10 10) u74 74),Z1351⟩⟩,⟨⟨Z247,(R (R Z1735 u33 33) u50 50),Z3211,Z7309⟩,⟨(R u13 (R Z643 u9 9) 13),(R u112 Z2065 112),Z3672,(R u13 (R Z643 u9 9) 13)⟩,⟨(R u85 Z1130 85),(R u13 Z2314 13),Z5193,(R u85 Z1130 85)⟩,⟨(R u123 (R u83 Z1406 83) 123),(R u113 (R u85 Z2726 85) 113),(R (R Z7016 u52 52) u116 116),(R u123 (R u83 Z1406 83) 123)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1510 85),(R u113 Z2928 113),Z7123⟩,⟨Z342,(R u99 Z1853 99),Z3375,Z7521⟩,⟨Z921,Z2136,Z3816,Z921⟩,⟨(R u96 Z1245 96),(R u112 Z2375 112),Z6741,(R u96 Z1245 96)⟩⟩,⟨⟨(R u1 Z99 1),(R u96 Z1558 96),Z2991,(R (R Z7183 u10 10) u74 74)⟩,⟨(R Z405 u80 80),Z1943,Z3496,(R (R Z7718 u52 52) u116 116)⟩,⟨Z989,(R Z2187 u74 74),Z3880,Z989⟩,⟨Z1307,(R u112 Z2433 112),Z6829,Z1307⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1606 96),Z3155,(R (R (R (R Z7251 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R Z564 u67 67),Z1975,Z3632,(R Z564 u67 67)⟩,⟨Z1095,(R u48 Z2255 48),Z4933,Z1095⟩,⟨(R Z1358 u74 74),(R u113 Z2553 113),(R (R (R (R Z6911 u10 10) u52 52) u74 74) u116 116),(R Z1358 u74 74)⟩⟩,⟨⟨Z268,Z1750,Z3319,Z7346⟩,⟨(R (R (R Z719 u74 74) u77 77) u80 80),(R u112 Z2073 112),Z3699,(R (R (R Z719 u74 74) u77 77) u80 80)⟩,⟨Z1147,Z2329,Z5197,Z1147⟩,⟨(R u96 Z1440 96),Z2754,(R (R Z7042 u10 10) u74 74),(R u96 Z1440 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1522 32),(R u113 Z2936 113),Z7136⟩,⟨(R Z349 u67 67),(R (R Z1894 u33 33) u53 53),Z3427,Z7545⟩,⟨Z927,(R Z2158 u10 10),Z3854,Z927⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2385 112),(R (R Z6754 u10 10) u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩⟩,⟨⟨Z154,Z1572,(R u123 (R Z3049 u115 115) 123),(R (R (R (R Z7209 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R (R Z455 u74 74) u77 77),Z1953,Z3557,(R (R Z7748 u52 52) u116 116)⟩,⟨(R u83 Z1021 83),(R u123 Z2218 123),Z4907,(R u83 Z1021 83)⟩,⟨(R Z1328 u10 10),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z6868,(R Z1328 u10 10)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1644 96),(R Z3181 u64 64),(R (R (R (R Z7266 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R Z616 u80 80),(R u99 Z2014 99),Z3641,(R Z616 u80 80)⟩,⟨Z1121,(R u112 Z2279 112),Z4968,Z1121⟩,⟨(R u83 Z1388 83),(R u113 Z2557 113),Z6931,(R u83 Z1388 83)⟩⟩,⟨⟨Z296,(R Z1761 u97 97),Z3324,Z7352⟩,⟨(R u13 Z738 13),(R (R Z2105 u9 9) u33 33),Z3706,(R u13 Z738 13)⟩,⟨(R u85 (R u83 Z1185 83) 85),(R Z2343 u77 77),Z5225,(R u85 (R u83 Z1185 83) 85)⟩,⟨(R u96 Z1450 96),Z2781,(R (R Z7048 u10 10) u74 74),(R u96 Z1450 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1534 32),Z2962,(R (R Z7160 u52 52) u116 116)⟩,⟨Z359,(R Z1919 u97 97),Z3449,Z7690⟩,⟨(R Z932 u81 81),Z2164,Z3868,(R Z932 u81 81)⟩,⟨Z1290,(R u112 Z2389 112),(R (R Z6761 u10 10) u74 74),Z1290⟩⟩,⟨⟨Z186,(R u32 Z1579 32),(R u123 Z3082 123),(R (R Z7238 u10 10) u74 74)⟩,⟨(R Z534 u9 9),Z1957,Z3564,Z7802⟩,⟨(R u85 Z1071 85),(R u123 Z2227 123),Z4923,(R u85 Z1071 85)⟩,⟨Z1338,(R u112 Z2477 112),Z6891,Z1338⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1652 96),(R Z3206 u128 128),(R (R (R (R Z7272 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R u13 Z628 13),(R u48 Z2048 48),Z3665,(R u13 Z628 13)⟩,⟨(R u85 Z1126 85),(R u112 Z2286 112),Z5058,(R u85 Z1126 85)⟩,⟨(R u83 Z1400 83),(R u113 Z2713 113),Z6993,(R u83 Z1400 83)⟩⟩,⟨⟨Z310,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z3328,(R (R Z7377 u52 52) u116 116)⟩,⟨(R (R Z773 u77 77) u80 80),Z2113,Z3715,(R (R Z773 u77 77) u80 80)⟩,⟨(R u96 Z1229 96),(R Z2347 u77 77),Z5459,(R u96 Z1229 96)⟩,⟨(R u96 Z1457 96),(R u55 (R u51 Z2792 51) 55),(R (R Z7062 u52 52) u116 116),(R u96 Z1457 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12889 ok12889)
