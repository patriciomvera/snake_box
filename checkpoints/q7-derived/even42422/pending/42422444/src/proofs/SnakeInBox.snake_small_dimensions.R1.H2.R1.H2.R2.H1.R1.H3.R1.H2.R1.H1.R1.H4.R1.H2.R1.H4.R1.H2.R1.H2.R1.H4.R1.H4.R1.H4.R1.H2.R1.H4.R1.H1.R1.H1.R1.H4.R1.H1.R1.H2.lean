import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33133 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3211639) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 9372026949020989390894) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416455883) (lf 1107975676944629796) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735783) (lf 1071934784022609934) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112710479126669) (lf 7379517363785671557136) (lf 112710479126669) (lf 112710479126669)) (node (lf 168229171789875) (lf 9298140910026889052236) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 1157562557281550418) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672183) (lf 1107967979624284182) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047977422454807) (lf 9297870667660967264284) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825541145) (lf 1157559253780561928) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 639588120148426764) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099734106302) (lf 1107996566926999578) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 34636696838159) (lf 8043618172535514284062) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 17247862804) (lf 516145) (lf 516145)) (node (lf 778321) (lf 9076743917160580661260) (lf 778321) (lf 778321)) (node (lf 3506477) (lf 7748542335944778924082) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3309947) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 8043618185729653817398) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1107976778603741222) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 111055640674324) (lf 16175194289) (lf 16175194289))) (node (node (lf 5301854223) (lf 6641530511643681980440) (lf 5301854223) (lf 5301854223)) (node (lf 64324987412517) (lf 9372062995410194464846) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 5239505895649074839560) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259286072) (lf 7453286328980669349910) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7896026202252887867526) (lf 8043600157037493141532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67623924949019) (lf 1157522970164740108) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 675616917167456268) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 9002758795676143108132) (lf 3318163) (lf 3318163))) (node (node (lf 1319071) (lf 8855419026968287068190) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 1157533965952270358) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 1107963581577723918) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 9076897071433748742214) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110511187370119) (lf 7379382255796850196496) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221927) (lf 9150548930943806783542) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 909835987185123398) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 1125990074983677972) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354310790) (lf 7895963151853741735960) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 9372081016405773746266) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 74774038659080) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 909817289648668698) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 2080612379) (lf 9150566931048665137180) (lf 2080612379) (lf 2080612379)) (node (lf 4094009373) (lf 141296773791758) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7748371178268217606156) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 7748542328248197529636) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 9372080988917983051816) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 97867339808794) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040911015) (lf 1107963581577773070) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 1126035154961088620) (lf 3457357) (lf 3457357)))) (node (node (node (lf 122893) (lf 7895918111459421437968) (lf 122893) (lf 122893)) (node (lf 7583703081) (lf 9371900854828492554298) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 141300801044554) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863540) (lf 1098989367538040852) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7674638256168252833928) (lf 9371909843336049639448) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968418983) (lf 1157507576733286408) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 7748542312855034740744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 909824986230177818) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 9297942726354516951070) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309039) (lf 88520216379406) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 801717706734059532) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 9224443983734231646244) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 9371765740242601426990) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 137449758998554) (lf 14027399367) (lf 14027399367)) (node (lf 136355549610152) (lf 9002758783581515202574) (lf 136355549610152) (lf 136355549610152)) (lf 3473761)))) (node (node (node (node (lf 9463472261) (lf 3342711) (lf 9463472261) (lf 9463472261)) (node (lf 12550791341) (lf 7822239241346715402292) (lf 12550791341) (lf 12550791341)) (node (lf 14631420107) (lf 801732003941990438) (lf 14631420107) (lf 14631420107)) (node (lf 140203773452495) (lf 9003083042754686468110) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552966797) (lf 9371783738148436525072) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816485367955) (lf 9372081008709192351820) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953392339) (lf 135250735710316) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310323415) (lf 7453223278585886048278) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834835) (lf 8043555121041219354652) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639145) (lf 1157503178955145228) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 76967558938636) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 134148204101658) (lf 2105473) (lf 2105473))) (node (node (lf 105014031999119) (lf 9371783745845017919518) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 141303619682324) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1125976880844734476) (lf 729121) (lf 729121)) (node (lf 3309875) (lf 9224281861844227407922) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846773498580074636) (lf 7896125297933001785398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534087) (lf 891810593559330866) (lf 52232104534087) (lf 52232104534087)) (node (lf 16443662547) (lf 134148203429908) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387271) (lf 7895909108658213191704) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 9372081013107238862932) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368595) (lf 9076428662987640897544) (lf 14564368595) (lf 14564368595)) (node (lf 16712130745) (lf 9076689879462610255894) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 7600896313666168111132) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393267) (lf 945844441829752844) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 801717702841548812) (lf 138003676356811) (lf 138003676356811)) (node (lf 3482023) (lf 7453286336677250744356) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 9372026940224896368670) (lf 1351717) (lf 1351717)) (node (lf 14295867593) (lf 1157540563022135318) (lf 14295867593) (lf 14295867593)) (node (lf 9445732885817342951584) (lf 6124994650483552600078) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162439) (lf 1071967769371443274) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92919001325701) (lf 5829873768000938803216) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226767) (lf 9298140897932261146678) (lf 12819226767) (lf 12819226767)) (node (lf 131405532717199) (lf 108862456561734) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566549) (lf 1098969576328445972) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854089) (lf 7379508360984463310872) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258007) (lf 9372081032898448162936) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 6567779555349635563528) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663513306) (lf 1098968476816801818) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 6107144219) (lf 9372080982320913285148) (lf 6107144219) (lf 6107144219)) (node (lf 12685107373) (lf 738678859104550926) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 9076536751577721241612) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 9076707901557701165092) (lf 3293463) (lf 3293463))) (node (node (lf 161631833538599) (lf 8043699245025388494892) (lf 161631833538599) (lf 161631833538599)) (node (lf 127008023109831) (lf 111061479538714) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175128777) (lf 7305649321597894688782) (lf 16175128777) (lf 16175128777)) (lf 3195219))) (node (node (node (lf 614415) (lf 9297870661063897497616) (lf 614415) (lf 614415)) (node (lf 11879702673) (lf 8855419042361449857082) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 1157559258209747018) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 1098993765584617492) (lf 2023543) (lf 2023543))) (node (node (lf 115460667523219) (lf 6346391615862070296604) (lf 115460667523219) (lf 115460667523219)) (node (lf 135801968320663) (lf 1157516372826439688) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 9224281838754483224584) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606779068) (lf 1098976173398310938) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736230924) (lf 7822230222052832739358) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 1157560353694859278) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9224173754562449391628) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 801732000385220646) (lf 3178789) (lf 3178789))) (node (node (lf 26940786647049) (lf 9371783754641110941742) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399367) (lf 801730902282879012) (lf 14027399367) (lf 14027399367)) (node (lf 62129722466349) (lf 801718806245687310) (lf 62129722466349) (lf 62129722466349)) (lf 3244397)))) (node (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 1523886) (lf 9371864822732938641460) (lf 1523886) (lf 1523886)) (node (lf 12249124504285802504204) (lf 1157536166049300518) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1144046262788341966) (lf 891795194289242132) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 918828892453707908) (lf 9150512881256066826256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 133603213598867) (lf 9298122896727891165262) (lf 133603213598867) (lf 133603213598867)) (node (lf 133604958691475) (lf 1157559260625666158) (lf 133604958691475) (lf 133604958691475)) (node (lf 9372063017957968363702) (lf 9002749780780306956310) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118209782161559) (lf 8043564128240474112028) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 1157507577001721868) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 909804095509004300) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056881) (lf 1108019656671526938) (lf 1056881) (lf 1056881))) (node (node (lf 999903581619609750) (lf 8043708244528061857822) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105535) (lf 88520752578582) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 78067070566414) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 1125997771565662258) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770711055) (lf 8855364996966898057270) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271330887) (lf 1157540564901183538) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880243) (lf 801730896981164052) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911367) (lf 6715326495137909162008) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 9150666042126304673878) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443449557) (lf 7453160220494521352200) (lf 16443449557) (lf 16443449557)) (node (lf 2056315) (lf 9076707893861119770646) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107194376) (lf 9297996768450533867548) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856947) (lf 1157555955514064908) (lf 16845856947) (lf 16845856947)) (node (lf 1126021967399051474) (lf 76973061914636) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 9002812838871671652388) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 7379517376979811090472) (lf 95119098552453) (lf 95119098552453)) (node (lf 14228750536) (lf 1157559254720086038) (lf 14228750536) (lf 14228750536)) (node (lf 892965) (lf 747675606019424270) (lf 892965) (lf 892965)) (node (lf 3293511) (lf 9076897073632771997770) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261177481) (lf 6862891436130552741904) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 9298276005921082507318) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 1098987171535028294) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320661) (lf 1098976173398310932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 82209907356971112272592904) (lf 7600878297068635340824) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 141303216980001) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 8781388844198808289288) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052310303523002) (lf 891803990382395418) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 50031738740763) (lf 6862963501421172195358) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 801729253887852558) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 7453232280287582666764) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 9002956954059747770404) (lf 3473689) (lf 3473689))) (node (node (lf 100617059360903) (lf 9372026947921477763116) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035941177416278150) (lf 10805411866) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712081609) (lf 8781388847497343172622) (lf 16712081609) (lf 16712081609)) (lf 3342675))) (node (node (node (lf 1946296333) (lf 7600842263873569800208) (lf 1946296333) (lf 1946296333)) (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 115459526328402) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 1108019656671526932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243039678521868309) (lf 6862900449926877265948) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9076626847213796245654) (lf 1157533965012746248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 639588114242846732) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227999) (lf 108858899480602) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990895282853224588) (lf 8043600158137004769310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325087) (lf 10804740116) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 7748542315054057996300) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 9224317884044176670758) (lf 3260711) (lf 3260711))) (node (node (lf 101716168335525) (lf 8043708253324154880046) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399305) (lf 909817293339967524) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574799) (lf 9002902898769591320590) (lf 69826572574799) (lf 69826572574799)) (lf 3309935)))) (node (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 9298140896832749518900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980237) (lf 141298385125414) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 90162369609748) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 9298275985030361579536) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376486105234) (lf 9298140911126400680014) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1089990970954121427) (lf 1157560360539963508) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372058511608756486326) (lf 7453232285785140805654) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145159) (lf 8043591149838238384156) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622809) (lf 1157515273583230988) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 1107962482066096140) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 7453232293481722200100) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 7896161313535881281566) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 1157516373765963798) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 909805195020632078) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 9076707920249398837318) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989886728962057) (lf 3539327) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702695) (lf 7896161326730020814902) (lf 11879702695) (lf 11879702695)) (node (lf 131405666967755) (lf 1157559256599134258) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 90167201529876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908614) (lf 7895918115857467949080) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1098981675520925874) (lf 9372081014206750490710) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003847) (lf 801715503818293256) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 9076897045045469675542) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 972865490711134344) (lf 8043708243428550230044) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107771) (lf 1157560353560641548) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 6125057699778824273932) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 7748524313849688014884) (lf 3440913) (lf 3440913))) (node (node (lf 94569275629700) (lf 9371864816135868874792) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 1157562553255018518) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 945833992576516110) (lf 1892551) (lf 1892551)) (node (lf 3490121) (lf 1108000964973789266) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7379454313395251101828) (lf 6420178585559972954128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703017) (lf 8043708259921224646714) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 1126008769299300422) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 1126008766681628692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 9371864807339775852568) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 725157614459142152) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 7453286321284087955464) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727732019293) (lf 1098969576328445978) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537051025429) (lf 7600842271570151194654) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 909815644944941070) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 9224119711366920847372) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 1107975676206350372) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981531660455) (lf 7600869301964008489006) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120453641) (lf 134151224066074) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355549855944) (lf 6567788565847425204238) (lf 136355549855944) (lf 136355549855944)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 9297942718657935556624) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8855365009061525962828) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1157559258746617938) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537855774774) (lf 909809593067192342) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 30238650343447) (lf 7895918118056491204636) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 141296371859464) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 6567680478356856487948) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889967) (lf 945866977925742618) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 52228882915351) (lf 7527109338470707314718) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 141298384551956) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 9076707888363561631756) (lf 17114587343) (lf 17114587343)) (node (lf 3424553) (lf 1125991174495895590) (lf 3424553) (lf 3424553))) (node (node (lf 101716168335497) (lf 9371900848231422787630) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 1157555957124677668) (lf 1663051) (lf 1663051)) (node (lf 1648386740367253582) (lf 9076707889463073259534) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 9298276001523035996206) (lf 12416524453) (lf 12416524453)) (node (lf 119860593524939) (lf 1157560355171254308) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203907735759) (lf 1098956382189486094) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552868493) (lf 7896026197850478526480) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171806259) (lf 9372026965513663807564) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 141303216980076) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 6125057705276382412822) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033067543) (lf 9371657643955939688476) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639529) (lf 1107974028146950152) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 9002650696090946486284) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 115455969345562) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52228882882575) (lf 8855274911780210950174) (lf 52228882882575) (lf 52228882882575)) (node (lf 499761) (lf 130852689133588) (lf 499761) (lf 499761)) (node (lf 761945) (lf 1071933684510982156) (lf 761945) (lf 761945)) (node (lf 3162419) (lf 909824988512075826) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 12684992653) (lf 9150422830154240180278) (lf 12684992653) (lf 12684992653)) (node (lf 44535523139655) (lf 1157560355305472038) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731607728) (lf 115454224056340) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5301985295) (lf 6715317487938654404632) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 9372081009808703979598) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 630578716367486984) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125068344) (lf 801723204292198422) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7896026205551489900678) (lf 8855256896282189807644) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11585104751533025091634) (lf 891801246301208588) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003542139083) (lf 9002686724887965515788) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 9076545771971115532324) (lf 3350935) (lf 3350935))) (node (node (lf 1319069) (lf 9150566932148176764958) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 909815645481811990) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 1125977980355641358) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 945866979670638666) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261111943) (lf 7895891089861657165840) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 9298122883533751631926) (lf 12819226791) (lf 12819226791)) (node (lf 113813078204559) (lf 1157536168196784198) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 909818389160312852) (lf 8121131093) (lf 8121131093))) (node (node (lf 1187857) (lf 8043537104443686584344) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 9298276037806919712880) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 1098953083653931016) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578857147) (lf 945846087204503578) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 32437673631771) (lf 9298140883638609985564) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 1157507577135939598) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 738667311950757900) (lf 8389369933) (lf 8389369933)) (node (lf 3293461) (lf 909817291930681380) (lf 3293461) (lf 3293461))) (node (node (lf 1324087980348211239) (lf 9371765739143089799212) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 141299189956634) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 1125977980355690510) (lf 16577781959) (lf 16577781959)) (lf 3490125))) (node (node (node (lf 221197) (lf 8043492064049366286352) (lf 221197) (lf 221197)) (node (lf 7583703057) (lf 8043744288718243676218) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1071967772794011722) (lf 5436416017) (lf 5436416017)) (node (lf 1117027414004367540) (lf 1107996566926999572) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12013723795) (lf 9372026936926361485336) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 88519813054472) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 909801898767892488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792886373586534460) (lf 945853783786012698) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237020685) (lf 9371729702649489375262) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309023) (lf 141296774512654) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 8781451896792614846476) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 9076897052742051069988) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 7600896323561772761134) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270279) (lf 141304022384666) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 9076545759876487626766) (lf 8389533805) (lf 8389533805)) (lf 3490145)))) (node (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 12483674284) (lf 9371765743541136310324) (lf 12483674284) (lf 12483674284)) (node (lf 1679437) (lf 1157522971909570598) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 9076897040647423164430) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774704907479523460) (lf 9298059812248247402512) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133602810945683) (lf 8043744299713359953998) (lf 133602810945683) (lf 133602810945683)) (node (lf 118211795902611) (lf 141303753916524) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310323383) (lf 7748371183765775745046) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879251) (lf 9371720694350722990108) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 88520081440780) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 738667307118788620) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 135247849947162) (lf 1056895) (lf 1056895))) (node (node (lf 122606218043535) (lf 8043681222930297585694) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 135250735710228) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 9003083041655174840332) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326259) (lf 945853785531105330) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9371864823832450269238) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 1157533967831318578) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 135247849275412) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431687) (lf 8043483061248158040088) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025331) (lf 9150566962934502342742) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832804051) (lf 9002650693891923230728) (lf 14832804051) (lf 14832804051)) (node (lf 16712114393) (lf 7748542320551616135190) (lf 16712114393) (lf 16712114393))) (node (node (lf 31337759301641) (lf 8043618171436002656284) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325107) (lf 1157540562351046668) (lf 12819325107) (lf 12819325107)) (node (lf 138003407855819) (lf 891789696731136012) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 7748434241857140441124) (lf 3514795) (lf 3514795))) (node (node (lf 3557105701) (lf 9372080983420424912926) (lf 3557105701) (lf 3557105701)) (node (lf 13758963845) (lf 88520753250326) (lf 13758963845) (lf 13758963845)) (node (lf 1990887) (lf 675618016679084046) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 1098989367538319434) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187370117) (lf 6198808649475800924176) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583343) (lf 9371927874227233570870) (lf 16040583343) (lf 16040583343)) (node (lf 131406606491847) (lf 141300532609094) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566517) (lf 891810587452260372) (lf 8389566517) (lf 8389566517))) (node (node (lf 26939175837705) (lf 8043591147639215128600) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638307581975) (lf 141296371245064) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 7453223270889304653832) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663513274) (lf 1107975676205760538) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 50031738724379) (lf 6862945487022662680606) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 1157515273717448718) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 9224110704167666089996) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 9224281854147646013476) (lf 3326231) (lf 3326231))) (node (node (lf 100617059377319) (lf 9371864818334892130348) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151111) (lf 141300800765978) (lf 118211393151111) (lf 118211393151111)) (node (lf 16711999689) (lf 7453223274187839537166) (lf 16711999689) (lf 16711999689)) (lf 3227987))) (node (node (node (lf 614427) (lf 9371657637358869921808) (lf 614427) (lf 614427)) (node (lf 16174686383) (lf 9150566947541339553850) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 1107996569813041226) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 134148204101652) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29139004497941) (lf 6420178592157042720796) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 801729253485199368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 945830695786921992) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609204125884) (lf 1107983372787269658) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103364831715468) (lf 8043591150937750011934) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341855) (lf 1125988427059118094) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 7453376395475658784780) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 891803992932794406) (lf 3195173) (lf 3195173))) (node (node (lf 10920724719606218145800) (lf 9371864819434403758126) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 891802896977936420) (lf 14564270279) (lf 14564270279)) (node (lf 68726792233005) (lf 9002812826777043746830) (lf 68726792233005) (lf 68726792233005)) (lf 3211631)))) (node (node (node (node (lf 1351813) (lf 3473785) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 8043708256622689763380) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 945847192018108454) (lf 14027432139) (lf 14027432139)) (node (lf 1144046262788341934) (lf 909809593067159572) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7527046286980976582788) (lf 9371873810140984098832) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 837769598330101906) (lf 9371909873022863589454) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 133605361377491) (lf 1157560360137310318) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372063017957968232630) (lf 9076536757075279380502) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100615985488019) (lf 6715425576528734748700) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 88520081489932) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 76973061865484) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105599) (lf 1126034055449444378) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609742) (lf 8855364983772758523934) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548473) (lf 141297310711830) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 738668406630416398) (lf 2105567) (lf 2105567)) (node (lf 3522871) (lf 7748542346939895201862) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585063) (lf 9150512902146787754038) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197523471) (lf 97867340283954) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846315731) (lf 891802890870751252) (lf 16846315731) (lf 16846315731))) (node (node (lf 113810124955783) (lf 6862900447727854010392) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025317) (lf 9372026971011221946454) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 675614718144200712) (lf 16443482325) (lf 16443482325)) (node (lf 69827377979483) (lf 1071939182069121046) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101715094462601) (lf 9371783744745506291740) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004373065261234) (lf 1098966829160628236) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967399051466) (lf 1098955282677186572) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293449) (lf 9076599815166644076580) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 7896026211044618059816) (lf 99517145063557) (lf 99517145063557)) (node (lf 13691846788) (lf 1107974029086474262) (lf 13691846788) (lf 13691846788)) (node (lf 958501) (lf 801718802353176590) (lf 958501) (lf 958501)) (node (lf 3342663) (lf 9224480033421971603530) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261243017) (lf 7379400270195359711248) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 9372062982216054931510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 1157559257941311558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320629) (lf 909835981346619412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82209907429036952849072140) (lf 7896026202248525037592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 137449759055994) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 9002749773083725561864) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 909818389160312858) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 8043555122140730982430) (lf 6107389979) (lf 6107389979)) (node (lf 12684992669) (lf 1157522970298957838) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 7748380185467472363532) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 9076743930354720194596) (lf 3490073) (lf 3490073))) (node (node (lf 127005875364007) (lf 9298276000423524368428) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789254) (lf 17247862810) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16712081577) (lf 9002749776382260445198) (lf 16712081577) (lf 16712081577)) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 7895990169053459496976) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 9372062984415078187066) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 141301337915474) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923154006) (lf 738672804676976662) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1243039680132481045) (lf 7379409283991684235292) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9076653869361651826838) (lf 909815644542287880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 639588114645499916) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634747966) (lf 1098987168514752538) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 9150404802561591132190) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 17247191060) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 909804097791148044) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 1071947978162143270) (lf 3309863) (lf 3309863))) (node (node (lf 92919941079177) (lf 9150512897748741242926) (lf 92919941079177) (lf 92919941079177)) (node (lf 1777865) (lf 945846092506480676) (lf 1777865) (lf 1777865)) (node (lf 69826572574767) (lf 7748542316153569624078) (lf 69826572574767) (lf 69826572574767)) (lf 3342703)))) (node (node (node (node (lf 13355786375) (lf 3195259) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 9372026952319524274228) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 1071947981584711718) (lf 14027432077) (lf 14027432077)) (node (lf 13577380161132323012656) (lf 91262015455252) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43432789811215) (lf 9372080975723843518480) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376620322962) (lf 9371927887421373104206) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1089988771796639890) (lf 1157562559563251828) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2039929) (lf 7748380190965030502422) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 9371756723147742019612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 747686058225090572) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 675616911664529420) (lf 67626072629275) (lf 67626072629275)) (node (lf 3219847) (lf 7748380198661611896868) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 8043735266125826129950) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 801729254424723478) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 78072573493262) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 1098987168515063878) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 5756068777307456864272) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702671) (lf 9371900852629469298742) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300559) (lf 1107983375673507890) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 1071946878649925652) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764486) (lf 8043492068447412797464) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476296319140) (lf 9298239996915272777818) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 47834326425623) (lf 891787497707880456) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702429936701104186) (lf 747687700647411738) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 972878685320454294) (lf 9371873816738053865500) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074925) (lf 1125988426924900364) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 6567779557548658819084) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 891802893421166628) (lf 3457297) (lf 3457297))) (node (node (lf 98967322140804) (lf 7896134297435675148328) (lf 98967322140804) (lf 98967322140804)) (node (lf 1468220762757857351) (lf 90170758299674) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892519) (lf 78072573542414) (lf 1892519) (lf 1892519)) (node (lf 3539273) (lf 1099009158747635820) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7379454317793297612932) (lf 6641539514444890226704) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702993) (lf 9298086856935755857978) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 1157562556476244038) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 945866977925742612) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 7896134288639582126104) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 1157503178686709768) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 7453376393276635529224) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 1107976775717404698) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069845) (lf 8043564129339985739806) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 1157536164438687758) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 7305712370893166362636) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 1125990074984267812) (lf 3440925) (lf 3440925))) (node (node (lf 1035923583082487942) (lf 7600878309163263246382) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166964745) (lf 141303619682330) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549855912) (lf 7305658328797149446158) (lf 136355549855912) (lf 136355549855912)) (lf 3375457))) (node (node (node (lf 95117487743109) (lf 9371729694952907980816) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439284441139) (lf 9298086866831360507980) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 1108000967859552338) (lf 1728595) (lf 1728595)) (node (lf 140204444672243) (lf 945838390623027222) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47830836387863) (lf 8043492070646436053020) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639543) (lf 1071945231127920648) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 7305550241306580729868) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889919) (lf 111057922768922) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 34636696870927) (lf 7600896314765679738910) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 108862456250388) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 9224281840953506480140) (lf 14966972575) (lf 14966972575)) (node (lf 3457321) (lf 9224471006431507546150) (lf 3457321) (lf 3457321))) (node (node (lf 12416524455) (lf 8043744282121173909550) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1098968479837356068) (lf 5302231115) (lf 5302231115)) (node (lf 1648386740367253550) (lf 9224281842053018107918) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3482023))))) (node (node (node (node (node (lf 1204359) (lf 3277175) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 9372062977818008420398) (lf 11342749833) (lf 11342749833)) (node (lf 13826097355) (lf 1125990077601628196) (lf 13826097355) (lf 13826097355)) (node (lf 140203907735727) (lf 1107963581578444814) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293049477) (lf 9371765723749927010320) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816619602099) (lf 9298276018015710412876) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505580115) (lf 134151224066156) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310421719) (lf 6567779563046216957974) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1252047979033116695) (lf 7379454319987958022172) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639513) (lf 1125988426656464904) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 9076437672385918910476) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099197104318) (lf 1098993765584617498) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572614550798350) (lf 9150422816960100646942) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 141303216979988) (lf 466993) (lf 466993)) (node (lf 1056861) (lf 1098955282677858316) (lf 1056861) (lf 1056861)) (node (lf 3195187) (lf 9002920932959310135346) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 9297996782744185028662) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806791) (lf 1125991177113255974) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 7247970324) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 6862891440528599253016) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 9371909876321398472788) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 6051162634893771505672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130805) (lf 7453376400973216923670) (lf 16712130805) (lf 16712130805))) (node (node (lf 7896026205551422750854) (lf 9150404801462079504412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104751533025091610) (lf 1157533965281181708) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066955) (lf 738667307118837772) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 9224119724561060380708) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 9298140884738121613342) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 1157536164975558678) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 675618011176157198) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 9002956974950468698186) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454789) (lf 8043465042451602014224) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419407) (lf 9371909859828724056118) (lf 11745419407) (lf 11745419407)) (node (lf 131406606491851) (lf 945864784204152902) (lf 131406606491851) (lf 131406606491851)) (node (lf 8121131061) (lf 91266713174036) (lf 8121131061) (lf 8121131061))) (node (node (lf 9346855575561) (lf 7600842268271616311320) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 9372063014101892137072) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 1107960283042889736) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578660539) (lf 90167201529882) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859676187) (lf 9371927859933582409756) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 88520215707662) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 8781388846397831544844) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 8781559996377811468324) (lf 3211543) (lf 3211543))) (node (node (lf 161631296618535) (lf 8043618180232095678508) (lf 161631296618535) (lf 161631296618535)) (node (lf 113812943986823) (lf 108862456250394) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 6125057700878335901710) (lf 16577781927) (lf 16577781927)) (lf 3539279))) (node (node (node (lf 614413) (lf 8855148803294062952464) (lf 614413) (lf 614413)) (node (lf 11879702701) (lf 9298122885732774887482) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1157555959674814538) (lf 7583965201) (lf 7583965201)) (node (lf 1135041812513849524) (lf 1126010965704917012) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161207443) (lf 9372080980121890029592) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 738678858701897736) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 9002920909869565952008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 97863783039002) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 6862999530218191224862) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 1157555955648282638) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 9002812825677532119052) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 9224471005331995918372) (lf 3490079) (lf 3490079))) (node (node (lf 26940786663433) (lf 8043618181331607306286) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646791) (lf 1157516374705487908) (lf 1646791) (lf 1646791)) (node (lf 68727060930637) (lf 7453286324582622838798) (lf 68727060930637) (lf 68727060930637)) (lf 3514795)))) (node (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 1425580) (lf 8043618184630142189620) (lf 1425580) (lf 1425580)) (node (lf 59928551710733) (lf 891803996489564198) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407143362735) (lf 9224470993237368012814) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 918820095555379332) (lf 9371864802941729341456) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619585683) (lf 8855401038958056620110) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361361107) (lf 137449758998636) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310192311) (lf 738672809508896790) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171548823) (lf 6715398554930970476572) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622839) (lf 141296639574028) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 747674506507747340) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 137447141638170) (lf 1056893) (lf 1056893))) (node (node (lf 122608365592727) (lf 9371864810638310735902) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564849) (lf 141303753916436) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 9076897039547911536652) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 1098976173398786098) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189316623) (lf 7896134305132256542774) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 909824992068845618) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846348531) (lf 137447140966420) (lf 16846348531) (lf 16846348531))) (node (node (lf 96217938927759) (lf 6198817661073102192664) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996995749) (lf 9298140915524447191126) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206611) (lf 74768535683080) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114361) (lf 909809595349286934) (lf 16712114361) (lf 16712114361))) (node (node (lf 84628054252200188107210772) (lf 8855274910680699322396) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001528610995) (lf 141296640294924) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956933029675210) (lf 909804095509053452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 801730900873592868) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447624741) (lf 7600842277067709333544) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14295834757) (lf 141297311383574) (lf 14295834757) (lf 14295834757)) (node (lf 1982694) (lf 9002686725987477143566) (lf 1982694) (lf 1982694)) (node (lf 3227975) (lf 1107996566927278154) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001391241) (lf 6641530507245635469328) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040452239) (lf 9150666024534118629430) (lf 16040452239) (lf 16040452239)) (node (lf 122609439662223) (lf 1071965573770756166) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727329169461) (lf 909824986230177812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361882121) (lf 9297969744653746339864) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 88520216551438) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 7748371176069194350600) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663316666) (lf 1125990074983677978) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 3959676955) (lf 7379454321087469649950) (lf 3959676955) (lf 3959676955)) (node (lf 12685058221) (lf 747686058359308302) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 6567788564747913576460) (lf 16980353243) (lf 16980353243)) (node (lf 3408153) (lf 945846088949710884) (lf 3408153) (lf 3408153))) (node (node (lf 96218610196615) (lf 9371873825534146887724) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575865450695) (lf 115459526115354) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16711999657) (lf 7748371179367729233934) (lf 16711999657) (lf 16711999657)) (lf 3277139))) (node (node (node (lf 1197998184555724812) (lf 8043537100045640073232) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 11879686313) (lf 9298140900131284402234) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1157560357721391178) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 135247849947156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46731190542357) (lf 6641539521041959993372) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1157522969896304648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1098953083654602760) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 1125997771565187098) (lf 2089087) (lf 2089087))) (node (node (lf 120958896832669) (lf 7600878300367170224158) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819325111) (lf 1157562552718147598) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 891789699281633292) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 909818391442309158) (lf 3211559) (lf 3211559))) (node (node (lf 10920724719606218129416) (lf 7822347324439237607470) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512009) (lf 909817289648668705) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314162220) (lf 9076599803072016171022) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3244399)))) (node (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8043744285419708792884) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1157540564095877158) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788145326) (lf 82470620020756) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1171471) (lf 9371927853336512643088) (lf 1171471) (lf 1171471)) (node (lf 1089973376620331187) (lf 8855419053356566134862) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410953375891) (lf 1157562559160598638) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 9224110709665224228886) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118208171532435) (lf 7379508363183486566428) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 141296639623180) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 1071933684510261260) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 6567788577942053109796) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843072142) (lf 9150512888952648220702) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 1157515274254319638) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 747675606019375118) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 909835983628353606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972293469110281) (lf 3473791) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 61026049777679) (lf 9298086854736732602422) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 141299190431794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 909817289648668692) (lf 16846315699) (lf 16846315699))) (node (node (lf 113811198697607) (lf 7379409281792660979736) (lf 113811198697607) (lf 113811198697607)) (node (lf 846777897163571364) (lf 9298276023513268551766) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1098999269854716114) (lf 9002686722688942260232) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979451) (lf 1098960780235997206) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280507017) (lf 8043681221830785957916) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 1157559254048997388) (lf 4094124085) (lf 4094124085)) (node (lf 1126020867820241098) (lf 1107962482066145292) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3391755) (lf 9224173767756588924964) (lf 3391755) (lf 3391755))) (node (node (lf 99517413499013) (lf 9371765736944066543656) (lf 99517413499013) (lf 99517413499013)) (node (lf 14228717700) (lf 1157560354231730198) (lf 14228717700) (lf 14228717700)) (node (lf 1958119) (lf 891790796242763790) (lf 1958119) (lf 1958119)) (node (lf 3424585) (lf 1071972167417954386) (lf 3424585) (lf 3424585)))) (node (node (node (lf 6198790635083801870468) (lf 8043483056850111528976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 9372080996614564446262) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 1107994370789785670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 108858899480596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 9371765728147973521432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 725156514947497992) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 9076536749378697986056) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084845) (lf 945847186716147738) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 6862972508620426952734) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 891801246435426318) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 747674511205515276) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 9224317882944665042980) (lf 3522841) (lf 3522841))) (node (node (lf 127005338427527) (lf 9372080991117006307372) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575865442438) (lf 130852689133594) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16174882985) (lf 9076536752677232869390) (lf 16174882985) (lf 16174882985)) (lf 3424597))) (node (node (node (lf 42333143965709) (lf 8855220860888101011472) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9372026963314640552008) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 1157555960211685458) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537923153974) (lf 747680004065935382) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1243039680132513813) (lf 7600770212876601507868) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9076653868811560468630) (lf 945844441561317384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 6051171644292049518604) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 1107994367903711258) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 17044242358287) (lf 9371765731446508404766) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 90170758299668) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 8781559983183671934988) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 1098969576329019430) (lf 3326247) (lf 3326247))) (node (node (lf 11342766245) (lf 9298086850338686091310) (lf 11342766245) (lf 11342766245)) (node (lf 14564270217) (lf 1157540563961659428) (lf 14564270217) (lf 14564270217)) (node (lf 62129856700463) (lf 909805197302775822) (lf 62129856700463) (lf 62129856700463)) (lf 3408241)))) (node (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 11879686285) (lf 9372080995515052818484) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 1157555957258895398) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161132188794928) (lf 97859890528276) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863553039) (lf 5829873772398985314328) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 9372026966613175435342) (lf 1482805) (lf 1482805)) (node (lf 1089990970819895442) (lf 1126035157578367094) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710259515448) (lf 747680008763654166) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7895918115861830975622) (lf 7527091322972686172188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 67624059232283) (lf 1157516373094875148) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357895706) (lf 6051207673089068548108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 747687705345048612) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 8043744273325080887326) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 1157522970835828758) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 1071934784021889038) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 1107994367904022598) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110510650499207) (lf 5829855753602429288464) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040468655) (lf 8043744286519220420662) (lf 16040468655) (lf 16040468655)) (node (lf 114912858267791) (lf 1157560356110778418) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389599349) (lf 1098968476816801812) (lf 8389599349) (lf 8389599349))) (node (node (lf 927837190414786694) (lf 6862945483724127797272) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675319574692) (lf 9372026973210245202010) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 909801896485797896) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702428837122097210) (lf 801730896981164058) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7969822190145161576584) (lf 8043744272225569259548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074909) (lf 1157562552583929868) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 7305649320498383061004) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 9002902910864219226148) (lf 3490065) (lf 3490065))) (node (node (lf 98967590576260) (lf 9371909852132142661672) (lf 98967590576260) (lf 98967590576260)) (node (lf 179225630408775) (lf 91270269943834) (lf 179225630408775) (lf 179225630408775)) (node (lf 16577847527) (lf 1071934784021938190) (lf 16577847527) (lf 16577847527)) (node (lf 3195211) (lf 1108019656671527020) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7379454317793767399558) (lf 6715326490739862650896) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703085) (lf 9371873833230728282170) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 1157540566511796298) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 111057922768916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 7896161310237346398232) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841239) (lf 141296371138568) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 891787500258377736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 1125991174495322138) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025421) (lf 8855220868584682405918) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 945844441963970574) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 7453286323483111211020) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 9003083054849314373668) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981128999046) (lf 7896026214343152943150) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12101460473106039095304) (lf 135250735710234) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 131956832010408) (lf 7453232281387094294542) (lf 131956832010408) (lf 131956832010408)) (lf 3408225))) (node (node (node (lf 112709673787525) (lf 7379508356586416799760) (lf 112709673787525) (lf 112709673787525)) (node (lf 1378133375436881971) (lf 9371900864724097204300) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033618231379) (lf 1157560358258262098) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 82470620053526) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447000599) (lf 8855148809891132719132) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 1157555955245629448) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 7453124193896525578252) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388927) (lf 1071967769371164698) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 52228882915343) (lf 7822257243650597011486) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 141300532297748) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 945832894810177548) (lf 17114587295) (lf 17114587295)) (node (lf 3506473) (lf 7453376416366379712562) (lf 3506473) (lf 3506473))) (node (node (lf 11342766217) (lf 9150548926545760272430) (lf 11342766217) (lf 11342766217)) (node (lf 6107553867) (lf 1157559255659610148) (lf 6107553867) (lf 6107553867)) (node (lf 1648379043718479918) (lf 945833994321805326) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3506545))))) (node (node (node (node (node (lf 9798992004) (lf 3309943) (lf 9798992004) (lf 9798992004)) (node (lf 6789194545579406164104) (lf 9372080992216517935150) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14631403723) (lf 1157562554194542628) (lf 14631403723) (lf 14631403723)) (node (lf 132507191861423) (lf 1125977980356362254) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 112711552835717) (lf 8043618164838932889616) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617462112403) (lf 9372062994310682837068) (lf 100617462112403) (lf 100617462112403)) (node (lf 185823505596499) (lf 141303619682412) (lf 185823505596499) (lf 185823505596499)) (node (lf 135805995245751) (lf 7305649325995941199894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421443301523) (lf 8043537106642709839900) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 725157614727577612) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 9224011624975863758860) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 130849266565146) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 86441664369572614550765582) (lf 9297996769550045495326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 134151224066068) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 1107962482066817036) (lf 1056857) (lf 1056857)) (node (lf 3277107) (lf 9076707909254282559538) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 9371846809433940754486) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 1157562554328760358) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846332147) (lf 130849265893396) (lf 16846332147) (lf 16846332147))) (node (node (lf 87420906365063) (lf 7379400274593406222360) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 9372026969911710318676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262711230484) (lf 9002641686692668473352) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16712130777) (lf 891795196839772182) (lf 16712130777) (lf 16712130777))) (node (node (lf 1253401) (lf 9371765730346996776988) (lf 1253401) (lf 1253401)) (node (lf 12685107379) (lf 909815644810723340) (lf 12685107379) (lf 12685107379)) (node (lf 138003676356819) (lf 747674506507796492) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 7305712384087305895972) (lf 3449251) (lf 3449251))) (node (node (lf 1319057) (lf 9371927861033094037534) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 945844442500841494) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 6051207674188580175886) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 9076743951245441122378) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499205) (lf 9371630615761105649680) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452263) (lf 9150566945342316298294) (lf 16040452263) (lf 16040452263)) (node (lf 122609439694991) (lf 1157540566243360838) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 1071947978161569812) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854093) (lf 6715425574329711493144) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258023) (lf 9372081028500401651824) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 1125974681820807176) (lf 135804250415303) (lf 135804250415303)) (node (lf 138005018534075) (lf 1071946878649925658) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3959660571) (lf 9372026939125384740892) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 141296773840910) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 9002749775282748817420) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 9002920925262728740900) (lf 3277079) (lf 3277079))) (node (node (lf 161631833489447) (lf 7600977387255553949740) (lf 161631833489447) (lf 161631833489447)) (node (lf 118210990497927) (lf 141300532297754) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 6567779558648170446862) (lf 15503777959) (lf 15503777959)) (lf 3162451))) (node (node (node (lf 221199) (lf 9150296708473952649232) (lf 221199) (lf 221199)) (node (lf 11879702697) (lf 9371909862027747311674) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 1098989370558283850) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 115455969345556) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14161436819) (lf 6198817663272125448220) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 747686057956655112) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 9076707886164538376200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 1071954575231434778) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280076) (lf 7379508364282998194206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 1107974028549603342) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 9076599801972504543244) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 9224480012531250675748) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174537) (lf 9297996778346138517550) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 801730904430362660) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 7748434229762512535566) (lf 68727060930605) (lf 68727060930605)) (lf 3539297)))) (node (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 1523884) (lf 7822338320538517733428) (lf 1523884) (lf 1523884)) (node (lf 12249052440094493458444) (lf 1157533967026012198) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203773255855) (lf 738672804676943892) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 918828891648401540) (lf 7896134284241535614992) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213631667) (lf 9150548944137946316878) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410819158163) (lf 141304022384748) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957968363734) (lf 8781388851895389683734) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118207768879239) (lf 7379481341585722294300) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622761) (lf 725162012774154252) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905995) (lf 801717702841499660) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 1099009158747635738) (lf 1056889) (lf 1056889))) (node (node (lf 855771900802154638) (lf 7896134291938117009438) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564833) (lf 137449758998548) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 9224470992137856385036) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 1107983372787744818) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060967) (lf 8043708257722201391158) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 1157536166854606898) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880275) (lf 747687700647411732) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198713999) (lf 6641539518842936737816) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460787) (lf 9371927891819419615318) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443416787) (lf 675614712641273864) (lf 16443416787) (lf 16443416787)) (node (lf 9445854497302812229816) (lf 9002920917566147346454) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107210760) (lf 9150422815860589019164) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 1071945231396356108) (lf 16845889723) (lf 16845889723)) (node (lf 999920078253867210) (lf 945832893064888332) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 8781451909986754379812) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 7379508369780556333096) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867525) (lf 1157555956185153558) (lf 14295867525) (lf 14295867525)) (node (lf 958573) (lf 738668406630465550) (lf 958573) (lf 958573)) (node (lf 3260743) (lf 1126010965705195594) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110511187435657) (lf 6715317483540607893520) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105872015) (lf 9372026953419035902006) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 1157555959406379078) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 97863783038996) (lf 7852433461) (lf 7852433461))) (node (node (lf 82208726765350394861289480) (lf 7379517368183718068248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407855638) (lf 17247862817) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 738665112927502344) (lf 122609976631447) (lf 122609976631447)) (node (lf 1135045111048782010) (lf 801731996492808218) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 6107160603) (lf 8043537107742221467678) (lf 6107160603) (lf 6107160603)) (node (lf 12685058205) (lf 1157516373229092878) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 7305658327697637818380) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 8781596025174830497828) (lf 3424537) (lf 3424537))) (node (node (lf 127005875314855) (lf 9298140892434703007788) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583378350214) (lf 141301337702426) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15503794345) (lf 738668411462385678) (lf 15503794345) (lf 15503794345)) (lf 3293523))) (node (node (node (lf 1155085) (lf 9371720687753653223440) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 9371927876426256826426) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1157562556744679498) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 137447141638164) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801155093) (lf 6715326497336932417564) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 891801246032773128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 1125974681821478920) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 909835981346619418) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 990895282853224588) (lf 7896026205547059920926) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 141297310679060) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 9002902897670079692812) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 945847188461338662) (lf 3227943) (lf 3227943))) (node (node (lf 97318121824421) (lf 7896134300734210031662) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712329) (lf 909817295487451172) (lf 1712329) (lf 1712329)) (node (lf 1957999) (lf 891790798793261070) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 11068316686594672459788) (lf 9371909858729212428340) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738507) (lf 91270270517286) (lf 14832738507) (lf 14832738507)) (node (lf 1144045712428351662) (lf 1098960780235292692) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2080514063) (lf 9372026932528314974224) (lf 2080514063) (lf 2080514063)) (node (lf 1089971177462849682) (lf 9150566958536455831630) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133605361344659) (lf 1108019659557224564) (lf 133605361344659) (lf 133605361344659)) (node (lf 9372063017957162926262) (lf 7305658333195195957270) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782210711) (lf 7822230220953321111580) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 738678858970333196) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 1098955282677137420) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 7305658340891777351716) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 9371873817837565493278) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 747686058896179222) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 801718802353127438) (lf 1810649) (lf 1810649)) (node (lf 3506491) (lf 9002920943954426413126) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188989885655154697) (lf 3506559) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 61027123585039) (lf 9371873831031705026614) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858300615) (lf 1157555958064201778) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 945846087204503572) (lf 16309182643) (lf 16309182643))) (node (node (lf 113811198828687) (lf 7600770210677578252312) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 9372062999808240975958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 738665108095582216) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 1107967979624955926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 828750302635278472) (lf 9371864809538799108124) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124061) (lf 1107974028415385612) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967331868874) (lf 1125976880844062732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408145) (lf 7453376408669798318116) (lf 3408145) (lf 3408145))) (node (node (lf 98967590600869) (lf 8043618178033072422952) (lf 98967590600869) (lf 98967590600869)) (node (lf 14228750468) (lf 1125988427595989014) (lf 14228750468) (lf 14228750468)) (node (lf 2023655) (lf 909805195020681230) (lf 2023655) (lf 2023655)) (node (lf 3457353) (lf 1098993765584830546) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7379382255801213173892) (lf 9371648630159615164432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703087) (lf 8043681238323460374586) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 1157560357452955718) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576181) (lf 1098987168514752532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 8043618169236979400728) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 1157502079175065608) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 9224110701968642834440) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084829) (lf 91266713174042) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15944730714125) (lf 7379481342685233922078) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1157533965415399438) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 9002758782482003574796) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 1071946878650515492) (lf 3375389) (lf 3375389))) (node (node (lf 819750800968704134) (lf 7379508373079091216430) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 141303216979994) (lf 1646665) (lf 1646665)) (node (lf 16711753897) (lf 9224110705267177717774) (lf 16711753897) (lf 16711753897)) (lf 3391835))) (node (node (node (lf 42334217707533) (lf 9150368766067990708240) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 9372081006510169096264) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 1098993768604794962) (lf 14027399313) (lf 14027399313)) (node (lf 1684412239320891446) (lf 801723200399687702) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1237015) (lf 7822131141761518780444) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 88519813726216) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 6124958620587021942796) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186097745982) (lf 1126008766681628698) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34636696870935) (lf 7379535385880762466334) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 91270269943828) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 9002920912068589207564) (lf 14967038111) (lf 14967038111)) (node (lf 3408169) (lf 1107976775717978150) (lf 3408169) (lf 3408169))) (node (node (lf 11879653543) (lf 9371873826633658515502) (lf 11879653543) (lf 11879653543)) (node (lf 1646729) (lf 141298250907684) (lf 1646729) (lf 1646729)) (node (lf 69826438094895) (lf 9002920913168100835342) (lf 69826438094895) (lf 69826438094895)) (lf 3441009)))) (node (node (node (node (lf 11208351879) (lf 3244411) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 7896044233139708969014) (lf 12684992677) (lf 12684992677)) (node (lf 990906280989769868) (lf 1157559255793827878) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175194321) (lf 108856348983316) (lf 16175194321) (lf 16175194321))) (node (node (lf 3154370575) (lf 6198808653873847435288) (lf 3154370575) (lf 3154370575)) (node (lf 29140480991253) (lf 9298276019115222040654) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970954113170) (lf 1157562559697469558) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 113643749955258445950812216) (lf 9002758787979561713686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7896026205551489900690) (lf 7896026204447548293148) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 67624193450011) (lf 801729253753634828) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439179) (lf 6124994649384040972300) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 8781397866791225835556) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 9371909846634584522782) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 891801246972297238) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 1098956382188765198) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 1126008766681940038) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001325703) (lf 6862873421732043227152) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524477583) (lf 8855401025763917086774) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 1157562555134066738) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867093) (lf 1107975676205760532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354318991) (lf 7379454317788934766616) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 9372063002007264231514) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 945830694041632776) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702429936633724986) (lf 891802890870751258) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 972878685320454280) (lf 8855419025868775440412) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107765) (lf 88520215658510) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 7453223273088327909388) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 9224263839749136498724) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 9372026945722454507560) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 141298384551962) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040911047) (lf 1098956382188814350) (lf 16040911047) (lf 16040911047)) (node (lf 3391821) (lf 1126034055449444460) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7379454317793767399556) (lf 6862900443329807499280) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288670225) (lf 8043735281518988918842) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 111061479817290) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863572) (lf 1071967769371164692) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674638256168252850312) (lf 8043744270026546003992) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 100617327796375) (lf 725162012505718792) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 9002902895471056437256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 891810587452260378) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 9150368773764572102686) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 1157540562485264398) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 7748434228663000907788) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 9076870031144286797860) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981531652230) (lf 9150404811357684154414) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477229061658451976) (lf 141303753916442) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 136354878521512) (lf 747675610717143054) (lf 136354878521512) (lf 136354878521512)) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 7822230214356251344912) (lf 95118293082253) (lf 95118293082253)) (node (lf 168228903354419) (lf 8855419052257054507084) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846528083) (lf 1126015366369067090) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672215) (lf 1098960780235325462) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447049751) (lf 9150296715071022415900) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 1098966828892192776) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 7748272099076415275020) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106334) (lf 1098989367538040858) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 52231030431771) (lf 7896044219945569435678) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 115459526115348) (lf 516153) (lf 516153)) (node (lf 778329) (lf 9002956940865608237068) (lf 778329) (lf 778329)) (node (lf 3391789) (lf 891810590002561074) (lf 3391789) (lf 3391789))) (node (node (lf 11879653541) (lf 9371909855430677545006) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360290627659) (lf 1107975679092113444) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1648386740299874350) (lf 9002956941965119864846) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p33133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ce28c89e0a0630e8c1cc8013205f0044114502d8b4a0e941d1808301b93fa63178fe884fb1c54389827d205718d4814c3310d953f267e483bca04f1f643d847238eea121c39187d0a04b005405d50118e461dd238fc77507821c6e39187b284fb09f40df87190e2e1c54389859b0b261c7c31685bd0d921b2c7f486110d1e1a44285831b0a5e108425b82c10882404414190170f0a311c38d901f8f560f02808cc3112e630aa48ed01103911c7e13e87190e2628dc48e827d0e321c54389871f0d9a1b2418d85ab0c2608ac126901f201f0b1c80786449fb31c6438b85d90bb60f5c0f083bd038a3f263d887d90ee51c7e210891d037e0e441cf82ed04fa142c7ec852b0892110438f8fc9203f2f7c0338b68a03316d42ec4fc98e321c5c38a8713058e406438d878505060c6c36585ab0c2608ac0e487730e421ec47e483bca0331c6438b876d0f56071c1de878783c20f5c2f0471f84fa1c6438b8c4718ae0b1c38f86450f0a1c6c2da85db0eda405238fc7150e260c6c36586270422314c115878703921c7c3b84fd984fa166c2c98a4b0a5d247613e891d1f9b189c5234a4d90320f02525c633148f16d42d64a378b6a18424f0c4b912e70f04492c48710331eac23ec81d0f9109f638a871304fa1b3436485ab0c4e18b431986351f9a0c6c23e87cf0e421e2440c85af1916191461a481998723264322c2c7050511f623e864518720b1c64c464590320b1c80c447d863619141c881bf073e0bb480d847d090625cc492881892e7407c643492585061e1438d88010c8619da23ec399037e166c1d289e1080e102420c816f124a11f47ec8bda924b1c5c3898a470cd6292a23ec7190e2e0e8c1c8847d146e19ac52689250be605144ef8973016e094a51bc7130b42166c25a8a3a93c31c6438a8713204a40843358a4b149e28dc52a85f513c208244e185e718c2145c5e95025896e16942c9845108aa00847fc4645837e0e441cf82ed186e31d46488c93058e0a0c3c287890e361c8440087cf0c8a12dc25c84bd189e2ebc811c0251ff30f941e9464598ea324c38c87170e2a16842c98677090618fc52185d907ca137213ec27d0c8a16b4313863512393f7631a85ac9643004420c83b68c8b1c5438985ab0d960cc413e8645123b30e440cc5af1869191648e827d0a1616ac38a87170cc20e645e18c31073e0ad4322822b164208323a0c8190e8119162d587150e2e197c2508bc3090a004c3e4871b0eda2c840e281e1037109f648e850b0e2a1c4c7ee85ab0d960c6c3228ff91ffe31e413e82c70b6e31f213ec5ab0e2a1c5c330829d04f209f43c2871b0eda1eac2db9022946317dc2f98a30a04706fc1cf839105da408a7ffc5ab0e2e1c547ff8487090a128432f85b7193212e42dc8c529fff16ac38b87150f9e1c843c4828305020b1c14e86610b6e32627fcc7170e2a31d4648865f0cc2128414e8a028c8b0c6c28590250c8a16dc2dc8c93189e2b0e1638a9f8972405a542c6410c7e280e14090070909274e3ec87ce8c8b166c2c9852f0636409428586450f121c843e7848509421c6438b87150e2616bc2d986430c922b0c5648bf70be2004c54f889988020eda322c3910636166c2c9852f037e1c6438b87150e260e8c1408fff0c9619145618ac90be617c45018a9f0412094c057840113a6226454280770bd22cb47fc8bf68f9b1fbc3e6502598ea16dc13c81bf073e0e441768c7d058e0a0c3c2871b0eda1eac811c7190e2e1c4c2dc8c47038e07240f085e107ae0ef42fa85f7149d3f7648e85ad0c4e18b47ee8fcca0431c6438b871314a629342f88a32a03b0f942ec4fdda03a3f7464381bf04f20e441cf82ed203f326438c87170e2a16842c985d907ca137462984b9147e178c5214fdda03a06fc13c8391073e0bb428587190e2e1e1c38f87711fb940560f081c68f0f1c5c38a87870f9a09fc80a8484a03b0b1c80dcc99203316bc6455017890e0a0c803c7cf0fb21e22802c23503912476319891d0b593fb640e87849fd700440034fe98e2e1c4c1cf83910d1e1a4426a82ea923b1c5438986330d9614ac198891d178601ac6174c6982ae03d248ec6330a563fac7f68fe90c6614ac38a87130d960cc47f581bf1fda4014803839f072216dc176859b0b4a107c1cc83a502de16bc5ed8c69166a2e24206815712394056323864d14a1404e0e390118eda1c6c3c282829fd30b0416382c51fd218cc38b87130d2613542d78bb09fd71c5c38a8feaa01f0724806cfc70f09402e13f87850e361db40e35009858a2ed2803c7170e2a0e7c1cc800f044206f47f582b8a00b400c2d785b117f93fb67f68c608ed320643b44ff98b360e941cc800f04423fe2801c7170e2a0e7c1cc9001856a19827ffc2a105013ff63f787869ff700f406f4ff982da02427fbc5b719253fd63388a049fe719bc5504ff18e2e1c5415886609fdf00840034fed80d62f4a7f5c4af0cbd012e025813e838707840e14fe98b5e32627f3c5af17593f967ea8c529fc7038c7f0c01d000d3f7e00a80069fbb071c0f085da9fb720743d54fd98b5e2f4a7ebcbd718ca145c63a4fd58b5e312a7e9c7170e2a27644f9864113e93f4654d85f315293f3e34782e309bd3f3663c85af18e53f2e1df8fc987ae17627e3c81d0ed93f1621583c09f871c6438982470c252c8611080631641) (ReplayFast.packedGroup 6 0x2a1c38a8a890e320e7c1c8829d0c82293c6438ff10cc230d42d586250bb6322c0fa8a27944e3062527c7130e2a2a2438c85e3150528ee13c839f072216ec2db8c1f1932289e1768a0b858e02224e1c7170e262a1c38a8a89073e0e6431d8641057e28424dac759104a1d3248dc7290ff123561cf83990c760afa442c009045105560aa82130bce01cc0498b2c8f6f1a8c29fc3df10261fec3db441181de03b448d42198b6e1a42056c0ad140d022638c87170e2a1c4c3848a55149e294c0448a2708c213c44da89c304ba179c30e87f70e4e1ed41ef821900de1c4c20888d50112289c2d283a5074600ac01780e1110908663898719149e022451384610e2e294c38a8a55136a270c2f3870904ba18743fa87250efe14fc643864114160d0c1cf8399043228ae0d482be936b1c4c29f871714a6022438a8a55073e0e644da864114160afc38c8717035e17824dac7130e2e294c20888d5060a14fc38c8a4f0112289c27884610e2a29543848c870d4617944098a2b0e521edc1ef8713082223540448a27005600bc8538884882314fc4da84110b42166c1d2839f096a04ec851903101ca001a4dac53f0e261c64527871714a61c5452a85a1074a0e7c1cc89c30bce321c3208a0b057e04fc493c00d040a06e229fc7130e32293c38b8089144e118438a8a550e12166c31d85d90b56198429f89c304ba179c1a1861d0fea1c9441186e30a8e0d3c493453f8e2e1c5438c80890bb216ac33085bb0bc218ec38983a3073e0e6484b81af005608a4004853f11aa25d415a453f80de1c4c38c8a4f0e2e294c0448a2709e2118438483050d46203c393853f033a1ce4493807f110a098c06b453f80de1c4c38c8a4f0e2e294c0448a2709e21c5452a8709215a14fc2f28885010628aa4bac5a1074a0e7c09d90a30f83038c00344118e261c5c52980890e2a295451d863f076a004459a87190e2e1c5432f85ab0bb10e0e38b8715073e0e64333865f076e18ac00982b481131c4c38c8a4f011228ac22e871514aa17942a1871714a61c241cf839912ea01bc20887bf0f821c9439487f5105218741c1825d04c21b8c4e189b50c76190450581af057d25d6389808914562f6c01585a5074a0e8c07090b3110902260448975190e0ea438987170e2a16842c9865f0c4a18a46458c7307ca312c26e84b9148942a631485ac92eb1c4c38b8a530e2a295431f83a9147514fe38a871314aa0d142a38719149e1194131819f0e2e294c38483a50d46203440787250e4e1d6439c87df02ce034c2c5817d012a42544ba40898e261c64527871514aa179c4e190a917b600ac38b8a530e1216842cd83a5073e0e641d48a3b0c7e13b429f86a3101a1c943e984a7027e23540768088a1671c4c38c8a4f0e2a29542f28b2d00ea42844934bdba15242dc5ed50a98e261c5c52985a1074a0e7c18290bb21512f6e389871714a628ec276871514aa18fc38c8a4f216a179451585e713861c241d183990d46203c393873907ee429c580888504c6199c32f90b30b562f6c11450b380de020c442819f216542ee1818305136a014c46a50b9897e291285bc7130e32293c38a8a55075228ac2f290b587ee2be2859c46501ad42c628d8c5ca15f098c232861c867f0cfc37140898112249a856c3450a8e1a8c371880d2157209441150a9827e2352853c5a5074a0e8c04180e0a14b1cb43aa4bdb835e176a59ac7130732166c1d28171124e2cd45c4815717b5428e2d083a5073e04ec00b813ea143166c1d2839902e1427e1cc839104fa0cca84ecc5b085632527f8c62b1fe11dd66258c1907460e7c1cc8391003a00540548bad15f241a42d08593073e0e4433484bf059a139417988d30392220c017871b8eea1c6c1df509b8a2a121284cc7130af216a284bc26d035e081a83cc5930e2641e284ac3910b26064a83ac58b20ea1f7a849c58b0dea20bc3ed434f869e42460d1816ca11f203c350508d8f560efa83ec4690ada422483e85a9080213fc1db508b8c5a0bba844c5490a960eda843c79d070d41f6234907d0b514216200841ea107081c840c5bb03bd41b68368386a0a71a4c82986910c5e001c1e384dea0ff1894348507d87c6114a83dc3c5000d41e630984568d271a4c2d58696a0ef1cb43f34fed83960baa3a2cfed0e8941d635090738e4e203a838c387042e1e74412877ea0df068c2ab8089811205ba3f1c8250fa51f0e39587e30b151e062a185eb043210443c087e50f8541b63cd882f906220ba835c4010a5d301e40e874496333d5428b8f4a865b0cb416d863505352c5e58c8b17074d30166028c07074d41a60d290550b420e9a3c7c5d70cbd1d6e0b482a70eb620443c750678c5a16b2832c6270b59418e0d7834d056d41861a6826d074d04de0d28136a0bf2ddc5bc83a6a0bb16bc7b4505b8b7616b282ccf650b5e3d6a23ec47d0e89415e2d78f42a0ab069409e418f83420dc40c750538b8a170c01480068e471c8c0e2505188fa1db2827c5af1ac1249625d8925077d41362de85ac8f2b20c43ca504b86620842824c8250eb1411e388861b208b0e1c3fc87fb0f41410e3e5881f9006207a820c3e5079940fe110808aa07b18c42d6503b8ee21d1e3f78746a073166c2c983a5072214c4072819093d71c6438a8713140e28042f289eaa06f166c2c980e70a6140d600b800d000d)) (q (ReplayFast.packedGroup 6 0x34c218842b0e762d6c39484190fc201442a1858a878f1c6438983a3072207343088252854f001400087190e261c5c2c983a5072200940108195135216e41e385d9156641ec07d8a9d01362d0a10bc7130e32225c00280012142238c0ce806f137e00b412f82170f1a0a9c393873901ae033c22d8095153a41ec85942a784be00b438987170e322b1418284f5033a1c243a78779101e04bc07b82a703d61a840df8669216d0a9e00280010e321c4c2c983a5072241ec0108a9d15b6065404d89a8842f1c4c38c8897137e097c85088e3005a1c5c562830509ea06740378709002a005c00d8019042e035c39c87270e9e203c153812e842f1c4c38c87170b4a164c22d8a9d08ae16d42ed41558e261c6444b800500021c5c56290a111c60c1427a819d0e12055410b845f08b6118c0288a9d14ea41ec85f89bf005a04c456e8753002e00643bf50bf80021c64389800520f616942c980432166173c05a84190c2611420aac7130e2e1c6456290a111c60c1427a819d0e12095412f825b140226fc4e881cd02aa04c456e8753002e006c3bfc72b16de2054153d0b70cd21a8210bc7130e32225c0008717158a4284471830509ea01bc38a8ac707460e7c85d802b005e00b453a89bf2182081c0aa89d1011e085c31f83a9154d085e38a87130e322b1c1a181a90e2e2b1485088e3060a13d403787090d462034392877f042d0556015839f07461c4c38c802d137e430410381a90e2e2b1418284f50e2a2b1c38490bf212e286c3208155054d430638c87130b260e941c8801f004607345a08195140202644d450bf8e2a1c4c38c8ac70b360e941cc8345217b05b44a350bb833a04c406b874f10221ce285bc7190e2616842c9839f0722139417990b5956603f404443cb8a362af21e3c7190e2616941d283a30796006c1e38a9d01be29d444b802f01362b6a859c7130e3216941d183a501be225c2c9845b08be2a74028841908a542868518c87214242b607b87190e261c545638717158a1c240838c730216042407180e51352251c55980890d2613a433782fb06c62f7c63e8c3d028a050c5428a710d3e427c40b82d10e5a1e4a850d009000d20c64188790a01316841d2839f001204fa643c3a5073e168409d4bf7902a2f6e3f2875297a7151c2c54bb1803e001a0b4c34502d10cfe320833e938730e460f839f0722270c5d84bad983e2ec41cf839105e63264166808893870bac4e14b818e9e20443ef4af98e521cea567c8310ebd2b2e33c8a878f0a200640e88009507120c803827e8bd71c5c38985c30d2117a638c87150e2617ac2f48ac6944f30d4645839f0722289a53ec0e1112d28463378ab293971c5c38a8713159219bc55c45e98bd227524dcca070bea2a8a2f5c7190e2617aa4c6c3a3073e0e641c88019004641a246ccc3d2012308a3c6c7190e2e17822f5c5e50bd627420c0c33304210556351878d104a2032028c7190e262a0c38a8a890bc6055461a805117ee1c4c0c08a11053e2e020c0c39f07320ad20aac155030222361fb83b28dbb1c6438b85bb03fa176a0c0c18102aa1f0457c871307460e7c1cc8391175a41a446c8129170106064e586dd0046007c0c046dd95f201445fb871307460e7c4dc41818e321c4c54185a507460e9406f888d04c61c24232861d0ff21ca43f087a10fee1c9c4078b63159e1c5c54387151512164c1cf839907222eb4834819511b2263427a830503060604351858b0dba0e1a4e5c7130b260e941c88017002a2eb45b18195131a05d45e949b9840e30640f189b893870b1404449378e26428449b871915061c5454483990746014411489cb0bce2cb45c0815717a5055602887130e2a2a2438c8a830e2e166c1d283a3073205544e182291396179c5968af902e224dc039888d149f011402385e09387055402887170e262a1c38a8a890e322a0c38485a1074a0e7c037800913862be4565813f0bce23644e584f5060a01ec351888d102e098c23280d70eef1cb439f4155802205523adc62b0b59055601583a300a21c4c38a8a890e322a0c2d2859b074a0e6411480e1139622342f38b2d00e6293a028c155001e01440dc822102a901460aa800f07661c4c3ad805117b622323adc155001e1c4c38b8a870e2a2a2438c8a830b4a16842cd83a507460e7c1cc875b0c76190431f8a1114fa06bc4e585e715f204fc25a82b9170223640738129011e001c5d6801d01bd1d6e0aa800f00de06a438b8713150e1c5454485a1074a0e7c63989370122151c1a281af14220bfc3ad80eb0eed1d6e0cd875a98e70e942cd839902d92f6e0618155001e08840474b358e1208de40686a282ab1c4c2cd83a5073208dc0aa8a4f82e224da11bc7130e2e2a1c38a8a890c7a08da4f5cc3518161b5413e8c3e846f1c6438b85db0b6a1c4c54389b90606178452981a90e261c5454483990b360e940b88937068a151c0cd85a1073e293c4468237005600b43bbc13f11b108de38c871315061194130871515121c241d1839103da1ddc3bc87250e4e208c39c879f0fee1b8c06a83870c36025411b825313d5293e38c87131506098438b8a870e1216941d283a301c200ac02781ed11b21dec27a872910261a8a0aac713149e284438a8a890e322a0c2d283a5074606bc0d98205139603840aa888c94a71c6438b85bb03ea176a527c7170e26) (ReplayFast.packedGroup 6 0x2b1c38b8ac5042e286c320811513524284471830509ea01bc384839f072203dc07c8089014e0bbc334869f101a1c943ac80b118e6251a058c19d0a8e03ac0b440a78e321c4c85088e3022a26a407d8ab301ee004405880a70b42164c2a1872109c1150e38b87130b8a0b843188690842f02c41cf839914a60afc05885bb14a617ec38987192142238c208872b01c60a1c10b80890bd6150a395c011014e001a390c0e7000d1c763fd877a8bf702c41cf839914a60ad22f5c7170e2641fa2a1c7130e2e1c6456285a10b262ed42708a1088231c5c38a84af0c52197a1a1c8110e9d045605381151fd60a2e2c983a50722038c0c84115814e0e7c1c8811505160bbc0898fea854f2ff45c4829f18710a2e1c88593074a045405882e90321045604480a7022a3faa11bc9470a8e03ac0b489b5025905563cf8386822b1c4c38b8719158a164c1d2839102aa19bc5598115032105562c983a50722064407b80b1037e1c4c38b8719158a4284471830509ea1c5456387090b360e941cc839102aa05b431d89470d3e151c1a2880b101a1cbc392879110460b4436f83590d620ccc53840b1814e1c643898717158a0044058800701c608dc4d48113022a022455986930cde2f7c6118c3d04fa427c64f832114e108de38987190162004405380072142238c0aa863b0e2e2b1418284f50e120a2c392823685171c543898719158e0e640588011014e001c2cd83a502da251c1a285472142238c0aa863b01ca067403787090b261d6441181670dbe051435885311579055638a87130e322b1c38b8ac50b42166c1d2839f0732038c07282b9096a05b450d8aa7082219045c440b18022029c38987192142238c2c983a5073e0e641c880b1000e0a9c145823302aa0ae2119c7190e2e1c5438985a10b260e7c1c88ff104660bac32f808901fa2acc24584df0bd61382145c7190e2e1c543898a1b05161c543898719158e1c5c56286410b360e941cc8342854f1c4c38c90a111c602c40538011000e1c545638717158a166c1d28399042e286c32082a706871dfc5c442a7a14202c4389871911c6029c0088007042e1c5c38a828b8cc208ce38c87130b42164c1cf83910c4a18a417984e12169085e38c87130b260e941cf839907220ad40aac2870112064407c89a8819f307c5fe81e3160102c6389871907460e440aa80cf01622d0c12985bf0c2211040348ba48163029c0aa90a10162002406c83ed00ad02c60538155173202c40078221000e083c2dc85ad037a0a2c84f40cf82aa2e6438987170e322b1485088e3060a06740378715158e1c245008217175e08d4119822f1686033c05881a9044227441a19070842f1c6438985bf0c25055605387130e2e1c6456290a111c60c1427a819d0e2a2b1c38485a10b360e7c1cc81550056002409780070ea61cac40a86a30c7618fc3208aa7143612d407382b882ab1c4c38c859307220e9410b819513522d0c5d08b990b4a0e8c06f8155112e08ac129809b0b6a3f6210bcb991742085c11582a70162003c110824d03722ebc0f081c50ede1c743f685fa854f025405387130e2e1c6456290a111c60c1427a819d00de00ac00480d9025e225c02a80570e9e07841eb8727038a1ce43b980d10e42116c3d883bc842f1c4c38c8a0102aa033e04a87130e2e1c6456290a111c60c1427a819d00de00ac06c812f112e1d3c12a87270e72033a0aac0b104420832058cae117321c6438983a3073e081c5ca81e3137d029e3898719016200ec010801d015202ac54e8615014e2e845d7842b174a08340418404814f1c4c38c80b12142238c01d80a7135202ac54e8567015228041b38021003e007404a8717158a0c1427a819d00de1c5456387090b360e941cf8399072242dc07c866901121a84175880b101a1cbc392875f0eb206140b689470a8e050c0b48a7101d60a1450d403b8e2e1c642d283a50746037c01e803b0bc102c638987190e2e0e8c1c88897042e02c40158015002e006c00c804314ea118c0aa8a012032094a0aac7130e32164c1c883a5032a26a438b8ac52142238c18284f5033a01bc38482550132035c5a18739216e1c9c334908e81631c4c38c88972142238c15380b114ea00bc0aa85430e531c6438b90188a872b6c57887190e2616942c9845715fa10cc54e41558e321c5c00e801f15c242dc2db85d88163085c0aa87130e32225c85088e30b360e941cf83990a86025400e801f0e762a7422d907b140202c44d4872904b6274484b8a1b0eff03ac85e47298e261c5c38c8ac52142238c18284f5033a01bc384839f0722034c39c87290e4e0d8c3bf507b8e261c5c38c8ac52142238c18284f5033a01bc384839f0722095406987390e521c9c1b0877f901e0224350866905e51cee2a1801f012a085c38987192142238c44b81550e2e2b1418284f5033a01bc38a8ac70e1202cc05a89a914020d9c12a872901a6033c2c0845f025201440c383a90ebe2a9c397863f10161a8a394c7130e2e1c64562830509ea067438a8ac70e120e7c39c873b0e4e1ca440787a10d460e1c32083431436425c4e845438e261c6485088e3112e085c15385a50b9e00042c983a3073e42cc2a1845320f210640e6808f0442081a2a1c2170e261c6444b8717158a428447184f5033a01bc38a8ac70e122a741e38a010c2a027412a8b6516ae))) (q (q (ReplayFast.packedGroup 6 0x238c38b8ac509ea0c1406580eb143616842cd839f073212d415c800d01ce085c028803d0765085e2cd80b3014e169420f410b8166029c2d2859b0216059620f893682171c543898719158e151c1a2802b019a2a9c083810d11c61c5c56284f5060a032c2d0859b02ca18ec25a80eb14360e7c1cc82b901ce0034053840b0766042c01e8b2c82171c4c38c802b019a2a9c08380b3014e042a0b2c7590e4a20343898719021a238c38b8ac509ea0c1411b410b9796103458a40cb8336032a083c05301ee1c6438985a10b260e941cf8391032226a40a2810b15790336059805301ee1c543898719158e0d142a38717158a1c242d0859b0b260e941cf83910c7e13b406681911352051455e85330a5e1ac423d86df104e1c9c3ea84a501da041a066c7130e2e1c645628715158e014c07b83450a8e16841d2839f020e13b40cd830501da032e09889b502c9032617d8361070d031e1cf839105d6171417740b380a603dc05387190e2a1c4c2c983a5073e0e440c889a901662af40a2855f162a043447180f90112031c0758a1b01922f8c36686c9050a422a064c7150e261c64563839907221ac435b8a71050a0cca063c7130e2e1c64562830509ea1c5456383450a8e066c05387090b4a0e941d181650eb21c943a687dd0262162c01580cd14f902ce02980f70e261c642d083a5073e041c38987190166031c55380ed16e502ce05980c90195043602980f7190d042e06381078276238a065c107000d031e38987190722164c02980f7074a06444d485a101f603e455980890912031c27040b38e261c641c8859300a603dc1d281911352050c538839901660ccc29580e881931c4c38c83910b26014c07b83a5032226a40a18a7102ee004c0658aa7001a0322065c7130e320e442c980f7074a06444d487170e2a16842cd839f073204ec47180fb1566122429884e1096a18b4198900081931c4c38b8719158a0e941cf805301ee168409d88e3060a16941d180a701c2225c38a8ac7068a066c384810b01921c945868add0f3a032c1c340b381ee1c6438985a1074a0e7c1468089027602ca083c7130e320e442c9805301ee0e940c889a900a605d405381071612055c5a0410781ee1c6438983a3073e0e641c880150042007c83488e301f603e485b8ab30112031e2db86870b5902ce07c88e2816302cc84a4053821a014c39280a70e321c4c10b8b11016240d40858107154e0ea453a40b18e2a1c4c38c8ac700a61c943ac80a71622031c1cf8399215a038c47182b50162286a10bc2170e261c6405383990746031c11489d10b4a0e940398215112e2e5406e80e1206a083410780e3048a427c5f242178e261c6406380530e4a208c38a8ac7068a151c38b8ac50e120cfc37188d51435043606380a70e321c4c1d1839900a208a44e885e900f22cb201ec7190e2601d401e40c7818e0fdc086403d912e00f4003410f8bd20142086c0c7040a1e32063c7190e26014c392810b154e1d6408680c70e261c641d2839f0b4204fc47180eb143616941d180a701c2225c53a878d020e06bc03989d0821b1c4c38c85a507460e9405380e1112e1c545638547033605a403a8937075229d438987190b4a0e8c1d280a701c2225c2d0839f027e2b7401788e282171c4c38c87d30e2a2b1c2a38717158a18fc27684a701931c6438985a1074a0e7c07680c8820f1c4c38c85a507460e9405380e1112e16841cf8ad7005e032609f88e2818f294c38987190b4a0e8c1d280a701c2225c02987250f7e1d6438a8ac7068a151c0cd859b0b260ea4028807508be059c58e840f04fa0fe459e85330795014e38a87130e322b1c1a2819b014e1c5c56285a5074a0e8c3a6880d018e286c02988e309ea0c14097812d005603b40708aa7112e00b401789bf14ea03240d481af13a201cc12d83a900a2117c3c040c98e120e7c1cc810a80a716841d2839f0276029c38987170e3216941d283a300a6225c070804d009e1782029c7130e2e1c6456280c91566041c1818053137d041e3898719018e286c0648ab30e261c64384880d0e2e2b1427485a1074a0e7c1cc813f020e002c085c2bf0c761a8a083d0a3073e1c4c38b8719158a13a43848399000e25d410b82b90c761a7a029c3a5073e168409f90a30e261c5c38c8ac509d21f7438a8ac70a8e066c3848053009229d4231858b0ac626a4083800681931c4c38c879d0e2a2b1c1a2819b0e2e2b14384810d0216044408789a901120bec1b183870e261c6438b85a1074a0e7c09f80c90a86225c02685e08a871c64389825f137e012400340c98e321c4c0278053112e097c4df40c78f3a1d843a687150e261c6456383450336029c38b8ac50e1216941d283a305fe045447185430afe13a42788ab314ea321c0868111135202241b18387030e025406e889701921c6438985a1073e0e0412f80c7137e061c02989a9021a4152064c7130e321c5c562854309e229d42748ab30afe1d3408a88e305fe1e743b08715158e0d140cd80a70e122c440868111135202241b18387030e097c06489bf00a62b5a2a1c7130e321c5c56282ff0e2a2b1c3208b34846f1c2435142178e261c5c38c8ac502160424559866f0111045617f819b09ea03ac09640a78e2a1c4c38c8ac70e2e2b1403790a111c6067427a8305042e286c0538c73046d029e38a87130e32) (ReplayFast.packedGroup 6 0x10e22b82530085031e38a87130e2e2b2418284f1007a118438485a10b261fe43fe87fb0fca204c3a887b90d4204bc1ee8669097e031a056c7150e26010453b83a50b4a16842c983a3073e0e4406f889b015a009c012813d032a23944d5802f15b602643948253140d02b638987150b4a0e8c1d280df1136010438c87170b260e442f0872908ae010c0e6825280871c543898aa3007a281c2fa838280831c6438a87130b4a164c0c1889b015a10841e28453081e01042da82fb20f10106056840f0bde0f1401e87130e2a060c44d846504c6067c38b8ac90e120e942d08593072200ac00b8043008206544e088e513560c0c27a861b0ff21fec40987510d4204bc334811485f708ac0c187190e2e0e8c1cf85db039a081c17d83c708ba3f6457480c51639117657880c516490f1e00082210832023a17dcb571fb22d3a056c7130e2a060c44d871907460e4455180ad05f6008c1c18a3704a50e0e38a871315461c645038615013a2d9217dc7150e262a8c17d80ad0306226c38c83a50b42164c1cf8391027a065447289ab01362b6c5b2802d0c2a27042e783c685f702b401e84590e261c540c1889b04c6067c38483a50b260e440158017032a26ac04d861b01aa1ff40e8c7e50e79060e1d285a507463fea056c00500021c54389803d0e2e16842c983a3072217bc2fa8a0704a626340e880230032009c4728a5520a602b2040c7150e261c5c564803d0e1218ec04090a311ca067418284f50d46203c40887390fee060c03782fb0076226c13184650c36035c2f7802f005a29dc4e085cf081e2a8c1e38382881f16942c983c508ad0bee0c1806f0e2a1c4c38b8ac90c76020485188e5060a1c2427a86a3101e20443fb8739033a00f404a825d113602a40558a071546095c22c85f50c350976131846501a5060e38a87130e2e2b2431d808121462394182870909ea1a8c40788110e72067401e83a50b360e7c1cc8171129202cc44d826308ca09740c18095003e034c06a807300ea00bc01689d5151229dc4e090970752199a0c1c03d0e261c5404080b31136098c3848717159218ec85188e5060a13d4351880f10221fdc232861b0bde16942c983a30722060c17d80250046115c12989b8870717d450342fb85f603145a0812916850bee58681291621060e3898715010202cc44d825d007a11941cc859b074a05c44a48717159218ec85188e5060a1c2427a86a3102a1f943a9880f10221f7c0ce859307222b6c56b8add025e058c07b858b032a060c4d5425d807a098c38487150e261c5c564863b0102428c472830509ea1a8c40788110fee119430d85ef0e7206741d285a50b260e8c1c8802b0036006400b801501aa065422b825313562a8c0528a0681670e942d283a301c2005406e408181020fdc059411581f6031e2728ab881670e641cf80810e321c5c2f082050e2a17642d58661056a02cc38980c712ea2392063c0810e2e1c543898a77005618ec564803d0e120c1434340b3801a020638a87130e2e2b241d2839f0b4204fc47284f5060a18ec38486a3102a1f943a9819d018e03dc0978081101e20443ef880d104a1efc2d2859b07460e64208825d07522a2417d817101c2252444d8115005a01d450e89c10166032a17dc03d08ba1c543898709074a166c2c9839900de05b44a485450b16103c1fc852f1582143c2888bce84bb1c5438987090c760e941cf85a1027e239438b8ac9018e03dc22f859b07322aa4076816d1291031e04080c707560eb41c140c781020f9438a87130e2e0e941cf85a1027e23942c9841109be031c315866103660bec52a8287000d06ce38b87130b6e1a3a063c5a10b26137c38b8713018e0324312868e81931c54389839f0722157a040c7150e261c5c564863b074a0e7c2d0813f11ca0c1438484f50d4620543f28753101e20443cf87190b260e8c1c88a770bc217642d585b70b7216ec3308207212e3fc40d989d505da289c52a85e915120204056c4e505f5020638a871314aa00f412e87171592239427a8305033a1c241d285a50b42164c1d180f7025e00bc44d80e101be0204003894901ca0d0426e80c9015a048a343c46109e21eda2afc2ef0abd18763149002818f1c5c38a87130b42164c26f80c714aa17ee34982fa8abf0bec52a45438c4a13b62db85ac89a7134c08e40cb81960142274c00d07ce0eca17dc7150e26272c17d8ab8894b01d4028445f833a0c1427a812d17ee1a8a1e5c82b0fca1d721b0c6250b590cfe2dc83d485f703f45da42378c56085a119c627042d033606689451266054448140cd819a26240a28a6e842f16e42d6416588861022086c72d0ecd042e1818107a08a1872066c14b0286269a053c51b153501de03b885700f221ba03bc07500ee242a029c3e5076900f638c87130b360e941cc80a7007a05c44a3403d814e1c4c38c85a5074a0e8c1cf83990722014c07b803d01c241a444b88e3042e014403a8ad702522c32065c5e9165902ce1d18399035e08a201ec0b3014e16942cd8165007a066c38a87130e322b1c2a383450056033455381070216059c08688e30e2e2b1427a8305019603ac50d805301ee029c2d283a507460e6403a8079112e274406e80150452002c7f881af000e08cc12281db018e075a01ec19b0e2a1c4c38c8ac70a8e0d1401580cd154e041c0858167021a)) (q (ReplayFast.packedGroup 6 0x1024617842b014d1eee2d587170e2a122432f89eb1871051e072801d000e0e641c88333073e0bb464f8c3d17be0c840a380b702361cb603190091671051e64f8147081217ec2158c6c828f16ac38b87150912197c80d408587220e7c176871901121d9c3778c2717c6072439687730fb21ec41e085f100c6051c59e808512451d9e64f8c23187a1d9c5ef47b9992a30746498c3717ae1ede16387678642247222cc3910732060212bcc93097e2eba085c0890e321c5c38a8709148628b44ee8a41147e25bc48f8a29136611641b4825703320d142f2810a8ebf1d743b38c568ebb1d7c3ae479d8b6e1e72393c7190e261c9c4f7479d96da16d43aa4791845624723c6ca2d0f0319b4547477f8e321c5c558866d147d1dee2d0859b096a0e941cf813b0b26137462b8c7d171a2ed464c84a30976266451c80f911b91d9e62384bd17411d7e25c84bf17511cbe3978b9911b20b24605475d98fa12ec5da47598d7e410c243475587220e7c1768b65169e2da45a987538dde282a3a7cc9f18b61c642d0859309ca2ee425f82c9147d1d365428ffe8e7f293c070473d903a423239dc661183d1cbe46c82c7059a2e72396cc9f201e30fa395c4bf14591ca637785fe87bb1c5c38983dc8e4f2a4c2f98a8c87bb0f74393866d0cd62772393c7130e2e0f74044866f13fd1c9640e87ea8e3f1c7c0e4471b955a1ad455746e1896e0f0234fc715011228843598a248d0f1ae435b803a8cab17ec54d86b51531191e00883b28bf71c543898a5914ba1acc52d45f58be221d404d895c881b2cc42068c828bd3271435a89ce8abf17dc2fa803c8a8b2f5c28d8c94842b0e8c1cf83990722316c6478c05085a103410a89c68a7f026c04e895a8a232cf42d2859b083e323c058c40d0161143e38c8713132e264c2f9895889231c5c389803b0c7a2a82245ca8114fe179c4e440b180a21c6438a8a790be2271c2f38a7a80bf0e94058405d80be000402e4461833603b4180813088bb19542d6440f84de03721eec9df1fea27f21e3c46f0a9616a21e2c7110c350e0e38a83130cb61aba17dc125023e005c188813e84330d1437041cd801a22320d9c58d0b22107a0c1c4f90ae611a42d44171803a02e2097c19b0e1a2f4a064c30509ea162c5c0812c818f005c3e040ad8452082a040c7170e32176a01dc03b01021c54389871715920e942d285a10b360e8c1cf8399001a0044009817101c20afc09f89491136287447280eb17122b74323802f15520eb453b403b8076020438a8713074a16841cf8399015a001c00a801f003a04f447280c90572270c0638a1d05462e740948aec81931c4c38a83a5073e00ec00e85a1002a04f4472801f007e1c6438b839101920b0417985b70c62176c2ec81b303c20f5c25b812f030604545cc812915d1060e5d0812915e104be5bc8b7d022b1c6c0e340c98e261c541d2839f007600742d08015027a239401f871714aa17ec38b87130b42164c26f84e50c6e0862063c7130e2a0e941cf803b003a168400a813d11ca007c01f87171592164c1c882eb14aa031c07e8ab909be13942db8fe8818f13d4182819d0e1204b45ce8b990ea60b1c3f288150d4102b606480810e2a1c4c38b8ac9074a16841cf8399015a2e241fb813f11ca031c5548647143a0ae414380e3051629545b780f91355032638a8713074a16841cf80ad07ee04fc47280c7155203b46398948818f02042d0859b096a1244073848b01ca06cc06440ad81021c5438987190e2e0e942d0859b073e0ed42ec84b50b6e039c24580e5019204ec4724041848a084201dc03b07ca010201fc3e5007d010e18181ec808300ec01fc7190e2e16e42ec403b8076020438a8713074a16942d0859b07460e7c1cc803f01be226c0208043027e05c44728949015a03b40758aa9143a12d439082b88087010438987150b4a0e8c1d2803f01be226c2d0839f027e23940098043015b2c3456e80c51681010638a8713074a164c1c88041032626aa049c4190119010638a871318e601bc2d283a3074a00fc06f889b0e2e2b2401e85a1073e04fc4728011015a29dc063802d1382173c0498b4116fa026404d80411fb22e147e18b78818f00fc38987150b4a0e8c1d280df113631cc2d0803d0e2e2b24037839f027e23940568a7700221c6456d8af115ba026404d80410126281c5518afd0c1a176a056c4f508ca098c0cf802f01ae0f7c39f87a70f75024e04087150e260e7c1cc894901da03ac5548a1d07520afc0d780928087020438a8713074a166c1cf839902e20afc4a480eb143900fe1fb803e80831c5438985a50b2617bc2198457154500fe3898715007e239438b87190bc207f4026889b203216942c983a30722010a01fc03f01ee1c543898717159229dc278803d08c200ac0ce8305025e1d543d387bb07bd00fe3898715190e239453b802b0e321c5c2f08205007e1c54389871715920c14040803d0e120e7c1cc82bf143a0104343403f8e261c5464388e50b260e441d28195135629dc015803f1729010638a87130b260e441d2819513560a945b7803f8e2a1c4c38b8ac909e200f423087090b42164c18280fb15721394334853f0d4100ee38a87130b260e441d280ad002e06544d581990032006c015803d0e2e010453b84610e321c242d283a30076178444d803f04c62394063861b0bde) (ReplayFast.packedGroup 6 0x38c179828b206e00142d08593009613742d587170e2a1c4c2d2820d0422030405c828908a21984203877b0106017c6278c5b00ff311c5e38ba100f31bbc28c84bd155d017e2d0859b0b561c5438b8661096a164c26e87130162095c3ae86ef00762eb4552864d142d014602f824d0b42164c02584dd0e260e942cd83990a6201446278c5b18ae311c5e386ef0a322abc25e8ba1003a3fac0b78b25128a055c5be40518b26166c025853100be16ac38b8715073e0e641c880510812101c05a80070faa0ebc179865f00260afc14b40518096017c12680b10b26166c29885a109ba0e942d2839908a201fc09e820900a23fac00080a902da022a028c713074a16942cd839902de107c206810f0dde10ac4e6893b019601e4028413d8b56151203fcc9318da31f4215851515161d7400e8feb0bfd017e2d08593009613742d587170e2a1c4c2cd82110a6216d402f8c4f18b6315c6238bc70dde146401d8aaf157e19bc04482850cc218f4629405f809616d42c9859b0a6208342d084dd016201fc204842100be042c05986ef0a2216ac389839f0722007400a82f30eba0a5c1ee8089212e07044de410b8e261f4c60e40b398ea40cc5eb405f88120e942d0839f07222f7c63e85190a22007400a805f05e61d745da813d133a28f407c88de80ff16842c984dd0b560e942d2839f07221144396873f003a005417981910eba0a5c1ee80bf212e02cc03f90a702161d4c60e855f0e4d1d4e0e082cd1376157c5d7473f8e321c5c1d285a50746001c7f5873f01791cb638c8713192631b463e842b0a2a1efa058c5930b3614c42d587170e2a327c64084b90162102421083c10f5620743e4848309421d4a058c0b1213a31ba2ffcc6d00ca2ce2245cc1520662efa058cc9f19022f8c63780778a2e2782025c5ab0b36164c073804b0936127c058848b0bfe08242998077094b313c62d8c5718961bbc01d85e3007901de38c871707460e7c03b801d002a02d420283a90bc2081c7f8841904ae06d4252801d04561bbc01d8bad0daa1dd203bc3a50b360e640038feb02de1afc39681b504ae0ebc03b86ef094901de3898405015e032c03b805084af0e7c1c882f30b360e641d2816f183a324c5eb8baf04ae2e1459882cd02ae247a396c0070faa047405b84048d7f0e942d0839f0e5917fe2d580e70a8b0e7c1c8820f05360bcc00e8510891716ac073804b093e02c41cf83910ed6007424582f31742313c62d8c57181e0b3437780888a2340c4003448b8b56039c025849f0b36164c108853306360834058850b09361c6438b839f07320e4400e801505e60a5c84b85e107ae0ea42088405057e108411083bd0f56207440d81b50916129437786be894b12945ef448b97ae018c59841b597c6018c59e40b18e321c4c2cd8593049a185422485328097039c2d0859309ca007400385b50096313c62d8c570dde00ec01e80b11895012e07385930b42139400e85b5000e12dc28881b50096308c60e86ef007600f460c80b18faa1794028404b81ce00747f580070f0e08ac10487d500961014206810f08560f043d688030fda17fc3778b390162322a087cc6d18c21bbc087440d8b36164c29987190e2a320c6328545081a122a025c22b003a001c21080b707821ec43ec87730392071416081e10096046a3eac7190e2e0e8c1cf90350756004c10385e08f0f039c3b5c007206208320dac0e7003a3fac00385ab07460e641078299036a08a2288c0e70b261684272801d0b6a3fac00384b70b561694613876b17c61f5424e878704121fac64a840918de42742884787803a001c2d285930f0e1fae22883af080d1e1e00e80070f0e01ac63747d58b561c5c38a84890ea7197c3a94787841a1c6438b8405017a293c853476b8b561c6438b83a3073e0e641c8820f04220a6c14c821304560b0414e81b5039230143b9876d0fb220743d8876b077e1e1c0d6479d8b6e1e723dfcfd113e11c6e38a87130e36298a3cecb6d16d216d45b286ef007600f42f18b62814f16dc3ce85b5014e1efa3a6c6b30e991f061c8839f05da1c5464a8c1d192630dc63a82c70972022452186b50d66405a3dfc5a10b2613740a387130b360e641c883330a62084411587b90f7e1f043ea82c7184e1f4e60a87d3177d1f562c9859b0a621c4c61f8bc318621f4e37784b90a322aba3e0c5930b3614c41cc839106661c5c38a8c9f184630f463e8bdf0a320c84536874d14d51efe1cc839106660844115839f05da1efc3b3472d8096012409f404b8e321c5c1d285a1073e012c2f040a788b208ac0a38391073e0bb41d285a10f72029c39687bf0e5e00740728121000e003409f47bf8b561c5c38a80890dde309c61f81c90eda20743c2827f053a19843a9cc9b0b5e323a396c391073e0bb45ef87670e5e007407281210e5a001a252c0631671051e1c8839f05da313c62d8c57181e1d4c61540a78b26168427280e5003a001c25b839907220ccc107845904560e7c1768713074a16942cd87b9010a051c053842108a202dc057811b201205bc3df8c2718162efc58e86ef064203344998889080212923dfc2c7078230fc3ddc7ad0dde200c3f685fe814f0e641c883330b561c5c38a8713014e309c6058bbf0dde0c8401d8a7314ba10ac60884090912197c530863f1475029e38982c7187e2f0c377803b0f76)))) (q (q (q (ReplayFast.packedGroup 6 0x81a338c3a5009602542da83910746094c84a820d00f2039c18185ab073e0a5c84b8017018e1afc08d445f8e2e1c4c22f8ff30111117e3358671146504462c985a50096025422b871713e601e42d587150e120e7c1c886690fd61f4c3bd82f30d3a27bc07b8285022219843968fd313b22314244845f01de27b234ec7150e2627dc4fa89e30ef61ad4613871f18b50c0e2dd804b012a0e8c1c8871b06050f763c3871e860716e41ee87ef04220c0c84f436580d231b2181c04b0faa0f7404a87190e2e1c543898709074a16942c98279212a16d422b85b70bc2143c62b8bdf07ae10cc4fb89f313ea26b44ac807f06ca0c0c0ba82cf0f261e9c31e88170d391f561ee87d50fdf16dc61147d587ba012c11a850f8b6a3fda1eec5b90a1e19a402580950e2616942c9839f07220f742da8457183a1d4c4fb87eb0dde0bb439f8c2687bb084484f807904fa012c2878669042202542d587190e2e1c542d2859b0b260e7c1c880e70b6a178422b83dd05e60a14330872d0a6610143ea81190756001a3eac0790b560ea424d43dd8b261694025809508ae01e413e85ab0e2e1c5438983dd0faa1fac24a84330812316c24486ef0cbe00ec50289f90c7e314a3f5c7d313b51f563d8804a8fa71c5c38989f70cda27ca287c2110a1e1efe84f804b0f77019c5df47878cd628ca287c5b90b26169402580950b6a115c1068713074a0e8c39f90950f7630743a98c27177e143c377809902ea224c5cc80df0f0e031a3ddc04b0b6a08d43d8c06717ad1e7607281248f1b1fbc4024787874a16941d1807b01b901e62dc80788ef71c5c38989f70cd627ca03cc5bb00f11dd66498c3705922eba3b5c98f0132223a3aec78d15251d362ff8c928163164c2cd85310b42137438c87170e2608ac058869f05162a5c54a8a9b0cd617cc64940b18e4e1d7464a40798b6e012c04a8391074616d412985930b4a115c03c839f05da168426e87170e2a1c4c108831b0162051c3b587c105f61a7c219823507ba27dc4f989f5187a1d3463e40b1809602541c883a30b6a094c10880790162427c3a9476b812a0e441d182530b26169422b85a109ba051c3e084330e4d1a7e62d869f193d0bee17d8c22816301e42d587150e261b24285909f181e02c461140798b6e01e23a9cc0f08663072396c5930b4a012c04a84570e2a1c4c204849513ee27d44f88fd30d66326a24ac753092a313a03cc07918ae012c04a85a50b36164c1d183910e7e327c2da845704a614c4204872c8ebb166c2c9853101511d5632f8c9085f7303c25c8c148163278460a40798b42164c26e804b012a16942cd83a3072202c439f85b508ae094c1068211044240c429884090cde107c03c82fb050a06ec2e783b28ea710bc2198c4280f3164c2cd8531012a0e441d18253073e0bcc03c823507b90bee071804b012a16ac1d285a1052e425417d473f8b561c5438990288e770b345d4903317251cae441809912dd02c6025809507460e44058871b8b6a094a34fc4b91901151661382cd177102c62d0859309ba012c04a87190e2e0e942d2859b07460e7c1c88211209614c484a854505820bcc14682850b6a115c204866f01620f5c2f08207002e031c024811c8cdf164c2d2809508ae32546278c650bfe042e21680a88163164c2cd85310b4a012c04a8457081216ac38a87170cc202c46078c4318a608d42178fd28163164c2cd85310b42137402584330162042c11a807e8bff313c25c8c748a8b164c2cd904b0a62168426e804b07ba15142f78235181e042c61345458b26166c8258531009602542d285b508ae32546278409016612562168c64809716ec025440d9926313c61b8a9f18e9012e2dc804a85170a2c8588bce8517146428a8bca84af166c2c9853283831d545b6416f8d3e1a1c38a80890d3e1ad452440a78732325460e8c93186e0b1c1998bd706421a7a03cc5930b4213843898c27177e30746118b9900f2305201ec7190e2a00f455d86b514d1012e025827d169e16dc38985ab0e2a1b2c198827d18162efc60786c90a160c6c61180a702de14ac60a84b9202e1cbc00e8feb00c62c720b7c06b1821029e38985ab0e2a1b2c198827d1816308c60786c90a160c6c38b83a3073e0e641c885b5014e14ac60a84b9090e1f3c3ec878920be0a0414e82a30e75029e60e8c2307220e7c1768c0f0b4a166c2c9852f08a23044072849508561cbc3958b988097029c3ce85b7009505b62f985f10e3d04f65eb806b18c902a638a871315222a4c3598a8a80ff3f240e4405f8e2a1c4c38d868714ce1acc532405198ea12ec5d7404b8e2616842c9804b09ba014481b80e30b6a017c6278c5b00fe315a02fc0a9045616d41cf839100a2038c179828b206e16842c9804b09ba16ac38b871501621d7402f8409084204f45ef8c7d0ef6146433082890e3504f6059810f8f760f02067c8030fd9017e02880e300961d742da90370b42164c26e85a508a2017c6498c6d17be31f421580cb8a2e2a2a02fc051000a0a2c2d285b50b26114405d80e300961d7405890370b421374389805f0e363f5c34386ef14cd017e02585a10b26137402890370b6a02c408580e30eba02a411580030b561c6438b871507460e7c10482890cc206f402f80d9040e17841eb83bf0f621f643b981c50392033c1668fe6815316d41cf839100a2) (ReplayFast.packedGroup 6 0xe641c880a9184e31bc84e850f04560602054c05f045a04641cc839101520ccc01e40a980961c6438b8c1d186e31d46328515015212dc09ec4870f9220743d58fca8153012c38c87170e261a3c34986250582176c64881e1038e1dcc3b687d9103a1f3c3c284850c9e09fa02fc1190b4a166c2c9805f08ae02a4088813d02db31bc0348b6c827b046409e86bf0b36164c29685a508ae0e641c880cb866617ea054c0a90b26169408c805f08ae166c0888119027a19c4065413d8b36164c29685a109ba324c3378b648153017c08c85930b4a115c2cd81110151017e02583a50b4a0e8c02f80b3848a007c34380410e7608340ed828d027a07f400380b900f6038202fc5a10b26137408c8719073e0e4405987c105da017c6138c3f193e1a7c163808902da28fa02fc391016616842c984dd0516166c1cc85310666084402f82fb08120f76115804b08423f62059c28b0b26166c05981118a621022059c28b0b42164c26e804b0e321c5c2cd8421016614c41ee84070d3e1d546138c9f0e320e7c1c882f30a8a184408843dd81660a2c02587190e2e166c2c98531080e0f743aac0e30cdb007400383ab0bb10f762c985a109ba1d7c336804b0b5a18ac1ee86ef20350f7601d863d175902ce08c8c950166324a145c119009616942c9839907221144054868700821d4c199813d874a164c1c887548163309c61f8c9f058e0f72054c119027a032c2c985a5023211442d084dd01520a2c3ae842b01611d7663684b918b902c62d281190b26114402580b11fb11d5616f81908ea7091400f80c08e9f1c546188c39185e30d428a86d5153108b602587170e2616842c9822c8e7f1b1c2d6473b848a11622ffc5930b3614bc2d084dd073e0e44177875f08be2a2c63e8c6d0a2e2f7a022c5a50232164c228804b074a0e8c1cf8391048a007c34380c1017a076c1778113008a0832065c5a50b261144637909d0b26166c29785a109ba31bc640869f01962f8a206c119192604bc2ff8c75081a2d9424a8fd712e5103608c804b048a1a1c10882c11fae0c6c206472d8c6616b222fc45f0e2e1c4c3ae472b8096125c2d6471b80960bfa384cc6d00d22da235fc49508562d6a249c4930b590116003807b008a038234ec43312e502a62cd85930d6214b42d084dd05f6304421580a88d0f091400f81de8ce316842c984dd0232012c1d285a508a20a2c3af802305be038c0ef8125048a4252145c59b0b261ac42968713015210ac636828b0dde2aba336c6b10e2e1c54389859b0b262ad455b86b30a622aaa32ac245003e16b414781de8c37022464f8bb90e9e12fc0b643dd8112325438c87170b4a164c2288c6f146242741ee413d823204f201ec59b0b261ac429685a5023211442fd842b185e166c2c986b10a5a1c4c1458bcb007a0c842f88a6e8bf717ec34387150e261952309cc37058e324a308c0890be628fa2fac5431fc9173e7ed8784860730642d78c1e82331c4c02587190c22164c309822b08423f0c38b87150b360e641c8811906063fa42a185cf18162efc60a8c1f084e18b41998c270a62157a2e7c7170e2a166c2c9827d213e14c42878c5b18562f1c6298c470abf0c8428c8a6b150a29b2287c04b1fb10c0e02587130e32184c1268fc306061eec5a743038232012c38987190c2608ac30884211fb209f4181448b8a321212213c04b0b590c0e62b8c5b18561edc5e3407987220e7c176872f0112427c13e87170e2a1d9c03c866b097e294435a8bb88233012c08c82ff8c6e16b2118c4bf0781046602587170e2616842c98119045b18c47e7869082331c4c02587190c22184c126812f045610847e1822d0232308c7ec8c56823308c408c8c0e8463012c7ec8067178d02060258080845b2d5c5a38b5f16da40cc5b4412f8e2a1c4c81541198916309a088c71f0e761512052c519090d012e2dd804a80f30e441cf82ed0e2e16842c9872f09ca022450f866b1445012e1c88079009602541d185b504a61efc10840798b7616e42da85930b4a012c04a845707220e8c12983a50732083484a80a502221254202902d20de01e42db850f0866315a03cc717009602541c883a304a6046418185930b4a115c24a840900f216ac38c87150e26173c097809b10f621e42fa866b10e6122431e8754825f1c5c08c87190e2a1c4c384885912c625744b0895711d6119413185650bea13c4097861b12361f8208cc95f013621da088c04b022216dc0338bde8223029439f804b012a16d41c883a304a60442052c3a5009602542da83910746094c1089095041a164c2d284570e321c5c38a87130732046424a8753013a02942af8405046208b45688c4f205a41bc2138869109221944358867068a143c336885d050a411c17f885a8233012c2da81190b6e14466118235192504661d2804b012a16d41c883a304a64254106873f0b26169422b807901ce1c5c389859b073e19a43388533080a40b434e82f30d7e1c6c335876b0232144238dc9970132224a35fc9950132224234ec04b012a16d41c883a304a608342c985a508ae1cfc2cd86690ce214cc202902d074a425403c80e7060616ac2d0839f052e425c34e84e5002e031c024811a8d3b117c38b87130e561e0454946718b6a012c04a83910746094c106807901ce0c0c2d585a10b260e7c24f84e50ce2046400381b1001a)) (q (ReplayFast.packedGroup 6 0x1a8a213c70f0d41059e0cd816688231c2c37a440f8e161bda206c70b0de503460cf80d081af067c06b40d3833e034a098c19d026104b60ce812c87bb1c3436f43ab8e1a1b8a1d2c7e50ec90e8e3cc878a873f1e643a543998fb21d221c8c7d90e850e1e3ec873286cb20443da406d904a01b2181c8250fad0bfe40187e885f7207439842b78fce162a153c7e10b150a363ef858a85171f742c5427d8fb6162a12ec7a3070d095e3d0838680db1cd403641858332061206ac19f01a9061e0cc8186845b069c20740938022024a10ac013076907060cf825c836b1c4485741b1861e425a0cac00f207d064e187906281c3069c07040df834e037a06ec1a701b905ae0d1816a832306840ca4181834206420b7c7190c4504fe0d2813e8273069409c413b834a04ea0b6c7150dd5051e3898706827b1c5c35741198342064a088c7130e09042e389870281971c4c38040b18e261bfa054c7150dd1022638a86e6810b07ac1c3879f010320443bc4079870e162c83b87a480bf16c47d1404b8f360e1a024c3870f4e1e9201ec4b90a2a25ca01dc03d0076012c022c62f0b5900ee01e804b0e5a00f408c8045189e316c62b86ef0076104462986d51895011602480790b26169408c805f08ae10141d18a53073201141c88333025e083a03cc049008a0e7c1c8807905de00f401180e5000e294c02587190e2e0e8c1cc85db0396004402840798232017c024804b0102008c0ee803d00f2001c52981fd010a12dc04486bf03be08ac02285930b4a115c38c87170bb218741eb83ab00220eec3d688030fda02a4394813c81530e8c1cc822918de2db410a8b3c8113017c08c8c6500d22d92042c3a50b420e7c09f81208103164c2d2811900be115c2d084e501021afc22f87088103164c2d2845719262d9424a845e80f301142c985a50232017c22b803d0b420e641c880e504ae139419980790d7e117c0884079992a1dd40b7405f8152012601e81190096012417f8146809304641d183990722011402482530301012602f803d009601e42048493007a017c02280b100f21014204839907220ccc1078211045602141cf82ed07460224397801d0102048400380490362081a044c391073e0bb404490210ece19ac22f85f10efd02161c8839f05da0014072903901761cbc04180890ece1bbc0da407981620e441cf804505da00f4025839901960ccc108820f045602d405b872b000e01e4249812480f31cbc0428767097e01e45cc40cb80be00f402587190e2e16842c9840701961394072866c819701141cc8391066602c41c8839f008a0bb401e8211016a02dc3ce8391073e0bb4397816f187e186c61340b1808a04641cc839106661ee4053c22b0421017e2d281190b26114401e804b07460e4402f8253008a070424a80a70162124c08c85a50b2611441c8839f00be011417681c1092a042a058c391073e0bb405880cb06ca012c3f586ef046a12448548c1e8217012c22f8c230a223f62065c613183902c638a8089146a1acc51740a787220e7c17680b080bf164c2cd85330b4a04642c98451008a017c0538391073e0bb401e85a107320ccc108820f0456044406584b709ca039400e8007010a0b1c613810b1821044664f8c6d021710ac2fd40cb88be10ac6378c11058e05ba053c391073230fc617842b0195017e1c8839f05da046405340458e3600f601e80450c5a109a022c03d008a012c7ea906518a5011602f8a53021605b40228433169616c45b14045808a00f42c985a5023205b422b840900be012c088873f00961c6438b82110396176a088c16d0b260e441d280450b4a046422b84090326142c02f85a109ba012c22f8c7d12e61d7c011811103fa07720b6c045007a017c02582450082083439f8a5307460e64203812f883208a2085c045007a04bc02f8119186e31d43a6810b0f622d92085c04b0d0e0104160831b202e0a0c285878508122074210901e808b164c2cd852f0232017c01e812f008a042c35f85a50b26114452985a109ba012c38c87170e2a1c4c1d283910d92189c0c985ff0bb61b74011811103961c9c15384b9027b32642d98c0282230e942d0839f027e048a085c05f081a00f202fc03d00be09f4607405f807a012c38c871704fa0bec60a805f0a1604f2059c3d7077d017e38a87130d92189c181403d80be00f42fa40a980960e942d283a30165017e01e8119094900f608c85a50b36164c02f80a9051a115c088803c80a308a4106403d80be02a4146816d00961c5c38c805f0e2602a402882e90bb20f5c5298697096e17ac2cd85930a5a169408c828d08ae08b408586bf007a0eec18d87ab103a1d3c3c287c905160a9e5fa85b318f10a2e24182810c9e0a9a085c399073e0adc61b8c7518ca2d946488bf90a2a10b41508a1280a3166c2c9852d0b4a046402f80a9051a115c116804b0e321c5c38985a1073e0e4426f86930bb2176c1eb8fed00a232546408bb90d7e12ec39340518e2e1c4c2d0859309be1a4c2d28457045a014435f87270bf60ef418d87ab103a1e141458c3109762e72028cc6516ca0144085428d845a1cea054c50f184e017c11680a9051a0f7422c450f80be08b4054828d0842150c38b87150b36164c1cc83910a620ccc108822b0a1e30546058c1f0abe2efa146c59b0b260442145c2c1050502a608c805f045a) (ReplayFast.packedGroup 6 0xdd4183803a93d302240b6858d0a9a051c36849e786fa15f408c49e38a9a02a24edc21b13b5277e1078211043e086c4eec2430579265e2dd81f506260c344cb81ba93b7087c2dd81f504121d7c0ec800106da06ec18382bc90e7088443949bd8b6e419a439c20d041e21cc4de49cf8aaa273a057c269015e03724ecc37b06e608424eac5050a0208524a8c37512a1274636686d10c4e05b24dfc013137606f40dc820f068e26fa4e7c509015227361a5820e938f271c20249cb8ad60e9c27c84f7042927260c18573042a13dc1d349c780260edc20387cf09fe15b42a48469074d270e202840907a20f544b1c56b12c527062bb87be937b003c11087e5136a26f40de47d78fae0f724dec347137926fe107820d06de26f613382bc937706f418781b89373002c10081ba936b088400787e5061e06f24d9c005003a1c2424e84f709c9237601388dc935b007c2e0825103bd26ae2a883a6935306e41a681ba934f136c090499983ea16ec0dc8997800207724cac515090d0136026813e83f300640fc81d68f83171c3e04039825200e24afc245003e17044af8040932716ec832498d8a561c224c4c211069208324bac5c10c2d258e27c83c687c7105c1f183a692c3171c013821112bf076c106836d12bb0c241364959842209b410648d9848e17044ab88d906e20644106802303be076c16b826c92af15ec2be861684db09b41a482bc92a707d42dd85de92a30db41084949843608324a3c01f126124de0d381a5003224da4a2cb1b0ff62c3a49dcbbd02ae2dda49bc00b126d1fee0d081a50ff524de0f980549267069c0d08931848a02e2491c5b117cd23a60d381a311d20654485cb1f00c62f02481c4bb12e523a65f385b1186523960d081a51fb63f1c1e081c701fa03fc45648db834e06840d288db1086026c45c48e38c6e126a46ec5c707a12366123821091ab04141e088a9873e1eca44dc4f7112f15cc1d348938c6a0a62448c3710ae20602447c2b10529223631a829686a70d4c848488981c21e96134820c8b13160c2c385890d6a0d7c3d2487b81ca1354317849a90f30844106834904de08a2284c35501510c662848319027d1a4e13b80e089fb142427e86928b9302a42e48657a0ca05b2091c6570b59047e08f8005024521de295840690eb18b48264873841a0dbc107486f8a96154424e486b8122023413780de8f3f07ec16c81dc807700ec3cf466b807619aa293c03b0a4d0f1e01d83c6830700ec0c145a9807641f222fc03b08bd0e9e01d85a8857b00ec1d342bb857a0e4c15d486989720eea433c50b08421022432c2351239216e40189a490b30514498485793ce27a435989e4906b10d40c2810d0f891f563ea83c4904f10841de482588320732411c56906d6424a40ec8f901f222a240dc8ef01f6228a408c8e912a6052c4a8480f81b2015a406c013037100fe25f82cd022900ee01f803a900b136c176480394da050c4a147fb85be046a3fcc02703b91fde0b9822b01811fbe37787588fdb006400347eb883210123f4c4b7077d1f9e01383d28fcb088400781b88fbf002c3ef46738dde19ca3f0c2c70e3d1f7e0f981b88fbb12dc16087db88421c7a3bdc1e10ef51f66073849e8227044c0c047d7a1560a2a3eac91b10691f4e3078146870b067c153828d15f20d0c06a838502611f3e00983b284d709ac0b747c1804e077a3dfc37902311eee1eb85dc8f73030405d87b784d203823dac69b0ced1ec62e7827e8f5b049c02d47ab83ea1d7c0ee81bb060e0dd417747a78bee19e23d2c3dd2156421a3d1c2c905051e860c080c08f3f0d3413283a68f3b16fc1e8479b96562ca41d34799979e2f341d34797858e09fa3c9c5af17b11e2e18887878a0604ea3c0c4710eff09c40b7477b853a06ea3bcc78d0ee11dd615881ba8ebf16ec3af476d861206ea3b5c4bd059a04123b3c4b9077d1d9623583d08ebf07d40ed475da0da103a3aac2b1052d1d3e10182b3856606ea3a6c47304591d2e1eb84b707a51d2625787128e8b039c14d4743885608c236ec3f70db91cfe36886c9069605b239dc30d02791cd607382988e67127424c8003096e0bd605983b485e30bd41c582f08e6316bc748472f895e0ed2395c3e507651c9e25783b68e370c5c09e471987ae0eca389c7130939149e29085270b511c5e257871589361c4e00183b68e1318cc24f470783f6076a382c5bb03f60b5c0ee4703853a09fa380c47102dd1bfe235816e8def167c27046f58b5e374a379c5af1e791bb60fb81da8dd704f42f046e98946120a373c0270d5d0f9e00683e707691b8e1f083d08dbf16e41f283d08dbb00341da46bf88ce0eca357c5b91ff11a8e01080251b4d1a8616681c88d3f301c0824697874a0972338c78d092119be1d287968cdb16bc790466b80220ed41d984f70aa216a2311c4fb02791876150827e8c37120c309c3d709420ed2308c1e103b917fe1df85fb9032120a2fac78904fd17ae18482ee81df09fc07784828b4b11cc06f45a1901a42ac1ee441d883a0eda2cdc35502d9164e25182a31505162e3e188368abf0c6c248454580260eda296c013037914462e783be8a1f09fc3a28102894b0f9c00d8056892b145c2434493885a0f02248c679090e1bb428586d081930674064446189de118210cc70d043105a60cd816888bf0c3c83044598e1e))) (q (q (ReplayFast.packedGroup 6 0x107a514c54b042a11bc4e54a2780163f7a512c24904760af220ec0110839288e32f83130cc9287620c840292bb084c18d820e91370db40de895d037521be233863310de18cc384889b0939275e25483b4913300247ef47238a2a121482186bc8cdf0d542a98555076e1514817448187120cbc4ec89d0864b0d74192866f03090ffe2ce859507fe11ec240852e8e3316e41f285dc89030ffc2858723084210044eb88990942120424287c91fb61c641de44818a160ffc39189d7113216742d1847b094210840008003143a12d42408543142522663918401076e069c0d180930fe6000c0008899034e068c04989d707721c8c21083ff08f6168c2ca81a1034a02e41158a23023a046c25b84dd05820ba438f8b1a944722640d381a30126275c391842107fe142c4818b0e91331c8c2008545034e068c04989d708420ffc285806311320004001800d0fe628742d1847b0772165426f839d034e06841d081a5128e081c5dd8bbd16e22b8c5c881e3097604a44604a1d8342069450e811c913322643914481878220642404a1d896e25ca308c2c10c2206b250dc1a70342251a4ebc9d70e4610044fb8a17919e1fca4ebc8cf129b2c8c0318bc4900b0e740d0838f034a009408d880502391c8e0d381a313ae024c39148e183420694522899f01f22382487c4b70239239608d811f004a137245bc1a1034a22dc07e898e8e470ffc0d381a10a161c8c3f94843803a02ea3f9c8e50fe51f762dc90408e47251c4a287dd017e02ec115801d121e284c1c7839d05e611ec2d1859509ba1c8c24387c91fb63f1c4218c21166e2ecc4a681c89087069c0d283bf142e2b7c01880331085285e0d386a116362b9c4a680311105243e1c7839d05e611ec2d1859509ba069c0d18b2318aa2e7c60684bd059a243a391c47b0b46165426e8a1718aa2e7c60684bd0e45285e1c7839d05e6069c50984870f923f6c6038fc7038a2c6c5cb8ae7129a0efc441802f0205284e25c84bb1765275e2db85ad07fe11ec2ca859d0c5a14c24a6c1a70342068c0d2894c936312ec1628592935f12ec162901692cf0f5c0f085de929b2074038886087ff16542ce83ff0b6e16b4316862f0a6124c62d1859d096a0ec2472c06300c22d123f9cb0700ce2c4a3eec1a7034240923cdc1a7034224c21ffc8e507fe16541ce81a703420e5c1d0838f0fba019c0318b070f3625144a3852b1676042c3f98b2f1263093422480be8fe72c6c5918b370b4616541ce838f0dde1fcc00e8b0f05e6139416690b88fe7069c0d081a5017202ec11584210e521fc43f99027202208c40e48b0f0582039408d47dd91ca0ffc0d381a1034a2c4c0308b45128a251c5e68bc5177a24c400e817101ca046c05d822b0fba0472498cbbd178a2f742d18595073a069c0d1838f05e613945c882cd126125160d381a10042110c05d4931897e243e4418071123d23961ff88cf834e068c04947bd95ee16c457243ff87fe069c0d187bd16b2018446747bd87fe01940348b07034e068c0ca8b490b622d821ffc3ff121e01940358b13034e068c008808c87ff069c0d088e5017602e42ca85a7049a114448789310f7a134c1ff48e9853e0a023dec1a7034606545f985b118e10ffe0d3806b034224cc05d84210816142c1ff87bd1f8e2ef40d381a1017208ac0e48feb01ce23a41628b90926301ac482c0651625134e0d081a501ca134a472c40b034e068c2858001003e0054010801d126208441268905073a069c0d183a100ca01ac5c88b13177a2b8c5e28bd5032a10ac1038bbb07fe078c47287bc92630e740d381a103460e84487806500d62e445898bbd15c62f1404581950412081c5dd80bf03c6108447287bd07fd243e0d381a3120b2f2403188cf964e06545f785b118bd23263528660917f16f40224757959e1d5a45ac34302a9229e1a283dc910302e456c487d8c560a5a429c421017521060d381a51362233c01688808133000c000839d034e06840d183a1034a004c006801116162b54420885311e6229c094802d161e241408d8207039605c404c890e908300340088ad5071e0e841ce839700262c5c42081e103c6232458d4841801a004456a8b0b0026000c000839d034e06841cb83a1034a210409480eb161e046c45a82b510fa259c4d78207039605c44eb809981322c1a45ac00100060044587800d0ff62532420c00d0022004c000839d034e06841d081a5108222fc45a8207012e24c458348c98022004c0df80030002168c50985bb0bbe07744a288c905c21d6c39d48c996160e3c1d0839d072e2c5c0d282b5163e0a7c46449459616000c000839d034e0e5c09480eb005a251415a887c94272c2c1ce8397034a22fc09480eb128a0ad44d7494d873a06840d1839707420e3c0098011162e081c56a8b1b03c624144a68a1182822c4a505c63506521b2a503c30b03b902be23680ae940b0c3c18381dc94030fb400d83d08ca7176c2ee85050626194c09e8631057127fe6c981751c31218643080f91085139e13184650789138e273858f09c527f600b81248c8f106432349f98b8e009c29a85330ada13341ea42278b1a166422a4225844a089c15e49f7888610124fac3c313921f3c2a8821493e7171483349f1889210124f7c4bb090527b6238826a8fbf16ec0ee41f383e6002c00c85bb0ebe06ec3ef89eb83ba) (ReplayFast.packedGroup 6 0x354042819703460e5c2ce835d03260dfc17c830505fa25c44d1896b0ba6268423285e9019a0e0c3348683133a158420888370f86061c302c65b02d90e0e0d081a3028617a406681a710c6119419b85a3032e0e0c39d8187134a1b3431d8c9d07ba20a4415891b0f861bc427345e98b4616541c7868114721cea0c9c09b0286068404281a303260d6c1ac835f12b625c406681cb068626842f489a50aca18142ca839d071e042c17686350d9d181637c85e3191915962ca838f0ac917a61cb859d0b170b3c0b64565828e044431686ce8687169c1d0860502dd064e04d814306ba069c0d08863010a065c0d183970b4e16741d0819304aa098c4ad89a102de17542f786070c0a262c4c880cd13a2118c2b280a9081e061c2c541938136050c1ae81a70342218c19b80d5032e055412e834303a2158c4c581930bae268a191c3dd1349064e04d8143034203540d38863032e0d7419b8155068609740e88563131617544d0804b0f2a01244168817072e16740c9816d0c7611620c9c09b066e050c04281a10346061c4d2821907ba19042f3863b12d620440c982790645158e0178463084f04c4206c15701ad0d760d087110e1e26842e989a2863b00b412f88b50261026e0d1809b128616741cb80a902da189c36882cf8b2a0e3c2a18a38813706840d188fb06ba069c42a80d50b4e1b4c19c809b12820c1427a82cf0d9a0c7412d825504c62424488893f0c0a1dfa18ec6d309ea0c1438681a3073a065c1cb8049102e116431d864112321b3c31a82b8859f068c0d080850b2a0e3c64682cf021603340d081a311f615a438681a710aa065c18e893f04c611940248079102e1b6c22c431d8342068c47d85690e1a069c42a81970b4e0e840b785ef081e20cc41b883920e6012422c82550db624443e1860708b624e2167c70d0346069c42a80850342065c2d38669084e202c40b882f0092096c12a82631212244449f877f0c0a17bc20680cc81371b4c06a809b0d9a021464681a3034e21540d088fb059e24fc2f38909063a2c14017802d126a175c483431d863a0fdc289c1a7072e0e840d2805d00ae0814442431d802a005c5b58175176d0b3e0d181a710aa06942e985d1120e01740168b0481371b4c2d18595073a0e3c04d810b027a189c367409b8da606840d188fb01aa02140d2867b0d0219fc490811f01f21b3c5db40858b2a0e3c3588085021604442de809b0cf616b204dc0850b3a0e5c35880a90342068c04d82cf02a2052c35b8900859f1ac42ca838f021619a408881a703460e14167831d028a2144232845b125a180c49442cf859e0b42286c1a70342217c1318982870b06840d18985028a24ba18fc1a10346216218ec1a70342217c232845b1306180c4bd42d18342068c0d288a5028a22ca167c5130a1a065c06842a78382055c096409b8d6216541c78085021619a4088859d072e02a40d081a301360c8418e831f054e0b3c4a0814313450b3e06a8669034e065c0d1870f060a13d4213880b1026205c418891b00920b4406883850286159c2b1817910aa24e449e82cf04aa183c346890c870b17bc0d381a110c6139c12a89a10c0a256a168c5ef034e0684168814310c6139c22d89a10c062642168c5ef034e068c42a84e708b624fc3018938854f16741cb86b1015206840d1818712861b5c36c85431909061e0a18547134903560d081a3034a22ec0a188aa81a31c3c18284f520e9026e2f781a70342065c0d181a51302221c536892b11ae29ac3868547060a13d42138813102a246c2738a690c0629642b3845b0f8502162ce83970d6202a40d381a1032e068c2d381a5019a1c2c35a86b31302221c536892b11ae15a42a3808501aa096c131825f04aa17a453489b710ae1dfc2e985d50c0e29ac52b8a5909ea00bc231809b054e0e1457c815701a103560d1892b0b3a0e5c35880a914da151c1a281a1130215a41b581a511ae069c443870b032e03540248817030e29a41688a6b0ba2295c23184f300f10b462ce83970d6202a453681a511ae13d431e8458830f065c02487ff034e139c44340d5834226042b481a511ae069c443870b032e0c0418289b714d6174c53484650bae0f1452b87fd09e61f0a042c59d072e1ac405481a10346033435a86b3125629b42a38345130215a41b581a511ae069c443870b0b2a065c2d383a10bde05bc53485f304c611942f8885714b202142288455012a0b44153827d00f22be456780d50256061a168c4eb09e6298c1e18a5684af035457c8256810b16741cb86b101521ad435985a7074217bc0b78a690be2069c44382630be61bbc0d08981034624ac53683450ad20dac0d288d70e16065c1c7869704a606fc04289b70396288407c82f9009620c4168408584c600b418080848d2f17bc0d388870b4e0e840b78a6904c6068c4958345034a235c0d08981032e02544a282450d2e28842f18c491912305c48e871f186603ec1718baa8d2f03e417c8697030d1ad60d081a30d721ad442d46b38342068c359885990b2261a52ac41900221fac20389f70b520eca529c4b90dd1294613282288a9f153c84849ff93fe383a527c54f06a529261888a418a0604fa51dc24503b528e60858fcd028d045e08b8577030128de13780e0946b12c425983a69467093410843d587a611a41ea4a31880e119c2044a2f8a96)) (q (ReplayFast.packedGroup 6 0x217c0438081070a0c1404e858108ca116c231898312f625dc0b780b50c0e17242f780cd12aa0c7c1b48255068a1d7204ec07305a202041c284f5060a021c0d081a3013623c429e81a710be02140cb85a707420274066855d0f860adc41b8777214a03440b785ef081e0e042b1813112ee00b42ea894a81a301cc1688081070a13d40cb81a10346026c478853d010e0274066855d0f861ff440a8305034e217c4c184590b5e06d204ec07305a202041c281a10346026c478853d0b2a065c1c780d5013a051c33480d0813b021c03982d101020e1427a81a10346026c478853d032e035415b90a50eee1f0c40a8305034e217c0ae897b02aa0d0c096895508b20c7c12a809d0c7e158c069897d02be25da0aac1a1013617bc043807305a202041c284f5034623c429e819701aa1f0c3fe815482bb17bc043807305a202041c284f50342068c04d88f10a7a065c06a87c30ffa02d40aac9830a1a0f12098d0a50eee109a06bc1470d121a142d640d581360684039855b12f602d42ac897f0b2a0e5c2ce838f01aa051c08886850a8605b436740d5813614340d0898300e60b44040838509ea0c140d188f10a7a069c42f80850bde16d409684e7063e1ff43fa834503a242ac09882190c7618fc32085e50bce25f44b2897902ba204205ac5a70742180c0b74081810e068404d80730346055404080d50ab215744bf81870199021e0d0809b03460e5c2ce870b0e1a03342c589868103068404d81a300e60b4404284ef09d613cc4be897f12ee061c066815f0ba214340d08983030e05540d3885f0b2a0e5c2d3859d07420e3c0d285d7129600b418080d70e72074404087fd03d607b41e281bf035217bc2f985f112aa25ec12983c3016a114410789d1080e08a4582808700a9057e0d081a710be068c4788075075225e20aac1a1034e217c2328463130617444bb40d580e606840d1809b11e214f40d3885f05a2065c3e1828b056e20ac3be90490fc61ddc85280d51306174c2e8894b12ee097c180856281ab01cc0d081a3013623c429e81a710be0b4404285a3073a0e5c2ce861904c6035431d816d027a0c7c2db82190bca179c4bc881102aa25f40ae896505fa158c1d4897682bb06840d3885f073a0e5c0ae806f01ae00b415f81af129505761cb83a1045206bc1d485dc82ab06840d3885f034623c41cb83a101da19340b4896500de08a40d481af129600b418081ec81ab06840d188f1072e1674453898702da19644be80ed094d03263ea840e8137053c039c1a1034601cc4c080c914d2026c1b58367019a0d0c4f2409b834601cc49581a11302169c1d080c914d205bc0968803068a151c2f781a511ae026c53584f5060a03540d38887010a065c0aa80cd0ad2103c41b88390f86012422d825514b2181c4f241558b4e0e840b781a7110e06844c081970686180c4f28a5904aa159c22d80788263168422c412d872e16740548fcd02d903260d2807311ae026c53584f5060a03540d1892b034e221c0d08981032e0e5c2ce826308ca032440180a902da189c098812d067a0d040ac815d141a271485d802b005a26dc82d81b0826306844c081a306d60b3c066412d82621194131807904ba056c0af81d117b607040ba812c8263098c09840c984c613d41828345019204c60bf817d02f209740e88bdb054d03261a2854708ca098c27a830500f20adc0bd81770eee07040ab80c88137035403981a511ae068c49581a7110e06844c080850b460e740cb83970b3a095c04d830105f20bf44db8a21141a174c2f48a69019a11942b4813102da04f42eb88030cd2295c2a384f3104504c60d288d7034624ac0d08981032e18ec32e865b14be200c2a084ef0fad035603981a1130202140d183970b4e16741d087110e161c345698a69019a200c0b786010cad026e039831d04ae026c0d288d7034624ac0d38887034226040428197072e16741d0825d210e05540e88bdb026242ac0408a57032626dc016846114be03540b688030ba2151c10c81ed14d206a423285e701ae27140378228832701cc18e82570136064a18ec1a11302068c1b58363019a17a45104257834601cc49581a113020e5c2ce833d068a283430288028327069446b81a31256069c443819704ba04c42eb8a5682632f6c0e884f30ac5035631d86591006151c1ee409b834e221c12f8263136e174c5344073810a069c0d081970346035404d8143066e218c039857f0b0e160c27784eb09e613d44cd899d1316268c0988187019a064c12b804904be098c4a785d51341095e0d083010bae253a0c9c5a3073a068441c882d082219a409e863b0cb20c8a0c3c5a30b2a0e741c7867f147204f2098c1a103460d641af89710bd20332039c1a10136050c0d38863066e0354042839d032e068c1cb8187129e00b412f83010326033412b89a10e22119418e835912e217a44d180732176035c075873912d641cc0408459008618ec51540738602097c01681a103460e5c1d0806f00e6055c408813104521d440d4871d00850c76180825f005a097418e81d10819095e0d381a110c6065c2d383a102de180c1a18991017e256c22d853f06b62b3412b419381aa0c040d381a10286218c12f802d066e065c2d383a10e160d7c18e804904ba055c41c81d101ae1604232840f134217bc0b741878342026c0a181a710c6) (q (ReplayFast.packedGroup 6 0x6022ebc0611b5d17563a087828ba71dcc3c483aa8ba3128c4f745c9897e0b2446a45bd897e04122d2c1e10f5916062c084088b431a7c3c2458b85b2077a2c4c7b30fa210322c3c12701e5160e12281688b0328cc126857f912203022b2c7c9202e301c2b1c14d020904ee1648aca81b30364002800302750d0e198820e82770d0c09d80588ac30b84343455d89760f022adc4bb149a27ba2acc3790301155e25d83be8aa7091c0ef454189720f02045c08b011e155c848453f881210142b5854b0a61024604585a5012114f60d181a7011514ee1a382568a6f10142b685308a6b07ec0ec450d8e8203ca284c1f7057913d617081d8869b0d341a3820e89e71b5435e44efa00e120a275c3750075139e1bd869089b70db415e435386a6023a269c4091462225a253c01903b911961bd811088c7091c4c4446181ce0b8414b445983fa016a213c0e7052d105601283eb09920f4a208c5490aa2101a207c439082a1012206c3c110ce121a1f6c33103dd0f8e295887710de102200dc01b07da0f4a1efc4db07bb00941e943ab87560a0a1e2c06b1b650eae0e480a78636029a1c2c3210a32405a1c1c53100850e06190851914050dfe4b1840886d3163c298419f843a08f4106417b861205ea083c19f020d0d9e2d5865286cb00844d9435f87c20f8a0d7c467035d064e314819286bb28dc444435b92c21f021acc23912910d0e004880e810316dc04040738b6e01ca1a0c01f14750cde31b87d886470fcc4eb431f92be26b218ec5b70f3d0c1607187fa8603068446c42fd8c56223a17cc24712e90b461bd87d282d3008c0b4415f81c6057a08bc377022d0b3e01284d2856f16e450042a78b8e1f9a0f9c93703e50a3623c869284fb039c47142638aaa142212bc6370e890866011870483df18dc39a41ed83ba077c0f881ef13b904ee18a813a83d70d540e8c553015106d61a382be835f11a41d94193895e126c0c3c003076905fe21982350e3d05f61938a2482f716ac1ba826705e60bb415e80e3064e0a6422f820e82f314dc2c6853482ef12fc1df40cf819e1dba0b4c5c505d2077a0afc63105c60a5a0aec62b0cc5055620983b3029711a42024131849a02fa096c5470755041e1318465020d048e0d081a50002000c08e40d78b8a16b2068c6290e9103362de8360819316cc5dd40b58892102204ec6ef0cf1021e15884b4810b12bc0b64049818a2d12021c1a300862f440d38049179216c45dd81951209020635285d880e71a942ed404980862f4420480810f262f44107821100e62ef41228b45009208840308b1280e70e84108822b0842083c1ce8397071e06fc1298945178a01cc2d68085010e0f5c10a84a1095e1e642db8bdd0972026e2fd83c0810f01cc03f82c1111e2f0416385b717b902160d381a3072e0e8404982288103084411584090842010c5e8860d0882091c5e28bbd0b5a1e4c039c39d072e0e841c786250c5218ac5ee8799178212e43f040498b622eea021c1a70342068c0428073010205440a58849008623f41318465010e01242f7809b019a0d7c064409b809217bc04381a300e602040a881a70342052c424804311fa11943888197072e167404e85b509ce1ff43e1853b0a72240447b845d02d901262ca838f016a01242a18146809302d431d809b010e068c039808102a2069c0d0814b1092010c47e846504c61c440d2889d010a065c1cb859d019a27441af80a9120214ec19c83dd105620b42dd85b90f8601246128c5909d613cc18082f9022902d604d8087034601cc0408151034e06840a58849008623f423282630e22069444e80850b460e741cb859d02da02d448080cd0a760ce41af80d109ea16dc09e88fe8137021c0d18073010205440d381a10296212402188fd08ca098c38881a5113a02142d1839d072e167404d816d120214ec19c80b5019a0d7c06884eb09ea23e447f813d01ab19f42d640d1834206940d1889d0b46065c13e8079105e0be4182841111de23fc334873a816b16741cb816d0ac902760d181a1034a227427584f511f2061c47f409b810e068c039808102a2069c0d0814b1092010c47e846504c61c440d2889d010a065c31d809b120214ec19c83dd10561f0c27784eb09ea23dc47c88ff0cba061c47680cd05fa162204dc59d072e4194054408780e602040a881a30342052c2ca838f0ab2157447c80cd01ae068c0398081029605440d0855b11ea157406683970b3a18240438339066a2404476812302d9021e040807302a2052c0d081a30aba03342ad88f50c1e23ac1ad85ef034a22742ac88f9030e23fc18281a71092010c47e846504c6065c823404380e602040a581510342068c2d383a102de010c2ae855b019a180c47a404380e602040a8814b0136021c0d081a30b4e0e840b7812d12020ce429d870d034e21240d2889d010a065c3e1828d10561df41b283dd008623cc01783de808718ec0d081a30b4e0e840b7812d1202069c42481a5113a0e741cb85d10baa23fc4738641005a097c0218a2b11d9026e0d081a50346227427984f511e6174447f40878102068403981510296068c2d383a102de04b448083390e1a17bc0d38849034a227404281970b02116c23188f511e602d430385d1019a23ac47f835f04aa0c143ae408180e602140d381a1032e068c1cb85a70b3a0e84168809b11e2) (ReplayFast.packedGroup 6 0x16542d38453034210bc46d8a2d01f2263a495c2c5059a30ea494c2e3023510be4948c41085e3132494c42d0866318a490c2c518751f6e11587da9237005c02b48b7834222dc4b6442f885610bc5aa412f872e0e840974919834e06844a381a30b621fcc0498bd100d6317a421c1a70342210a488c5950b4e16e42da84568d9310242ca85a7071e16b43648609028e170c22b42518b2a069c0d085a7003e02e405d825108a12436285831b0085242601289a6920f18c414b47558c561d52449c551096907c60f882a9112606ea482c57309c1073e2d581cf052d2406158815c8a77140c08f446185c214ec23044f58b8a13d247fc1dd04ce077a47ec08913c612b405448938002000c0ee85ab052d147613980e08653005c08d43038652224a145c28b0606147247dc36d05e5229e2f08479114d23e6110820a913718ac158889a91ef12f424144ad895a223a26dc30709b513ae183834309d6412a387c4a30e1d092e174802303b90906315829883b309040fb81d8847b092c11e48f591e63b3476185151d8123ce58c851b0a323d020fcc2d303f1195632a804084870cac121821091e3004c0dd48858c6e039c24e460788222212135c46b0c0e09aa477c54b080214ca476c54b0a6523ae15881b690f7039c43d84d505c6057c4fe8a49023d236646c817891cf3b2c3778ec686d315241b484b491c7422429848d98a62235e2a584049193087c10745e58172179405e44278c6e109a45dc01f03ad22d6318829a9167008c16f81d6915718c482648a784ee0372452c32b0662042a44dc89b0531225e31480050936000442d488f8c521272444c27f0f0a3f6c0bb40ab811a11b4055886a910f18a4257849a910b13dc269486f8a9213dc2b583a690b7216c1da4867946242642044661860e0c3433048638cba177a42fc963082e060c204485b876e258c24e48598ae611523b2c3b5076613dc4d5475187d21d942ec470588320eca1d5c5b90ca50a1e25d82c50755074e143875082f7074c0bd41078e22041a1b2c63306c90a1e2dd828688b316e438240198032116242bca290a89093e2e2824e8ac317142b045538b82154a230c62f08c1129600684a48e2f18a438b44158b72105200dc5b900350f7e2e183de863f286c18f430580460c1242ac2470b82076a2f5c687068201042c5836d0bd508f611e82bc8d27009c49986928f7711043ce458b8b8a007c12289330b161eea428c0671b9516860358f368acb01ac7a3450980ce371223ac4750efd129e2dd8341003e24cc12781fb0a11053e25d82c50aca054c0a785a083fb16ec0fe84a6902b007c2dd881490930b243cf87730f12072405387a29067081400581ba8f770d04122824f12b1194e01086528bfb17f43dd48119066204241cce7d01c63b92417cecf01c639d2408c005000620bc40848379efa038c752483381c620423ecc0e30fb120c60358e88905f1acc0fa85bb04320e5c0dd9065057120b616385d2905701ac78c4829885601da411c4210135205e3d787b31ffa070e80881c28f773f6c7e383bd0f76071240ac933048a01041a0820d065e07ec136481389720b1c1d5c3ab0b1120463a885bb1fb9159625d8565090d13be332865f053a1a6c13f8a870ced09ee25c84ef09061f243e88fc7074609ec3cb47778cee0f5c34d85de833b07d43ef419b8336067213dc29d04f61dda0cec19d01e113be25c84ef0c89093e173824f03bd200e2388802901f145421589028d6f0b1435b480b8bbe200e13a816e8fff01ac7d746f989720b1c37c84828ffb12e43f747fb8c4a23223fac5431cd91ace2dd86b28fcf1894352865e8fc711ec07447518b761d4206bc62501ad1f860718e7c8fb301ac75647d78c6213b23eacecb0d423aea3e9c27301bd02c62ba80b08f8711f4241465b8cb6083a3ddc1e10f751eb618d86448f5701ac7a1479f897a0e644e9876b029e121a3cac0f701d11e4e0338dd08f07019c6ea4619859212f454145fd8c3217f20e1c2c70c8a1e5c18d829d038608423bec2c720091dde80a81ba8edf145404e8657090d1d7609481028ea3001400187aa8e9307d40dc45d5825209fc2ea80f28e8b01ac0338df28e3b03dc38e47399dfe01a46df473580d63e8a38ec27901d10e0e1c7859d072e0ccc1c1470f85460e02386c57502211a36164868c8e0b0fac35585d88df3274c2e946db8f1a027236cc0651a4d0d6e123835a8daf1894352866286ff2514221837f13ed1b4e0318cf88d7b3b840718e788d6f071c3bd827e8d6b08840de468f8d4a1a3a143c005000607d40ee8287037507ae33181eb0cc11ace3af81f5037627ac0dc469f859a071a34bca0500751a4e122835a8513000c11089b5037a0a241568a2504151a3674082c51db5070e11581c303751a2670780e31c611a1675e80e31ce51a0675080e71d5519fe151827e8cfb04a4079444d889a10f41d3467b80c633f232dc20d06361e4232bc9d3100d194e22189451385193616285d28c830b148024581800a11242c0463f8592027231ece4d01ce396a2f4c5e901ca039c74243fd87fa121a307cec301ca39ca2d0c5a10505183625d84948c0b3abc0728fa48c07383c0728e368c033c0c0728e7c8bf736142f9c0631e1117c670c80631a150eae80883a3075517a679580e31d1516f60ba85bc8bcf019c69745e58af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26628b804904260c1402a8c130c6e0ee4071801d08a2001c1ff8063093a101c1d4809880ab084c02480e30342069402a84b7023a00743cc8b5d07fe0cda02ac055022a078c24481a703461e6424a8b48900b012431b8a47170501563cc804901c60c140d081a500aa2b6457387e9803a243c2444055801a01523edc4890fe501560d281a10092038c00b811d096e0c147ef805516991ef60ca87bc8f33019c28bc51715c61b0e00b89328a2f01241098bcd0c6e038c0d381a103460e5c0d28517096e047c08e827d058200745a286c30ee6409c1de8421085a2f24202898d07522f8404984af16262f4447e8bd9018a1b5444546c380920c145de9005148e2f52244c04901c606840d284888a2f01241828bbd01c606840d28517168a122600e84890582046a28bc1a70346025403487f301262f22109c12f0772012407183050b4616540d381a10346069423d84dd11ca0474160801d002e084c5de8ae317ba12e408a81e3177612560ca87f2842706940d0804901c6168c1dc8595025e11ec26e811d003a084c0338494842706940d0804901c6168c1dc8595025e11ec26e811d003a23941608305077e1ebc3d987cd0f1a40443ed86350662412c248822b03923082097c04901c606840d2866905c618c408f8329053612dc19885170f5e1f340978ae3125e0294582412f8342012443d80e3125200741ce839707420e3c109812f0f31084e0d0804910f60694171811f096e038c318829b0662145c3d787cd0d861ea43b48929003a00040af829d0fb61fcc0d381a3032a14f45dd81ad842606b23edc0a500ce2daa361c049060a2ef460980a51849145e02481a105c606943f4811e8093012428b81a3034e1b0a364c00107691b0e049890a8a2f012428b8b1f034e068c61981951245145e0248065185911462ca81a70342169c4218171049a11420abcb7b02ae2c8a26ac9110b5912565b384b916a906b60f181ac891300740d381a102e21f6c05d448580d631021ddc1a7034a246a076c63320b5021631985c10b590126042804901ca09e41ce81a703420e3c0d2801d023a046c26a894705d9021604281a7034603b41d683a9011a1fca076c04901ca09e41cb838f07fe010c24e86330665021602480e50342069404280ed0236007417cc2f900d2019c5e442f9968a01ac5ac40ed810a03b402480e504f216541ce859d071e0bb426a862f093e26f4299408580920214168c62f09d9021607682f90092039413c839d03420e5c2ce838f034a0bb408f811b003a0eec02182d10666085431980850d910eee24483b485a3068c0d380930b2a0e5c2ce83a1071e010c1998229081218cc10682d1093a12bc39f42f98092039413c839d03420e3c0d280010246046c26a82ec81db012416780e504f20e5c1c78023000e004407683ff00860ccc203863304a30ebc24e40ed84a21fca024c04904f216dc064d067070501264028049077209e42d18595034216740d284dd01da048c08f8023058212d4064842105f2125464b84b9076a0f5c1dd87af1ffa1f34141890d0909125617c859d0b4612d42ca849505060c6c021906b076d12561dc8595034e06842d3878913a6251c22b82470ebe21fa17cc1a703422f344a3812e819309e402483b9034203b401181a7017603245e6812f80ce2d72064c27900920ee407685bb034a06842d1859509ba047c064838305f2204420284090b5a1b1c097820e85f309e402483b9034a06842d1859509ba047c07685bb0046069c05d859d100a12d41c182c1024614bc2d680430d860c6c17c82830f0a1e247ed89d3090a0ed41eb849510d22f7428b8c6a90d30ee44348a53085e2cfa24acc9717b2319c25c849490ff16cc5ba8a5317fd121624384850972325c2518b8a9083078c0e24805900a09e41c185b720c9201613c838300920ee44c980ed8b4616541ce81a1071e069426e82ed023d0126076804904f216e442040ed84f201241ce81a1071e069442080ed023e16dc2dd82ec81db168c2ca85b709b903262d18595073a06841c781a509ba0bb4011811c8093168c2ce84b500922dec4268b870b662dd203ac3ff0085012613c8397073a0ae42ce85a3096a20140768bc517b20a8c25180c9034e21fc0d189170b4e16740d28195162601d450784a5083e2b8c4a2804881db201407682a318a20a8c14f8bfb0b3a168c25a884d87ca0852076c279072e0e7415c859d0b4612d40d381a3034a231c2518c51094a2bfc07688a1109a00bc1f2891481db16540d381a1034616740d280ed02ae22bc5998145012614bc46548c78342068c48b8969028a050c501480584f20e740d381a103460e5c0d28c45100a2f341c18b7f118e129463b82b915ea0a8c4a38b5d12262ca40ca891917e5244e0d381a3018a055c42648c78b8e4192420d065070716541c1480584f2168c1ce81a3072e16741c781a5100a304c0018bcd16fe24dc63d82ed058e0f944208c77096a0ae41518a09118e03b4489484198260b1c0d281a7094a2bd41da84a1108207840e385b90ee23ff4141832120ca31fa420c841126a09fc3c287891f8e0e440e3803301e524de1f283de926b0a7414f81bb17e501560d381a500aa015c0f083d7022924ce0d381a5001a0fdc02b492f9606135457a492d8b2a16742978042925306840d2892891b712ec25f8c7a88a7) (ReplayFast.packedGroup 6 0x171402280c881f710bc2ca85a708aa021c0d288b708a603fc07d88d082b716e400485a30b2a0e741d0813d09c2177c00d82a7040d056637788e082af2d6428d8b6a82871bbc5224075866601d2043c009010e2c3c0318b90825f091c10640998c361d9a043c009010e233c5d14087801201ac5c8405587ae0852024c5b91fb900be2dc802f07a6000483285a30b3a014c39684b4805f16e400485a30b2a00ba016c02d002a24ca016c02d004200c62dc80090b461654357802f937a1cb4270402d937a012404381a70342251c00485a30b2a139401787730f12201c018802d00aa24ac60482c9184100b601886b100aa069c0d08947073a0e3c00482f3012a068c016831b042228cc11581c91812308460d84bf0cf209fc4b7891f0de20cd40a18324805b0e741c7800905e600b41418c3a805b069c0d284bf0f46220c4698c09005a071a018c1a70342251c0048bb3172e00c40e4822b209608443d68b9a806300240d381a1128e0e741c782f3025e055c31a8331028a010c14d8ba70a1600144298972805f069c0d08947073a0e3c00482f30092409c04c812f07820efc21080bb000a00bc0ab863506620a6a017c39d034e06840d183a1034a218440e802f006222e44608207032a01c4508412f873a0e3c00482f3025e05140ab84bf124230820abc00917662e5c1638b9a828b0cc412b4099a04e069c0d08947073a0e3c00482f30132069c0d2888311a600bc1df4099a04e069c0d08947073a0e3c00482f30b2a04bc0918099077a108405d83ff06c904be0048a1311b62e9a091c009172212fc5ee40998342068c0d28099114605044584099834e06840d1802f109e050442e4087834e06844a380090b2a30345cf805518520b141ff804306362f144de8c550f4624743c4822b01720d943cf8c4480930124571808706620264021408780922b8c04380998a5601ac579408780122b7c0d381a1128e2b9c57582c50092010c18d82830f0a3f6c7e3808715de00843c880b8810f069c0d081c9045602e405f800508421b84384404980122b7c0d381a1128e2b9c57a83ff00860c6c1988aeb15c60b1414183a300d62bcc4a28aef09761622004c0870092038c2ca81a10b3a069400482e310f624a43188909023e0ca414d8af5003a2bbc25b8ae306622b642988b050a3225cc210842d01310026004804900ab0cc403a4009810e01541eb804901c606840d28009024604741dd801d15b2021c02a83d70776019c5714009810e002400e801715c6019c56c409988122bca004c4b7010e01541eb809917ba2c0c1dd8009022b018c59b4099813204540978087034e068c0a287bd15a9051602a83d700920e741cb83a1071e0eec004800b0b6a1d6c58b85b3166504be04c811500aa0f5c037812f0a26083412687f2825f021c0318ae2813306840d2804901c6046c160808700aa0f5c04c87710f1a027458283bb001204bc59d40998342069402480e302360b0404c808700aa0f5c0d381c7200a07240f0822b00ba2202097c7710f1a02740318be0822b021c02a83d717aa2bec1dd800900c62cba04cc049060a021c3618ae6810f015402483050b2a069c0d081a30b3a06940438bbd013200c4019883b107a05140a1893b108a20fc08a8b1a813301541d08049060a0e740158099040e05640438bbd12762c6c0ab802f025d055e02a815900920c145de8595034e06840d1859d034a22b40a28143118622f408ac331012614ca04cc049060a021c5de81a7034606540318b1a810f026408a815703c2078c5dd804900aa0f5c2d1859d11e2021c10a411580aa01241828595034e169c1d0838f034a18dc1678bc5022a2d145238bd508ae094c2198235118a00bc43841578132012407185a30b2a06840d2815b178a04540cb81570fae23920abc049179a0b0417181c717ba1dcc25c89d302ad065e0248bcd01c6168c2ca81a1034a142c021833117c214542288bc882b701245e6805507ae038c0d081a5004a0f7c08e811b17ba12dc16081c70ee61dc44e9878d0cf2055c285804306622f84377851517aa1eec5e44157890e2f3204cc09902ad05660d381a3034a212c017889e813306840d2804901c6009408d82cf0b2a16742dc8fdd0a620264021415780aa01242ca81a70342068c2ce81a5035a084c01881e70066079441d883d028a050c422883f066214c443d88a5108e15a41b5815917d606540ab41598e1601540cb83db07b205640d0804910f62e3c40286ef171505660ad815900f10f262508214842701241d08305073a00ac1098207034e068c0ca83c90913018c59143c9842601240d381a307420c141ce802b040e06541e444518fae1024472828f09a90f2608a87f2842704bc02a81a103460694017889f028222b20d6c02b00aa0124182839d03460e840d281a903c6081c1ff812f005e227c0a488c2825f0ffc0d381a31096052443641158092038c0d081a50fd1015602a87f3022a04bc02ac055035a069c0d1819517d616c462441ad8092038c0128fea825f01544a641158342069402480e3004a046c08e82cf10860f244a2892d01330a3c2d640558a2e019c0d081a50092038c02a82c10236007409785a30b2a2394000832915b20c145a6811f096e0efc3d48769084e0a740d381a30fb6065429e81ad16910156024830500aa145c04c80671699)) (q (ReplayFast.packedGroup 6 0x211623983b29087004c41fc02306d520f6009836a907700747f547c3897a1f0c3b548238aa2052240ec4b90905204666785af19a5093e00f824e900b10cc3cc47f999ba16bc66f47f781ce00223f9c2c702fd07c616981f08fd30aa401d40b78ae213a42988179016e235a274c5710f7d0cee31a87ba84bb096419d825c832322ec0eb80230321114e22989e6871f0d1c1c744d18ada119c0a4449f8436276409842b784ce0e6c1c6826c8037003400d86dd09d20adc27b85510ae606bc0a4435f87ca16e4268862f07a60f34000800500a60d7c24f47db87ee016a347c5b70d1d136626c843f079d1ef618583a90a52101a00cc3f7001a1b7400c87ec8f770cc43d6c299060e0a6a3c3c0130a5a06e414e81e10cfa00e402ac4a100a9173e11885cf0f45130e317849d0936147c2618148860f0c1c108820f12a200ea15ec0e305ba0cac149421580b61e1c10a42a791ba0a9c23382bc8f4b09ac2f0479b8a5612721d7c337075e22123ccc231097e1ebc3c6863e86fb0b7c3e0418186fa06023c8c30902610d162a3834502cd1d962cf84fb054e115a388c02507ca1b7c35784150ae610dc1858149082e0ec2385c33306de0832044c08906aa2732359c29f05463b2234bc4ab0a8a10743898629080e1a5c35983fe8e133afc370c5b11de11b0e2d88efa8d7f16c478446b380ca349434ec5b11a611a5e03580631a7e16cc6bb466b80d6018c688461b83c6181e16384a4862f014c80e871900020c5c31186ae8baf13e40a4425186da094223fc9d308fd002600487548b530d241978130825b0d1409645a787e60ed22bec003076506062be81808b4711bc0a440dd88e603722cec467210916561a3836f026115a62dd875a878f004c01385c703b61fe447881b906ea0f1a2a4c1550a7b12a40a4452f82b6101a293c0010952141c1da4517859a12fc081439d895e0e72289c4b90d3913ae03185d689b7062426ac0b704222624199413b82761e8a269c4690291098638882610095129614f900a892b0fcc0a4448d8a46101a244c39507360ae219fc56d067d0d7e2b6854909520d7c0a4815b0d7d1216162845f839240ec08244538afa0df42c5831f028d03be3c287c901dd026625c80030f0a1e247ed89d30131114659087eb0942208a226c3ef076510be2b983b308ce0eea200c629095e0f7a0d1c3b30836068a1ffcefb0b623b021efc3df09350f8e00280bc8013002444d43df8012216a1e3c0090d2d08f6004823c877700243b243af8012181a1d3c00910cd0e8600484d2873b002444b4397801213aa1c7c00909b50e0e004885e86d70024359435b80120d6a1b2c00910e50a26004828886bf0024226432980120f8a0bdc00902f50c2e0048a3483db00240f64305801229520bec00902f90896004822485f300244ef42f380122892175c00912c50b3e0048856857b00244fa42858012276a136c00912b10946004826c845b00244e54213801227220d6c009137d069e004835e834b00244e3403b801200ea0d1c0090cd506860048526832b00241e341838012060a0adc0090b510566004909882af002422f414980120e9a098c00905790456209840481f7002407d8131022a1f72098c3e108260eca091c00900420f3c08ac86f0811042e3509051090504263b587f70d4100660fe801902120c2c3c340fb875e1012075c2e3116903760418a368127037411687a4810f0474185813e808b3de42d78f7a808710842ae402f80021aba016c0210d5d00260178093001212145e24009810e16542ce802d012614cc02285a3001200bc272838f072e010c19983370636069c0d088db01d62f845ee8bc9179a145401e87ef08422f5409882f881d716542ce802d012614cc02285a3001200bc272838f072e010c1998337010e236c03380eb012600bc2ca859d005a14cc02285a3001213941c7839700860ccc19b8067010e236c1ce81a70342068c0d28157128e0bcc0a480f9903a247a075c38f072e00b42ca859d012614cc0218333008a168c004802f09ca021c1ce81a70342068c0d288df133a24f407c8a3d05e60a144a38a1501d62cfa049c045034e068c04980fb022a2f7207dc10b005e068c0d380930912042c0d181a7012600b402285a30012165401784e5072e0e3c1ff806300860ccc07d83371651042e0d181a7012616541c78045005a042c2d18009005e1394043839d03422f845e281230fe6251c3cd82f302b22f52016c1a7034600b40498194806300347ef402d805a0be2017c02f002600441c7815b072e00c4199821114a2083a018c001006100be0ad8397071e06b4021833307ca00ba0d6c5950b3a06b4299852f03cf18cc10b41ad8b7206b42ca80090b46011429584e10b5a189c1f2893108020f320d6c15b0706014c246821682b716e42d6815b0026168c2ce862b0c6e12d4029415b808a065c0d685950012168c27081a5034e12941ce83a1071e0bcc10385b907ca1abc0ad85df0002001431580530cba0a5a0d6c5950012168c022819709c21b9a0cbc637042d065601687f281f7021c25d81a70346024c2048b3b084214644b940458b6e40f402240758b8a40f2022c045142e0e5c1c7802d00e90116004839d071e011417580870b4616541688383005a419c316904d0b86137c07d8b4d168a2d545ae814f16a103260018250808b) (ReplayFast.packedGroup 6 0xdc0b981050202025c3f581291fb600ac1b280d301e23f1471a81618b623972078ce5f00d6389a069c0d300d601a40028003077e0f5c6c8887b0765034e72182c5059a16d4726903d1cc5025e3e48c07097600dc0b98101025204141608fdb012e0efc3e48fdb000a000c1eb870500da034c7e28e5d107a16c471a40d39b3a02ce2dd8686812f12ec001809500d20f042ab843307ae1c141808e5e806f12ec3e48fdb016600da025c00510a61ee201bc0370b76000c1da84a1006e010c02587c91fb612ec04b870501e2034c0b0806910be397a0b0cd9d1f8a3662078c03700861d4a04bc003076600ac0028079018202ec23987b680f3000c1da84a101a601e4030885f1a2901e6002883d1b2601c62d88d9a80971f2425d87c70e82301c17d8005000604a4081810105821cf41eb83b50096128407881410b7607740f080350186025c03880bb19e5012e0378003076a0ecc38284a10816012c036c5c101a5012e09487c70e8203c433e833d0f92301c25d810305ee04040a0836303320b043e582ff05f63f6c1dc800500f23f141e080a1086206140368763159e0e942c2854715f2012c0b080350186070412d80bb0bda37d20b0c04b053a0784130825d03d223c42f6889e80f30bec0028079000a030c04b80bb1b79010e3e48fdb0085034e0028553048e04bc0ed870704a2084203cc03503c21f7a01bc7c91fb600dc2ae406d8f8e1d043e48c07025203c433e810302020cf41b181850eae059a01bc4bb0f92301c17d8005084201b403c806500d60fec0348423085205840f28129020604041b181850ec21d8c567904915f2066c1eb8039006e097c069419b82521f1c3a0800500060ed41d984a101e219f40cd82f7067a0d140b385850096095405d8db084ab04a43e387410f960bfc3e482fb0056030c06e80350f0e09640f482610bda3c720f2ce4702c636520b0c7c91fb6001400183bf07ae04341da82c3059612840b08e271b22058e12680c082c31f1c3a087c91f8e301c17d812901e219f40cd8101067a06143b08acf2092059c2c2804b03ca071412a803480f301b421084bb0f8e1d043e48c071fb6000c03c83bf07ae0f641da84a1021a0b2c0b18161025203c40808567028220d20b1cfc7180e02840518101006607120b0c7c909763f6c1df83d71f8e00ac002800307b6018c0b081e3038a08ac06088ac821b3f1c60381030066071a03cc421097601e472187eb1a1a018c70d40798f92301c17d8129020604042b380a100f210d41ec845b006d01e61b187c70e821f247ed80030f8a04340c2814101e2128417a406d88421f247ed84bb0f8e1d04603802b00063f142198431084a155c1eb83b5094201e40368163025203c40808141045f16c476b416380060ecc0028e4302c63652036c7c91f8e00140f181c7038a1a7c162822b045e03040368da10fae365a036c7c70e821f2460382fb025203c40808035028201c4069806d0e6d01e600187c91fb6155c1eb83b5094212ec7e287c70e82301c3bd807902c204a4078810302020b2c0a0818500da1d820b0c00302c238d43828d0a82c303dc015847b07b603a40b0866b051236620b0c003076600143828cf102c202ea1edc003076600146c88e2102c7030405d870508261eda03cc0030f923f6c2ab83d7076a12841d983db097600ac002806f00c601e46c880bb1c420586209835c80f31f243e38741180e0bec09480f10cfa066c081851700e205840b1829d05ee0b14165803503c20794478807918021f5c5f4477b80060ed425087c70e821f2417d88b51b2a22bc6e2812901e219f4038877b006922d600183b30f8e1d043e482fb0056001406080bb04d211cc06e80e10e0a390c3c38f18916316bc7a348af800a000c457870519ee20f467a48af9b9620f46ee48ad9b321c1467848a5800a000c1b548a38ada23ba03ec473083e01f41da46598dba0fdc32c85de914310cc2168fa8913f3d5c7a1842b1e7522762358454913716cc7cb489788ce115c263c4c70291223e1ca9090911739d41638e8090373e2c2d88f2a8d9f16cc7d845238b623eb21f6c5b11eed0e5e0a6828282330dec1b786ca81ff15c41b8811881fb1b3c2b786ca81f303e440d80ff01fa2272116c56d0a4610dc0a44213834a104c20b822d04261022173c56b09ca165c2994145828a0e5c1f642d985ce0b6409842af85560abc09848818a56100a3c5c78b00b921fe28085a690f7093410680dd01791e76010879c90e711dc1d946e5804e171c0ed4459858e071a18bc5b907ca176422c86a70a020c5a366c6e5083d05fe25f82cd02fd166e10786cd0aaa166a363c0b50d8e28ca1e8c3e507a1156605d8559017921c67a882a31e5521be7488e850546383a436c119023d122624481b688f31554054427788f209dc2da816e90d3065429481b290bb0394011863705be217414b48678b22167c26f486183060eca3dec413029111a63f58705164211a43de427584ea081a42fc4330ab5217642d82568e1b12bc4474115886e04521b9c6950d220dcc386485b91fe077c5028594811f13342558148811b0234527808e90af11bc20f46638b56198a085c4bd0215214e23484770175213e1da808108e20c2a217c43b08090f461e9842f07a1212e1e9890507a1211e23883ba834700440d140c9895e18a41d880c90769))) (q (q (ReplayFast.packedGroup 6 0x5c02d43bb80020eea201c26d041a26241c682288787100c26684c1099210dc1e1808f0761100e26684c10992045413484028cdf19bc05446c9848604c2359c54d0cbd168e00884af0e4e1acc2d183b48d6712ac20e4699900e0f9e1cc875c87c316642cf84b503cb0f841da83b1000207921bfc3130c45079623386e2824704540108165088627dc1bf81230ad61fac0f283e70a71131e26b84c68d1f16e41f282f48743045427d81490ad60e82346c3b705d60ed21f8c3f10291134e26484ab1102134c1d9468987ca03222acca510421152e068885701910e0e0688383019111a600884688a73156407087b7071a1e82264c4170f7908b6202822d080d052e0a583b0851714e4145447d87461e8a1eac9f70a9605920f2c0250886079420983cf099205221e9c75d08fa1ba21b6c5b907aa0db41e946038b6235f22f6c29b068e0a5a134c52504d117a616686a10ef219e2220c06100ce34221f5c0631af90db61f5814881f711041f280fb0d921b7a07dc44101f502b61ba836d071a0e24056453b87ca061227bc4f70a7516761da88930765165619581308a6327c405a84490a96137c0c585308b0b038c19d44938972124a01dc23b049200ec2ca820e8aef019c67b456780d601a4679423984720c9c09842d3855e0b4a216c42d0079152625c858884c3098414b44df803a030226cc30f0b29013618a804c88ef088c107445f81061d32213c35514a1011e023847701c10c26184830f084d072e18481ca886b1fac21d84d087f713e426f4377871a0dda181c0b513e21124519824d1122083406e80be8143028422f80a311a9028618187b301420f02181d011013e0722169c303111a0b4c0984159800605540ac864708321fac268852e82b304041fd8159086a152412c83d70b6e16ec1fb84d90976155c03187af1a9234e46528747059a1d7226cc10107f6056421a82590b7616dc1eb8423097202643b380630f5e34e426c87cd0c8a054e0a984868a93040471980030ace12841db8417086a0f5c0aa81590b6e16ec1f981490aee38bc34485491c7e1d9c81385d28aef155c3d7874701ee24942858409088e38bc71f89ff0ed5159e1fd810104b210d41eb81590ace12e42ff456787f616dc211443587f610d4227c067089d158e0308d3c889f018c67a443587f6040412c8003076a128421a844f0b6e05641fd80630df235222a4c2c71c7d10d61fd843502b20fec08085b704b2108c00284b90b12026c1cf90110842042403184d99a76038c68e415987f6040400181590bd213640738f2702aa16d42db85bb1e5e3ccc78a817f1b8e13442a3c0631a7513660ac85e907f604040018f3902aa16d42db85bb1e9e3d4c78d817f1b9a0ea4268cb210c8e1fac24fc41109fe116e223814882b3056422d85bb1e35116e2148159089f0fec21ac5bb0817018c69c415987f604040ac8f39085209660318d3c82b30fec21a82c702b2174c81382590753018c6a042598c8e1fac1eb882682b3102c21a845903c216dc2d5800302aa05641db83b5082e0e0c24c8525092905660018155058e16ac12c84af091e12a42558409080e056439f844508320ea413c865b05961dfc37544358b6e0fec7a984290847018c6a4440b87f61dc47fe840b0b6e108a214cb210832123c20344239ea6039471f8e9300c60b146a4867f164212bc7b1440b87f61dc47fe864506420b1c20587711ffa1dcc813860300c619fc21183d707e60ef42108409080a1fac4348d4a8847000c32383b51a8212bc6a3440b8ee23ff432282c70ee60e6425f856287f7040400183fb0c1e3b0c2da85b70b76039c7638ecb1d763af475f8e19059a102c3b98771204e3ff40bb827f07ae1cbc359440b859a12fc05386a10f0a3f6c40087a704610fee080800500063afc2db85bb1d963aec25c858901320e7c80880a71c321a1416685170d3e1d7409381e10fb632da053c2c70392029c32243db85ee010421083d98636173a081c63f100e20041cc80ef81de040a1e8c2c505923c8a1d2c41913e10e4e222814886ef09cc2f243639b6201ac6ee433d862a281a180c4bd0592041217fc4a3140507b616c81ec8223276408842fb8bbe200c2ec42f788121d4c448804085eb202c2ec42cb87360e4c11482c38e16083a134c51f0291098642d829a82270ddc089425f8a9606cc29941cb84ce072c103425d84ca09a4045425b820640ec0e44215801a085212cc4ab0a9105b62a6816c844b089444542558a0a1d92128c21f093d048e2218122844b03dc34641e98c4a1a3a0f2c02509b1076e319879a83b3152c2ce41c18b7607620cdc327119106661848250830b113c3ce41818a961342075c0e301d5059e35286250cbe0d4436b41638d2a15d4348410d826208940ff880c8203001400180f18b720f42069c3b30b6e213c04086a50b22202a025c0050006030405d804b108a1eda059cfdb021a0efa04bc00502c501e61248210808713ec0a440378f923f6c25d8c0708f600dc0b98105020204a4021809700f2034c68680b3059a16dc68c40d381ee11ec0318e1b059a38ac3eb80e881670b0407b83b9000634341df82c5059a0f5c6878d190c62060434c88670aee0eea03cc7c9180e12ec01b8173020a0b0405985bb0f923f6c25d8037180e05cc08081290086025c2ab83d700f1025e3e484bb180e) (ReplayFast.packedGroup 6 0xff61fe827c87ff16cc66143fd84f614cc00880330b620fee0328d3087930f941ce84af0d121b7c45183b0878f16c4786437f84ea0dfc76680330a2a0b641e38ebd07923afc2168ac3007a36bc18d8a331d8d0f26080806900ca36bc69280211fd50c5e38c901d062e1c6a1e3cecd006614543158a471d8e00f475f8101078e0f2201ec42b00790f263b78069096e12f435186ae878f18ac16082cd053639cc18d87ef096e12e48118ebe877f203c75f437f9d8a0dfc1ddc5af1d910dfe8548ec2865b12fc0f442cf859e0b6676485af1d890b4e3b986a0859f00cc299801100ca3492159c5b11e1509d613a82a7a0ca09f62d986be84f716c4781411b9002046a13acec500e716bc0394271910a0b9c13e411b8f6a13fa050c3fd078101ce8328ec880ab046c4e081208067148401983ff03ea01cc2908f0104c23bbc1ff8013006602840fa883f11e21dd473c829d1dc20b3c02a861884c30ffc01981f5078d092e15387ce83bf1714125816902be03ac0fb84d883bb1f1c3a0867c82c71714348869502c611940b481df10ce0fec1dd41978d4a18942e280270dce07743a8831d09ae07dc0cb830b02cd07ce36d87ae83d31a6404e41dd804e1b7c372826b0e31071619682d2832f171416c813109ce1f0209ac63105c20982085c2af048100ce2908543006501ce2db83ff11e20a7400989a9101a189415882b300e61a9477082710bbe04c41eb83e508ea1bf477781e90d2212dc16087b1077d027e00686eb026a1672019c033021602847698f01013e3b84051801b1ddd042e7808ed3013e3b8416380a11d8200cc36e801b09423bbc25c8e21018f0a7c541409f806602847808ed307ee1b7400d84a11dde12e440e809b0f923f1c400809f1cf20b3434f810b0cee19e40f085f70d360dfc2ef409f801a031a019c0a11e023b4c1ff80331dc2028c04f8eee8147004c40b81dc806732f40cb8eff1da6028404f8eef097200cc0518e79059a02cc01f87c907ae0f2424140a38066027c77780131c42028425c8ed30946294c04d87c91f8e3f8c05181c48067027c77780a1097207844788e21053a128c52985ff0f8e00cc286409f80263b4c050884d01e2067425080211cf2042c3e1809f1b6d065e0cb8ee100263b4c05081f303c211643b9902713a60774777884d033a128447b8e7883e73b4c05088f1053a1e5c3c28fdb03ba3bbc1f2884d0b72218a0eec01304f601543b3419d804a03c20cbc013197a3b4c050827900121dd471086bd03c2060625e82cd0eba40ec34f41278bbe09d42ec40a18142077477c8013033a0c8c0ca85208143140c0ee80a103e63b4a050cf0103023bbc2b78e79097e065c16481dd0a0602846db80150592002c4198205053a0b3c13f83d70f0a016c60381270a2d15be77c81dd0a06002c0728017802e001a281c1971e0207740c08eef197a140c769856f1cf20b2425f8e210eba301c0fa87850e0623c22b7c84303b9140e0ee8013197a065c78081811dde0b1c2b78e79097e02cc3c286b70ee60e64281456f832e3c0416381dd002609e40ce8ef901ca221c77f8e210cfe1e147e3800708b200740f08db711e226a403082b9136a34b21bfc5b51df9065e0cb8520844b22a43ae41979dc2065c0eecec11df207740ce837f00060c8c11281958e6e064c38b81e90ade06521bfcef91d820674443822483bb3b040ee8f01044a06740c08eef1df2221c0c98e2101ca0f5c14f8e79059f0b2444441dd9d823b840ce8ef904fa12bc112419d9df206743a582ce833b0ffc00981dd1e02067416781811dde07d441f88f11cf20a741bf895307ae1b0c4448ee083bb0ffc1678ef9073a20f20cec1dd0d860b3c77082c11df206740118e7905923c043a5c62f20b50776760822505821b0c7708ef9095e0e7416780190b7642040ee81fb0e9639e41648f0102ce0ad436b474b873a039426784c5027e046c34387be8d873be416785d58c6e416a299c39d0e41028e0518db6859f3b4c16785219dfe16bc77d44ff9fb63f1c1df8967038d0b3e16785431e010b3e3618ec11df218a40c08eef095e0e7400986dd059e001c7108cbd0e6603943d78e790e8e04a428b41979df2004c3fb41819df206040cb8ee0844b16cc77f41819df20604760884d00260d7c00d84a1095e03c465e8e211dfe009c01282a3044a175473c41819df213fc26081808a071d7471041818b663bfc08084af073a1c341f286df03020ec227fc5b31df23bfc0808886895b153429944678a4212b21f8c3f507e100e60e38773070e0e6401c874b0eb9015e28184ff00ad0f2e319841f095e12a41d3873e868b119c411412d868a0f2c096479b858e0b1475840438ad6010a2ebc56b0bad1e1e2d88cdc8a37145428d8ee28ef716cc77444c38b623e4224ec4bd000a3f6c6038fc707821084084402f805e1caa21cc39504a50e4e31784c30a4a12721a5c439072507461a581d08d2f0c841404337866e1d84439808c866f12ac19b88611439116e21d845a8adb1014203856d08720c2a28fc51f0d2d1de62978404810f021c092476b891e061a29ec5510a791cf62d586630e7a197a07fc0ff08111d9644884088ec718dc07387ac8ec312a4134475784c602a41a8852c8e9b396470f83211c951cf61a880a88e6f12bc31484988e5f00343f647058d5e1a3c000887e8dd7)) (q (ReplayFast.packedGroup 6 0x14a424a426586620d0c825826504a60e242ac4275897a0512131c26304d909c62d985b108d23e6a136c6470022106429787ea84c7191c59087eb035e127a11cc5b11efd089e2d88dee83fb10fc0fdc5290811046619883432096109c08c41f787061cda0f7c5b11f15071e806861c832f1b1c2d64195849a08320a2c2cd0d421dc42d587cd0ce1049e16388870e1a12bc25b868d0cb613bc00883550d821562062c0e5107502c601585ab006616ec2db85b50b720314058822f005616dc06280330b5616ec2da85b90162049c0a2802b0b6e00cc2dd85ab0b6a16e406282b3016105162da85bb0b6e16e42d5826d0161049e2db82b30b72049c37085b5006616c478385b108563c0c25c8fc50f66404425c81450dba330477281e308b10516250809a824f16e42da85b70dc216c47838f0b0066049c071904b03f608ac3d990110d4239f2093c5ab0f7502c675d8ecb1d863afc76380b109723f143d78ffd0f9a1e340938ebd058e157c322412784f20cc43dd8685059a124208bc2350e5103160a281270056045c13e85ab095e135c06285cb0006198c32f872706a2098c161411781ce045a0a2c02b0b723afc01985b51d8e10ac2db8ecb024e3b3423d82cf1d7a1e6430780c505b1049e01585bb0066049c11780330056049c2db82b3006600ac09381450b6209f425784e70dba078c660412785b216dc2dd8ebb0b723afc70c8ecb08f60e7425781450dba3af465b82c700ca34947f5860f0ba612fc1f3411784fa03162d584af09ae1c3444383ef0b961acc2eb40b19d9a3b2c7618ebf007a3b1a015c0b1005600cc08b831f0a8607f4062411784ea07dc0ca802b0162045c0f78033024e065c0e382da832f3b3476182711ce5049e13c812704fa091400f824f0bca129c00c816701d22ec47f583ad051a0202093cecd1d86049c75f41178032009c0cb86e701e21b7c1f08011098e0d6c08b8226832b02c413a8195055507de0f7802b016209d4019823905ca22ac18f81f685cb0b9403a8eed1cee3b8c76f880f1dcd0b9601380f1026a00440328d2884e30efc7634239805602c413a819504723ba42d98ebc83df00ac05882e90d0e09c40f741638c4a058a0f7c02b01620ba434381ee85b701a46da427185b600ca058c0b1006609c416dc5b100d236ea138c0b103dd09b62d88f0d1e0e3c0c01e8ef0816300ac058827905ad07be01980c580d236ba058c02b04ea02c401980c503de07de0348db283df00ac13a803303de07dc2b481fc83f710ac0fd8fc483fb16cc39c41c78b62071a0fdc231097239ea0e3c1c71e0507de7668ecb1d7e36bc2168ec283df00ac13a83fd055503160158275016200cc1a08687048a0c7c0fd81f7018a07bc0fe8eed1dd63b7c773803d1dc507f612282db04d907be343824501620dfc00f801905b60b7c13883fd0e4217941d684a90e76004414685d8818b3b347658ebd1d8e3afc16d803d02623b0c19381ef02ae082a058c0190066009c37380f10dbe15cc008835b016207f47768eeb197234a477386ef022e118411384551b660f244fc846d018a146c44a411786821a1c21e851d022e251a0fec02706b61b7c37385730d26118422a81fd07921bda16bc3410bd61a1c12282d705ca09b208cc1190d9603f40a34465805627cc832802b0d26118601383170dce1b7c235857306b611520b1c6a502c504d6013810102690ffe00f8fea87fb12bc13843fb8b663b2a093c687063e0ba40938ec686e7007c11f86ec83fb038c0138219082a0b7c1be81fd04af04fc02a423981ce0b8423088ab04ae06ac19586a9026208e40fb84f484e32174138402b80560dcc1eec54304f90dfe2d88ee486e700ac171c54305b10aae13e82d8838f3c34783880f1cf9027e1fb809e832b18bc25784d702ce1f9c1f983ef08f20654389854d0bad06ae3188373053504b631784af02ce1f9c23c89e30e25049e4078e7282430a7c13f40f581d60b8c1b940c78e4a17f2015c02b045e3aea015c02b05663b2a015c27506fe0ff401580330242031c27f80f509721b8207ac5030a2a16c40d580f50dba128423f87890f2e3b9207accb901ea401c3cb40c79dda3bdc16384b908ca331c36e84a1018e38b2090c01b07ca04842818cb9195a0a7c3cb878913a6265425b84bd07ba32ba090c465198d03d665d84b9132900ae1bf827d006609d41bf83fd07f618ec23d81790b62389401581211e1a145466083f70dba128484d87c90f8e3f1c3a08065038e07840d585df0cb203d432e812d143104861668f0d1982003436e84a121361f247ed8ef11cfa124c7f18dba80570ff4019827506fe0fec0f1802b038e1dcc4e98f0d132a12e4778402b87fa0dfc0f1803304ea0fec7128181005611ec1608f0d0fc204841eb8ef109721d9c40c8994824321f415581270d56197418c83b5076200040088e7d0366137409043fb8b62006c1fd82c119820f940f181c70ee6274c7868e250302265425b83dd1cf90fee00d810107ca21f415581270cba014c00883fa87fb0dfc13a83fd07fe09f413d8033073a12bc36e84d707ae140c65c8cbb195a0b1c14f8889195e01940728feb1945140e0f184ff8b62139e71286071dc9135e25780c903260ec42b588ec88cb078c77686071c590ffe00d846507fe16cc0f18e290c0e3ba2232c01b07923b8c65f861b1c45) (q (ReplayFast.packedGroup 6 0x52a047c4a9011d147e2aa875684ab163c12a433f8ad60cfa055c0010155147620b851e8a1b01942b344d981ce3872239c26709b1020e0d4808283430d7c2dc81a1062e133423941a18b720e740d0447388e6000444e86de88e70f94423872a889716e418b868f0dfe0e6c09e402f8d5e1f740178001089614f402944598b721d4221ec5bf0b59096e1fc85fc838f0e747f541af80ce375a0d0c6af0dbe12bc26681e508a905ce2d88f68828b10f437140ef8f5e3f6c3a380ee824f12842c34035825200d2041c08302a617f208cc5b1107103ce21589e08107049c286815301e626f408c86cf028a001416381011136174c32d90270732068425f823102ee041421083d702e615f40c380bb08e61544041841e834316cc3024145937a1b3c00182c70202226c1ea85d28233049c0a980f3023216cc7c280e71f4904664de86cf0202046425c85b31f0a038c7ee83312096071c75741199efa20dc7ee8331209612f40e340f3824e054c08c8145137a03cc7d380e50f36398c25281e3035e339a079c25b02a6049c4de8145023209e4313800500060b1c2e99027072203cc2ff84af0646061c39983ef034103ce36e83f7094212bc72d829f094a1694079425b82a608cc2ba41af9f9a1b7425785851f4d051608c812702a6051483289bd0a46060604c86f9053a128433185cb030d051608085748233049c0a98145137a08cc0c081190a3618f407380e3209633847d38681045612fc166812904b504660a98127028a3f344de86270a1a1b741fb84af096204647c041819f26039c7be414582a6049c0c090650b6206bc25c8f8301c60cc4825822b028a3ab20e3c22b0289046607180d902310606093850d02a6071c080883719b6078c729818108b1071e08086dd07ee20dc77784b101ee03640318d6a829f186c7ce403983c60b1401c412782a602c40a7806b137a054c286856f00c614740f18127094a0b1416385ea824f18cc0a98e63024e071c730451d8c661434018815319ce049c28e414f8a1a00c419d814f02a602c44de806b0bff3e047d38ce1058e078c2528e5a8bfb01ac05845758b623e520d7c9bd1f59053e0a980b100d615d40a980b10a1a06bc0a780630b623ab441d8d728bd73ac441d8d78835f17ac286815300c6226c0108feb0b6606ba2c9c2c70b2517ae31d850d02a6018c0d7801110763fbc22c88491d4906be0d78d6a8bb3008400880f08b0b0fdc00680d28aeb054c058806b02a615be19d851a8abf16c42d98f8c8ab316cc6f5454d8b6216cc7dd450d82a6143405845478b62395204cc0990f2d0b4e3cf82d288b326f47cc41c7858e071c22c40a7a0220e8c053452f82ea1722290ceb90b5e3ada28ec5b319c905b60b686ca8a3716c47c145178b6216cc7db450d80ce054c03584f48a0716c42d98e0289ff16c42d98faa89eb16c46fa44ef8b62338a273c5b31f09137603580670cf506be1198d7682a7054c0d784dd0652054a0c1c6330a56060a26ec63303f912661f9864686ab3d44155c5af1e99054e0a982ab04da054e0d7815304cb0ea476141af835e11e413241af835e054c13d426584da06bc0a98265058718cc2958329030710242038355082e061c0c1849884cb34bc0308db882a7054c131c01104c5054e26e84e704ca054c1618ebd102626f476544e782a6099426e83ab1d7d13760a98265092336bc1dfc0611a490c0e2d88ea684cb054c24883bf04ca13744de847b01d203dc2d8883910263c2a12cc303003a096226ec031137a137428182b289bb32e44098cc4898f16c47834491858609921dfc26502a6048c370426584ca0efc0a981bf0922204c4de8d3484cb09941df8153102626f415944b58b6636fa132c153037e099424fc0611b650efe0a983bf034f08b40d3449184ca34a21dfcd2b00c236d20a9c4910556054a12cc44910f627c20a9c259077e06bc4de81530845125628084b484b312440d783ab04b1124e37a8dce892309b40d7844e891b372407d8dd0879f34f407d8d44877f0efc21a83cf035e151a23fc5af1e6110be4e99027097210321e7c1af0c6a07f419d43bf84da06bc0df826505cb019c6e341fd82b216b20d7c1fd086a07f400884190fd606bc203848d011a0b941c1c86b111e037a172c419080e14a424682e483fb07f41df8063085e0e0c4de83cf1b0211e6194800308f10f3e4169027079e180a23cc52b10ee0c8c20b846988b61022217c06303fa0e0c0a989bd0741054e2a484b9058e20b41d1828313a6054a1c1c06307060efc161c6351fba0cec2c2858105860462216c5b11f71109e6b383fd8a8635921dfc1fd037e099403189bd00ce33e468282c70ba6409c1e78cff077e0f9c0f1800d19410f9e41683d5a04e274c1d643cf8a5618cc43b83550e650f2e2d88fbc84cb18d47ee83310686412c13284270c161b2a1dfc459202215221d6c81d0c261d9a1d0c5b11b0d0e0e2d88d6086ab104c2a8852b07950d462d88e66868315d439f431f8b623402138c8a700b107f618f8271034f07f40d3431f84e208b62cf859701f61a3c1d08704834f1324116412382ca14a41ea844313ee008409181a7079d0b961f886468557004420c82aa85b716cc2d88f9a855710bc155427184e20b6603182cf8b6235b2161c5ab06620d0c2ac834d06aa282c14ac68b05290aae203848d0766) (ReplayFast.packedGroup 6 0xb2c46c8571017e08ec4f682070b6e177218cc5b70d4e0bea02ac05500e602c403582e8860301a424942e99e8616bc2a18f46850301a46eb42238bfa3a220e5cd3f018f018c058405580e626f403980551d16031c0d0cdcd04da05460308d40818f40d47aa82790b1620ec78d8e37023a108421d84db06ba05c411585b70a86031c43887850d2e3b0a08ec01d206a044202ac0730772015408e815103423a342c287308343369c0148feb00c234720a8c279206a150c047815104463faa0b4c389072a094c4c4415182a216bc6e780611a85026e2c4809b0746193c14041519ba604ee0308d46823b015408e81259d1a16bc2a18e90823b00c413c883b003a0444210843b09b6111c1ae8171027612dc0928087023a072c18c85070f4904ee115801d107600c413c8589013625cc1d184a10a16101c16589cf099200ec2658125023a0b0418c827f0e3e199c0d04111881214fc46c858f0ae2021a02ac58b01ae04ec02a8e951d221c3c70740558b161cbc2e282e902d2008c02a833d027e163c08884fc827739cc0118feb0921041606b849280e704ec039810502a20a2e3588f531e820b2425f842b0e8623542e787af1ffa1e3413f8679066a1bc40358069064905460a881d58bfa3d220a8c4bb0d620b24180842b0862109410c8bf117da00c40ea8ccb1e32029c05987b30fa220243c28557078227bc24386770f4613c4242815105150c0648185c90b9e05440584219885610cc6e541d587fe1962082c1051eaa3d4c7a0842b0f3104161dc80f709c609e425d814d0592041417888f502f228f20a6cf67101e3d22082c105099a010418d81170b9e10ac7a5410588661e640348f4a815b0ffc00f80ac80e704ec1c2815300e603dc7a98f1b1d860f6c6e684330a5d01ce0a984bb0b120e7c1d1807307a23aec1cb810480e701cc76586b7003e1e0a039c4bb0b120e8c1cf83010f460c6c108814d04323b140ea8072870b0e1409d45bd8c7e10bc40343858b7a0f441c286139eaa3d4c78d84bf013a029c404438587a212ec2c4901107460a0c18d8211045607247928f23070a1aca2dec0f70b7a3d547a9879907b610cc6e645bd897616241cf86130d7e0b2435983850b7a375a35fcdd510be128459086908d6712ec21788070c7e3b32309c27905af16ec16b413b82761acc35f80b10d6a1b041af84b90c2620a46e587f31e31184e41d86128d7f04ec35986bf01611b0674988291d111afe32c8011000e008c4184659902a068a12bc6591e81068e12b81a31b951ace0a986b31d763c8c78d84b908a2102a359c6b30d6e008c00f86bd80ce369a35bcfeb102a113a359c219004639ca10ccfeb1a4a2054275413b82760864479865b0d6a1acc00e835f0a27144c26646b580d63d02359c0070022184e035850980c634fa10cc13b0c260864345422388321fac11184070a9e02aa10cc6b3003a08643c188130a11184e3598023003e3a2c7498e950c26369a359cfeb07521aae21186a380c6352c34cc51906421ff210ccf551ea6086478d46959e96180c78c468b8d163a2a09dc13b0161196e7458e931d2a00f474444cd8cb6372a12bc069099904ee09d8ec28433033c6e6413b84f23b347398ecb206a10bc40988071d76187401182c1043216ec09d908105ae095a348c0611a911a366e280611a711a2e74988131d05188641d826c8277416c2dd86210c71045e25f813a819f1df40678116821f12fc0874689855e21f231ecccd0c7a335a07ac0f51b991a062b48ec88cf712e4301467180d63b1a0f4c4bf03d1198e41d840a8cb700f46eb465980d23732320d0571e8d18f6665803d19a918be69f803d1a9107ee22d81fa878312e43d383c08c43167c1f986ab05e9187e17481628c3b12e404e46199e6216bc7964613886640ca0afc15f1eb106d63988e8c82bf16bc7b140f580ce3b0a075c5b701ea057c07586a90d4a06d2302cd430b5e351a301c433046a043a08bc433022d150621985408bff108c76545eb80c6352a2e5c21110f20cac2f2433788320cdc5904393895e052c1c945bf9eae16bc7ae44618b7220544f9823308c110e62d88f6e87930bcc10841c38746070a028c5b11e3100be168802f0a7601420f4c2cd03d10bbe162865a815b09143438707015a0bba1b7c06300650a8600786b483cf16c4677405183ce0f24017802100a216e41b741a183420a7c150436f828a112c36f4145804205121afc06b1e9104ee377813a811f0834107836f08721c2a017c35f005e004c04745a5802213360308d3e886f060c4c643e9886e0fa446e44c180ce3b1a238cf291e3219047a242a185463c820d0ce2f05423922047c0f1073a023c0d0446b9c7a16bc71c436d9a0216bc681426b9cda16bc738402f8b7200ba0d1c06519e900be85485b9005d06860d083170ace068c3ee402f86be00ba0d1c46b089500be01781a303421aba0d1c02f00020f940d08567062e1cac1e68471089500be2d2802e80a3165c2c784c106d900be1f28317005e1b7c31084cd034609ac4c480508b4b0004047c31700a600bc30f808e805f0c5c30f802e8b0f096c03280690afb0d9467b44d380ce02c21e1c4a909a506861e181a081eb18c407a41358b8e04d22b7c77907650cde00883368acf167c382437784ce0dda12ec39504b915462b98896862f16e418b414b8826))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec16b8f1480f701ec020410f9e963d240588321022e20c4070c0e51076142203dc2d71e4a3c8c75d8321022e3a0c072866280ef090c03b801f1762091417b820d1312179421d826f00f603840fc8130810f163c2b9857b010d0106020810f022319c47a2410f80823b1c3c980411d8e10d402541039ba203d60348f4480eb01946a2404b80c63512023cd4500c63b1a020c04700ea012c0588041019701ac4284041809602c435a80410096032c3eb80b100d6038c07a81030662412c7ee822b1e3209d47a44103897623cc0a689e1090e10ac3e4849d1e3103d625d80b1077209142b0904b029a138c479817913f627842fb8421155e114c3a9404b809603ae76180eb00ce3732075c2571d85012e06580410006012c2b78419016f113c248404b8976038c00284350222172c11587d702b23f743ad858920221f54025842112e614642f5404b886a10241b480b70dba012a065c04101c61a1441886850082038c35e868501c610d4056c0631a3901060568f2b000603ac0208dc70ade106402ac0611a75010602084351e5a3cd402a8f15019616bc0fe8f330c4a3cc2075c68505ca10d4075404182a6010478a40eb9a76018c34240cb859a10bc403861c80ef090c32a824505be16ac10688b302ae0a5a03ac04700ea0cec023807500ee02b62fe8f2880ef3af417281531e2a007c75e81530d6e3c5203ac07700ea0a3203fc4bf059a07cc118407580ee3cac03f80ad1b9a01d478d817f0fae3d4a03ac24300ea373421980f71eaa0ee47a984e3019612fc377810f045608440c78ec302ea267a056c07f00ee3d547958031199a020478d87d71ea607a471b40818b76195203fc077034201dc745883b04c901de03f80ad01ea1f5c040807f015a053407580310c7a040c21580770161040e7a580bb9e3207a471a408180fe02b407a80bb0ac2086404040f59e6a203c79440bb815a01fc05d80eb829a23d428940bb87fe02ea056c07f044602b403f80eb1d0a3ca407a883b00ca34ea056c0ad00fe196c0ea84b9020613340348694820720ec05dc0bb018e18ba05dc0bb1e9502b603f83b9015a040c0ef82e102c606d2081ce851e52160c07ac0691b8d02b632d80ad0046001c00881a301df0b7c12286871166073c1878402815b3cd4799803d1e5101fe077807f097602b408180f51d95040e2178807020612ec22885eb0c3a0b3420541039d9a3aec166861c815b01fc05680f71e661afc1ff8110815b01fc25d80f708a2040c0564111848a007c2e541038976114421788070b7619543ad82070926156c09d86430b5e19cc7ad40ad9a7601842dd80ad1b8d01fe03f80ef8a8616dc81e861880ff01fc0778e930c42108a07ac451084503be25c80ef1d2a3a1474686ef0a3216bc3ac8e91063618ac3d640ef897211442f5903308420474227407f81de39cc7659035097210bc3f888211d8a3aec7668ebd11ce16bc3018ec91b5e18ac00e87ad00fe0c6c14040ef9d8a3af42d7868080ff1084088404d897616f2023c047009a01fc0778f41137a0a2c035860e81df03bc03f40f38b36189c36840ef816201ac7a189bd1e9216bc7a390650b76060478c407f8e3a01fa05dc0651a9502e6164810280ff01fc35a860e80ff01fc3d58ec480ff02c403f85430b5e159204dc06b1e9501fe05888f500fe0c843fe835e80ff3d9c0798f4a809b011c001807f0ade1064026804f0c4a07f203fc04d086a150c027c04f1d8a018c6a1404f877616bc0318d46809b013403f804101ea013403f8003008215bc20c84171326013c26480bb0a5210cc1d3859b0636057c25c809b00ce3b22020c435008101fe0a98f1d0cda189c0fe4041800a0914020820d10f2262405c80bd065e08a422382b702260642026c04d028601fc7a98f55100a373203fc4bb000615bc20c86bf00fe0b242ae879901de39020a1c3b9009a03dc2718279086a01541e8861301ee09e417883d10976162480883a305060c6c108822b049207240658f2302863c92026c003009a183c12b856f08320ea2140c6bb0bc617e212bc4350751023e0478a51046b08a4108838d06650136001804d0ade106405d86ab077d02ee2758cf480ff10cc6ea86a31b5d0136001804d088e238c20384c9009f000c2d383f302b2140417d404d84f210d402a868b0596001420284090a7e23642c785710096137c05d824913da0bb408f804d009e05642ee4055800a0914020887901720f8c1b884d4808f011c140805504ad01ce0348f4080ab011c140805500e6373421982ab02d23c6c162823505de219403f831b07ae08443238a508557035c1aa4281808e01540398279055608642ae87af0f661f34808828113e602c430684711b950a0610c855d0f6640441408dcb08e20a0406b86408503203c14042ab937a150c10389030a16124c203841708121544044855b097609b418c83a7027616bc04d86491eb61ae455c42078866124a023c05500e626f40238206851b17f47a042078556150c7a840478062081c023808191ea240a023c421085600c466584bb0b6e0c9478c824507fe007c5d884a70d0e02f41ca82c11c6a0a3402383d301023d1a192c4bb058a02cc3c287c904fe27bc14e864f09421b5c7a34207840e108422389030a16101c264831987e60c62103c58b04f21fac20284090826142c1ae892507ae) (ReplayFast.packedGroup 6 0x15047854103820608a46e1806b00c637ec1368d06845301a403080671a6e09b401942279b72018c67f41038206089c2dd90650969089e2dd810300d6018c2d9822720ca37da113c10320ca04461368d028207019c2dd82a681ab018468d40cb81aa040c6e480cb01aa040c6e4826d0ac5040e06a802702220664016810282230354088802d0919044607d802d0981035606a8111044d04e629381388333091c42a8553025e06641084111822203542d880691f2908962578b20822309b406a8061059d035608880d504450796017825b1be5044608880d5004e03c400886e70dbe15cc25b85c7005e0d6c09184550a86079422c825b09421a6c02f84830f9220040308d7b1aea19cc6bc40d5804e171c01780fb022a0f9437386df00ee0bd421f84fb01aa1382111c25b09e907f60168cd08247009c2e3802f0dce1b7c1f08858822307f40918110843300b471d41fd824607f2103c0610bcd07f62dd906505b507e62d985b11f7d07ce314905a83d3021402341df805a3d120ebc5b30795073e03581ce83ab0a7c3088120839f15d479b41cb805a3d3a0e4c02d1ec106d60bf8f3e835f01ac28d41a380d6063a0d0c5b11b05059e2d88d888083010479c4165849e007c0b2831d02ce04c2040c08105ad06462d88734831f16c47d741818b6239ba0bfc5b11f3d05e62d88d7282ef12841c04175853e1a5a0b4c4bf0eee05da0b2c5bb06e5058e2d985b11d6904ee2cf86a702270fcc17a407b897219ca027c591088e1ee2016c02d005e17bc0278ebf005e17bc02785a1005e17bc027806304c634f2016c5ef00f602ec024802d02260a32016c5ef00f602ec0248113016201ac2f78113016200b442841138bde01ec05d811507ca16e43eb875b045a112c29f83cc805b00b403d80bb01de02c403580ef01623d2c0898e89021e0ba47a4410f859a12f408780a48227038c41d81ca805b01ec05d80ef016220ac01085c7026a09140a2837d005a1a3c36f84fb1209043e32b809c80f701ec017810e80f7044c09d8dc7021e01ec0d3814d80d23ca209dc10f0276044c03d8233060104ee089810f00f6048c2dc81a70466372c71a8f471e32419c1518f490efa40343cb4123834e1182089c10f022601ec3498f1502a6048c794411380f6043c089812387f216e4035846482271a4c08981231c6a1a4c0918f190b7208cc01690671e8e12dc2c98f4882270a340a98f1a821f043c023811182223722087c04700f6205478b815301373cdc0358ebe80f7011c04d802f1d7e043c017807a821f026c023802f1d7e1684023802f1e7616bc79e84af0c52043c0898b21029a04ea0adc6f31e7504460338ebe819701a479b409b8136044406580b0823b02c40358dca822302ec04d8305016d026e05d809b1d7a03bc062c06b1e51026e05d80ef051a02ec07780b111ea026c190806b018a1c3c71a40ef8042110c0b2833f11b10316016806b096e3d1c3f785431e91026e05d8ecd0756026a05dc047015b3afc056807b9b9201a40318f371a7a191c3f5807b0022056a056c0471d7e018c69e806b086a3cda054c41d0fce059c05440ab804a01da03dc4070832158a03bc1150dbe1c4449b84150895011e0278671009e010403d8f45066e011a027c04100f6039c19d804f00ee01a40358dae80ef02ac03d8041066e02da027c25b008201ec03b8637018a02b402780ef09da3d22027c04100f6039c01880bb00f6010419b804e81df010403d83370fae17fa05dcf4b0176332a062c041018a072c027c0d9009d02b6020807b1d120cdc0568e7280ef010403d80e70062158403b83ff01de04441608163085605a408e8065194a35241968d0a82d3019468e41639e96332c7a48e35065a3a22088c01f048a075c1848377210501ee03d81110082058c31981fd0651058e03d80410b7e036631480d882b302342034117892e07f2047c169011d03864c48189066503660878116816703947f0407b808201ec31984ed008202cc0ab85fc816701040ab80b11e522144020815701623d240708e89097e0b2405980031c6a018c69f88151e32174c1919027073205dc3ae83d701b2332a059c1570162038474482c9097e00c466580631a7e00441ff84011e323d1c05987850cfe38d20abc3290852060a087c4af03ee16b428e814b0726043c3b541178226045a03dc25b00f5050e20d844c823b3d9c66b8e41046212fc11240ab89a6372a03fc3ef0bad01ee02082d1008201ec03f8f291e963d2410c8dcb0f32033c7448f1901ca008c7f581a280ff010403f81170156186208bc3b9095e18a40fb813b0a3a061c0a585ad021f14940a485050e7902ae055820702be1e640da40ab835e3b3203fc041016e039481a84190fd63fac2038023015605a42a7407b808201ec03f810f1e5101fe08b8f351e663cb4377811d1d0a01fc25f85e9084208ac3f5821110f21d9405f411d822611fa08bc11d028610a408b814d800a000c257872703ee14740c3814b114614941f8853882870ee40a18f590b5e04ec7b1414387720b1c05388090276416404e84bf036904ee25786290e1a221c28e85ad0a4a139427d873c823b039441d8113022f057c16380a7105a17c4404839120b21bbc33a81170b5e0a8c3218ec518d2350a08bcd4700c63b22089c0e5095e1c34443851d02961494262814880f7)) (q (ReplayFast.packedGroup 6 0x4360aa801303fe08843f289b503360b7408641ff80260bbc406852d13760ab40ff813105da0cac10542ef8026087c10d82df02620bb4195821085db092412a42e986ca066c0aa8013035a086c16f81310656084417981f8821b0434195808b11f209243e942dd8b3e0fbc2ce429b855a004c16f821b036204c419582dd05360d9c380847507650b960358d2e85c3146401942a9855226e216fc2a9040606ea16bccb30b5e32d20eec4a303ba1742165c09f05450aae2d78d7c84bb16bc6b641558596004c0aa80330fee097416b82aa82ab18dc073815507bd0b5e167806500650b3e2d78d30859718dc00980e707be0b2c0aac3af02aa1d82165c0130fee0974167806b05950b3e12e806300d616bc6b942cb80c635da160c21b03fe23aa15dc5af19810aae0328d3284bb003c0df82a10ec60884106834d05520cac179823d04ba094a153c3b7076a0fd426442a3840a249c41983f7039a1b7422f878a817312f405c422d830610043198183045a076a14ccd6f1afe028c6c642978b5e360a069c3e501a50a3e31384af08021c9c1da80e5030606cc2378a2f083e1b3439b85970cbe1a94272404f8316013a145cd05014633fa140c4c904eb0c2c2d3426f80261002133c6ff0e021012132c2c52025095e10d81b904ce082a0c4c2f3026206240b8425589ba1434019417189be05c4236835c849f16a41e442438c5a0cbc37d816d82da1b420e1c1c30a9108d62c681fa84673e842d78f9c83f7163c0fd4229813e057a079c5a904a214a407942279b82028c6dc4223847a185a10ac5af1de1081e10d81ff091107e6103822683ef361c0678d8883d316bc772403b807608320ebc26d1a01070614b88fb0531057e10283f7002a085204fc205013d056e12c85811fbd04ee2db813a81df00bc0774151822220420a6c5030925052e0fc9058826b075c0af411d89a209b207ac3a504d902de0d4825a815b020478d400183520002053c2d700450206040802280ab01540538dcd005e372402380770159029e02a80a7016e37240238fcd015902de0568233014f008c02a8dc5005a374405680f5016e01546eb80231b8a03d40168dd1015a03346ea84b9132a1f4405385b50eb6371a07ac055005a123408e40b79b9603340918dd51026371a056c49300ab015405b80f5015a01a479b80611a7a2c8420c856c81eb04d402a802d01ea0c1403083ce826b03ec26940858c5610f2039c02d1eb901560428023016e015478d804700e6048c795407380e6011c0668f53058e174c813813507ae0ef421087eb02a104d6323815080ab01a402a41238b6a1d6a02ac02300aa02dc0918f231e3212e401184510d19048e066804680ab01a402a410593a6409c2064055816e011c0828a470c563ca405b8047148e18ac1368054820b02dc2a181051e92029c2d28228820b09b44098690816f02dc0348640810b02140828629005e291c0564105810a00bc0ad40858046021408281530a563c740fb866c820b021408280438c5212bc0fb85ad02961474134873d0a0a010c0c94105810a02de13680b681af15bc1918413099209a4065c445081102de0308604810b01a47a180470b5e3d1c03bc629148d008e03b8023010a00b46e8408580461304011802c807b00b474740238046175401e80230b761d6c28b406d8b6216cc735403d80461f5c03b8085007a01b42fe8df880db16c40348fac807b01b404280230b763f7405b85b10a0600f46fa40b780da02142d880230b763f7403488a11f5e40cc0584085804616ec3ad81f280db01b403bc0230b82091c523846304220cac14781c1044501b62dd806d00461d6c16d406d804601b42b4812280db0fa401385c700461b7c1f2813500ee212c12a82f4804700040118dc7016e0532011c001004601b408e4023848601b40658001008e008c6e6808504da08d2011c0cb0002011c1238211063601b40118da701ae04146ea4139897e14443d140d788fa1522036c01901960004023806d01ae07a423188fd03320e7401180b7057604e40348ccb1e963a247a18e351e8e04a436a82a3119902de13680b6846b032c0008047048e118c11a812e83d3035c065800103d1035e05b80d704da000403940d7816e09b406580010022011c0cc82470046084418d824f00d23d0c7a480d71161093e0348e890f460e8c1144243819600040cc8046816f000405b423189760292116c4ab0a5610dc1a083c284531ecc3e883ac844714d4098403d8b620ee46fe8e011c0e00f44078e050c3e36aa0f9c5030b6616c413680611b0904462d98110800300041118229045a07cc771422d8452000411180cb016236cc06b8eeb097211440308d28845300043bd82238002019c111806b1bc9088e11180cb000203646f380d71bda12e422886d2844700042ac415780d6336206cc15701b107561c1835310d504462d88cec8207150c78540718b6239aa000c0710206088c088800100c615bc20c831e8207134c033826d00c21a72038c10300e23644220826d016101c603380708207032c0ea8103022316c46dd41038b76040c03584f500c606642d985b10b5a044406b86291c02032c1368cff0d3234120eac06900c2019c01985bb033216cc2d8822d03aa3c1c114854304da34ca0eac7a90f5e1da47fe88e912ba0752116c5ad0b6209f43148f028453) (ReplayFast.packedGroup 6 0x3a742d785b11d3e028c74141d583a203d468f415b82b6003412c41d180c639d2055c537080d000605581a70b1600020e1c5af1bc106e60318d54834f02ac2a181738b6616c47ba40b98b623daa055c5b1015606a40538f6d015606a42fe40ab815606a40538172815706a405381c30352029c0dc83ed005e10e42d881a70156391474e80b91ef1070e2d88f72837306a405383ed038616cc2d881b91ed5070e2d88f6b097211440decd5500c63b5a0dccf6f01b23dd20d9c1b31b62018469341b380c615da0b5c017039101ce00b807282bf16c402a41558b660152099c017016103ce28a82e0817f000c04680e5000a02d422489f1091e1494209816a802f0d9400b40899a2601841d58d9a809f018c6dd4017809e022407d80bf002d033e0308e048113022402780170266033c0798155012e018c03082271b6903ce0d6821b034a004c3a780f301b905560278017019e04cc044809702aa33ec0338d2a82ab005c02780cf00260a2c0fc83e700ce34d20a4c30b0e7904ce2a18016811304cc044414180c237a2099c017009e03e607d80bf822a028e10b884d0ca21a3a044c04f002e004c0d281ad0e9e105c10d821f026203740448529090102260448017009e033c0d681a5043e004c3a78413082e09440518097017e356c0318ede817f022400b804f019e02fc031849e81bb104c14040bf802e18ec0448d63084e33e46af867b1ad1028e2da8223088a09d41a54097835a087c10d80130e9e04c40d284170826025c17980a3042203741b880bf088e09d422d409784b200c405a8449012e238a067c013045a010a027c365009e005c0178013109a0f940ce872b096206cc42784e1068a1f72051c927040a20cc36e83f70efe033a027c3650146013c1b78d6a8147013c03280a2819f19742f040a380d634aa027c0cf009e03e41b780a2822700ec083c21b056e06e2051c0171ae2028c2a18d78807700ec10f824e81f3019407c403b807606f207cc04f019e03e405180170a8601ac69a40cf819e035e032836e819f02246ae806b1a51013e009801708021c9c25780e503660ed42378a2f083e1cdc2cb85550fce139200bc0cf06ca013c06b8e55009e035c089400b8016005a06bc155009e022400981071ca2035c73481c3050e39c470b805d1a2e06b410d821f00c2367c12c818904ce13b4101836711e1035e68b806102be367a06ac1ad0436087c0d28417006207ec07480d7049d0176102883307ee035418983110bc2177c13b805c8257104c29e82a6820f013c2d780fd9a26018c71240d78266035a027c365009e033e0a480fb0112081c133802f02560c5a04bc571012d013e02780cf1ade018c77940cf809e033c0318214819f0974027c149019e11ec00981a5082e03f408380630282204c1438e7f1e22027c2db8061009e36fa0a0c0891dd1041e0a481a5082e004c04480cf08f6359414382991a4616dc04f8d3300ce013c68140fd8292069420b8013019e11ec0a0806303a226c440985af01fa39f42db809f00c236ec027c259003a013c08341d180c602240f4416d8992080c4ea83f30bc105060a48141102616bc6c389bd1b121c3c16741418112413a06bc01304020fc437540cf8282033c6bf80631e09033e0a482c305a205b40e880d702be018c7898f0f1b7e3c440678ef282bf004c0d2851d0646104c134846881af057c00980d683a30b446c78d8d0026069428e82c70646104c26482691a66032c20483211b16116c4328d0282db02246b280631dd105060a082ab00c616bc78141418292050400981a50646104c26482690812111c12e806100c636d20a0c14902820b0c1688013034a14741918413099209a4065840908b605b403185af1e0e3c3478580cf1b7505b614b85af03ee075a0a0c0890b5e05020b5c2a70a71057e12c800b0165032e29280ca816702cc0ad414986ca05240b681490b5e057a0aac15502d605b61b78d7682d716bc0aa815f86de35ca0aac14901120a844da82b9068e11da0a4c14900ca01ac69941498b5e01940358d30828f01a41e241419ac204ee0318ee4826f050c20c81d48257004c06dc13b07ca1672046cb210952147420c845b143a1d8406d808c822716bc72b40fd9b0e018c785408981120cc40cd80fd0562090417e904b00060dd412b87910ee903f6044863503360cc40b681370256044c0a389e901f9044e04481131fb904ae0958fdc826f0dec825412b866218d40cd816d0c16412a089c3310c6a066c1a1904b02da090c3f4829481ab027c06a410d85621fec36b85b708b9041e16e814913aa044a044c0890c5604162d682b10c5604140018775037a17340f5410585820ac4315875504820cac19381310cc21ab40e8890081f3019417240d582be0a8a044c08902aa0b2c154815504510226009810d01120ba2048c19b041a084410d85948113066c048816b011206fc10981a5035a037410d87d705be04c41ab832b12a20844115823d05e60de41338317041604dc08280f901aa0b3425e88d31486220c50f8a3f02560ce42f1810681ab0354033806306d9035606a8da481f31484135823303fe03e409484bb028222e2082c2d70ff212ec08287730d4232a40318cc48417038c14d82bc83ff34d40308dc08123066c110800f054226d43f2808b04e604c419588f90492024406f8599069d))) (q (q (ReplayFast.packedGroup 6 0x2c400c862b148e005c0388153078e00643158017148e01c401b80778b62040a01bc4bd059a00da038c02d1d8d00de08084c70006027440385b107aa3bc200cc019006e032406580e700060b742d7806b00a2018c08e8d54806f00640358071006e005c27f81de80e300dc00c88ab0b6a07fc2d68291042201ac11582d300ce37e2036c06d08d5015e00b8056806f005c01b805780ae16cc2354057802e01c471e403784c6005c0a980e700320014001803702961f5c09a84bd059a043c05287c9180e3f1c40080630eba1a7c33b8ca71b16078434d83f7030a09c201bc01701c600dc0ad8154806f005c2d981010175006602b801901ce001400180f10fae38ac77a85d1006e331402e83fa80af00643eb8f10803319a400c805704fa3b2202bc0e3002e074c06d401981da036425e86e90f923f1c60380e7000a000c00c83f70dba017416e859d0162126402b8879012602bc0cb810900ed036607680d9057503b62d78e2481b312f425183d30dd20b343e380370e8219f41528005000603c476881591d7d03460318d4e8193229404040c7871e0c1a03fc35903ea04bc133807f133206dc107407f8b76085203bc5b303cd003e00787488087005c15f403f8386008e02180230d6218a4257802f007e01dc03e807f03261cdc38a80010176147c06c825e80ff01fc03b803f0086008c3588629095e00bc06880c70b1a16442b580c9000202ec28f841f01b31e3c3f240d180461ac427c84d6818f031c03f80230d6200bc27285a301ca097c386407f80ee00fc02184af005e1514053815e807f18a45238017008618a4257803f01ca126c0e384cf00fa01fc5118665069a0ad201fc0c70086008c257802f0dba034401784af0dba010c00b80bb018e008c35880d909ae02c41eb80ed025a00fc0358f86807f00fc0f18156825b01ac75040ed864203b40f18265025a186c0358e12825b01ac75840ed864203b40358ce681db04e40358cb081a3005c05d86b1047203440f1878681a3005c05d80d11c22181c75440d1858a0994252874c818f008c358812c80ff008c35884d700fe12b4068407f85d615542a5404381ce09bc0e380230d6218a401780430162291c05d80c700d605e203ec0230d62010a011c629095e00bc03e807f01da060c0da870d093609bc1738165004506d603f839d01ce20f4053418380fa010a076c07f01ca09bc2b480a680ff06d403e807f00a2089405ecedd00c6356203fc1b500fa01ac76e407d836a01f405e839d00fe01f403480ec817b12bc0ed8225030501fe0dd805080fb01f41b2807d002214cc23c80b1014e041a03ec4af0c5200bc14780030e1a126c233807f005e0a3c001870d08f212bc00980b108ce0e741d8807d03b202f408380a7047e07120dac02f002e06d40418a4b017506d60178017036a12bc1118217044e085c114c0170bf9089e36e8ce88447088c00b812d044e085c058806b1cca3ecc30d8f88842f089410b422781ce071c10b42238c52291c0b54217802e0364058806300d603646bd420b86ca07c60318d52838716bc065412b80d61b62065ced90196041e035805081b70d9406d40cb8196106406dcd5700c63b62065cf75034a16c479040b381960034059812b0add0146028836f1aa101460288f6c8077004c083874f007501461b2805081a7034c06d41a780ce04da0afc1a7008e3c5a09bcddf02be04dc6ee80650af904de0e18ddf0b62015400981f1042e12cc09b820b1b61085e6d88b21041507c62c381b3104a3772094c543004d013609886610d11009e0a680171bc207d401380650fca340a013cdf7029a005c0098de1107e36b400b8de1004e37fc1518cab1b3e04a43a58e0b002e37840fa88f1053a009c6ff802f1be212fc02681591bd50136164850e804f013470682091bc2008c4f98e0b03e236b441e85bb03ea009c7ee88f11be237ac14e842f059217d20f8c2091bc2210c011404d809a36b40a68017002620fc6f0404d829a005c0d681f11bc2086c09782671be205647048deb009a382c2e2821583ea0a142ed899705f107c600b8de107ca07c20dbc38f036d082e0318cf68387070c6ef40ed81da0824319802f1bb6082c07280e71b52376410a852b14621024210821708ae15e4368831b0b9e0b446f1421788421cb4295802f0412376c31988bf0c12378c1ec86d0842b08241b1420b84120ca41b14209802e020c02a420780aa09640f341f1849602020ddc83d0045067e18883150375066e2cf8591099206920acc359033607c436440df84b2103c0cf84190022037c0ac402b8b6a00aa097c081025e091c1428210840704c44ec82228403104424a41cd801a0c8c26481cc802b0054126844910f202f20ffca330b6a0a442d641fb802e054a0f3c02d1e3d046e08d8784830b02d41b486dc8303005c12d416f87ca061400d81e707ca06140b781810c3607dc2dc85b10eb63e420c0c3e5030a07dc2a185b11f8105be1f28181030904f618b868f02de0e6c09e86230acd061600b816b030a01520fcc53b00a907de00b814a83d73b640f4c5af1dad075e104880d08e614b20c6c18d023d065e1268a33032e096422480b50a6200542bf419784b2112405a824d032e0054362861504ee02f2051ce970b72040405180210ca63fac74c80651a3d028e6d480a300d23a62051c11501f6) (ReplayFast.packedGroup 6 0x16e1048da280b300440a1404580060a4a01ec0031fdd006676e8107007a00647b8403d88f602f401bcb2108321044055401980460112002c5b11aa9000e001847b00b1000e001801700b200bc002805b01750016002801900b2023401b80f70b0200f426c80671b2d00f60018017011a00dc07b8581007a0152046c0050006005c00c80b100b60312002c003002e0164017805b01760154002811701690016001801700b202c402d8055005e02ec01b8019000a28cc0ca824d06360d2445f808d0d620ccc1b880c1084201ac79b85cf1e91023602d8003002e016401780bb117e0154519831b006e0b14326828304ca409c3c281e11002016c001801700b200bc05d8037058a292c2da8f3f02d23d9a02dc03d0006005c02c802300d9000e06480590046032c02d81e90006019c0358137011a014202dc0230196016c031805f8b5e355202dc02303d5016600c8795006d00f602c805b00be008c01b82c5094a078c0f0829f035209fc3c48391007a054202fc023003206a4053817280b7016401180190abd016602c801903dd016602c81a9010210e202cc037058a12940f181e1053e09fc3c485b1072233ac01ec00500060fdc36e812700b500de01e80c9006e039402c8ed50126032401b80e5007a10e402cc03701ca017c02c803d002e010413d803701ca00f402c805f002e0264020c0af0081026602f8263006e039401e80978b620faa02fc03d006e039402f8097002e0a3204bc05f007a032401b80e51daa024e10580ac80bf06a4058806b007a00dc072805e80b300dc001819c807b00dc001819d0079012602a853b03bd00f604c80490192041c064803d013200dc02480e5003200040cb81a6807b0264064803d0126014201ec03d006e039402c8055032e011a02cc097013e249c0018005034a117c10283f700b1027e0648003006e084c0d6821f043602a405c838b033e027c129886d023e08442bd80fe817304c44a880b9023e0dc41bc82108173290409f8507030d02a60d28417035a086c10f80030b6a02a411e8203026208441a5895106e213dc2d340a98b6a06b410d821300060e2c0cf809f10da047c222895709d2102204bc097006e03940cb83650006084c0d681a50336087c10d877f0312067c04f811f031605b204fc003018e1db204bc03701ca006406a8097013d0266024803d006e039400c8017013201540238197018a005c04c8055006e039401e8047032e012400183e700d638d47a4854310ea3d1c3878f4a8133012403580b9007a0124068826302c2020c14f80990b6213fc7d78fad02ee02a2068c0d1053e02642d885b300c6361406cc5431b0d03463358017102602fe2d887f500d902e6024803d0126020c00c80b90a32130a05cc0b90b6200647c785430abd02e600c89e10b62018c2108d6100321fac7c1409380d6012601e8049002e00dc07281330172024c4098118817302bc038409387ba0aca024c0c90126014409580c900920d9475d4093819200dc0248ebb1dae03941b280930b5e032c01dc03b012d024e06481b280930324117403d819200f476880170e1100f60648049002e00f40d64049806e039402480c9014602e401b80e50092024c051c055032e02ea049c0190472012404981fb02fd024e0248547053e0e042508b2105b101260e780c9002e041a01ec22101a100de00c87e3000a00dc02481991d3a00fc74d4037802e00dc058806b002e00f401b80931d1101ce00b80d8807b0014001803d002e01ca01ec0a3007a07e474340a3800a000c0788302812700dc00c80031d4216cc75780230a863aac1f38eb080e70dac0514037817e01cc024826301f600dc00c8eb71d463a9c69080931d1a3854031829f0132180205fc073000a000c0714073809201cc00b80da80e7012400c85b100aa02fc07440498092008c07385af0192012401180e7019616c403940e7800a000c7598eb50b6600b4071c01706d63a7206cc5b1008d012600c80e8806f00dc02480d9000a000c2db80e706d6038a073ce9d06b206b410f81ec81c70d840e140db914a075206cc0811d05024e0538e9c806f00dc024c54302c500de00b8124803300dc2d88093009200643ec4093806e0064071827904c616c441c80631a41012601b81a9016100de01b8017003203240718279105e0124028826300c6347a024c037002e0064064827900d620ba01bc01901c600b402a81ff1d1d006607380190092024c00b803701d502be0cb8054806f16c4024826301ce00dc00c83ea813b0b3425f809c81270124131801901ce03246a98063006d012601b80190192039c024801701260a240f840938192012400b858700a1012600c80e70092072c02f806b006d012601b801901ce07fc3a2403781ce006478180c91daa005c2d88ec2803300dc0648049003217f40284019803218ac01b8a47019201240f385b11dae098c0dc4049803218ac08280030eea3f74825833105fa04340bd4037803218ac5238017012600dc05d804902d500de2d88083015e024c3ff8036815f024c01b8017003218ac523815304c607242d880631b11024e01b8017003218ac52386b1012602ec02a806b01de077a049c0190c5613b40498263006e00643158a47015e018c1d040af821e018c0d040938032150c01b806b003218ac52385b11f52043c7d64037802e)) (q (ReplayFast.packedGroup 6 0xcc015800100ae0174001803d004200440b786af096e0094347869b008a18c400a854300690116000801701e602c4243806b0f9220042d88fa90ce63eb2012c00100ae005c0244003800206fc021809900220094002868f01a6014c09e865d0c561ab4001404380ae0952015c0230002005c02b802b0a760154042806b09fd00ce011800100ae005c0588023006602140008023006614ec00b80550077001428b40358d060114021803a8067001400080170322072a011c033006a013c000801700aa013401184f4809b019c0394035806600d40008017007f01a40a640358002005c02a814d006a018400e40358002005c27f8054806700fc0198001006e005c0388641006e01c427f4033800200dc028805d002e18ac523804700e2063c01a8001002e18ac5238047006e035c019807901260c9c0264079843a05e2026c001002e18ac5238047006e035c019803500ba19bc0264035865601e2019c001006e00cc0f1862b148e001c107820d064e0cac115823b02fa210404882af061a1dcc0ae838713a6128424580051ae2017c0088eab0116030c01a4075800a3e8c7d78d730462017c756407382660002038c03700450126024802d00e9015e07d800e80a3015c038800f0b623e5402b85b100a200a40348dee80a3019402880570b620004038800719ba35b40f18069002212946f782c5013e3a9a028c0570b6201447bf407180ae014411c8071019a015c2d88f9d0002015c039861b00e216c466e80778b6a16b400086dd07ee19442ef81e10c0d01ce2a3805680e30b6c02bc0050002005c02b4051800a000400b805100af028c04d40518002005c2d882db009e17f47ca404f8246003a01fc001006e00fc014801709de332a01fc229006f00140cb800e806304a46fc402f849a28cc0708170804708a4000401f80020b142d984a5004e078c0148110800b004c0008017003e008c0178055000a011a017c02300fa008c00780b30046003c06f85b30061008e017802309fd00be00080170046190200fc001002e00bc01f803700aa007c007403f805e3cdc2d980231f2d00de017802305b5007e0008017000a3cda007c00f003e000400b804f007e00dc028403f8002005c01f805480a308dc2a6404f80e208dc13e40378002005c00f800f005a018c11b801c801f003c0008017017616c41318d6d00c63bc200fc00f000e000401b801f007e16cc2d883ab1f363dfc2a1814e807f000400b83ab017500de0078001002e00dc00fc263003d00de01480370b6207f201bc3ab19b9007e00081fb002e06fc047401d8b6200da007c01d001e098c0118001002e011c2d880971e0500760008017008e007400f40318b6217ea00fc001002e011c0188036801f000400b80470b62007c0078001002e011c01bc5b304c63612018c0730001007e0078001002e011c00ec5b30b6217ca007c001002e011c0078019003a204c2d88063020500760008017008e16c409d401984c616c406c8001102612e42288d60801f11ec0008017008e18ac01b80310636003c00c85b11b0634c42a185190ffa361a00cc001002e011c0fd8166801f000400b804703f6003c2d880631e19003e0008063002e011c2d880770c5600c418d85ad000207ec031842f1e0e018440387fd009e01ec04e850b00521a6c73e8407081228c400e8417010e0522003c001002e0864003800f0b62006400f80bf1026393c01b80fc803f00640008017043216c472a8305011100660008017043216c40098e5c802b16dc16a86a900fd004e0c08000801f001c000801706a20862003c02300ae00060038081000e0004110800e8017051c01980671bc90006003800104aa007c122875e800f0004028806b02560d94058400584b2004c00a4001800e000400283af0a4a0732002c005000e00bc005815f000e02cc000400b8002006400582a2800300fc000800506ca0234103403f800a06f4002803f000d00de02e8036800f000400280071aa63dbc20c81a50b6202b2001c0030381021e0018086809b000c026409f80063f82005c003001502660018fea8127000c085409180061a2203fc0030355017e001883a80bb000c19d4045800617b201dc003120d00c600187ac8053000c01840198006289a009c003113100260018fde800f000400280631da90006000800580fe0202000c005012600042d88f690006001404985b108f60cec01b81bc800b000c00281ad0436087c00981a508f6017400382df012204c40eb823d12a21eb43c0804503620d9a003c0050196000482e40058006004c1b28001001235340318ece800311ec000800501f60454426868f01f20802002c001000a0d946a780631da100160018001000a00c400582a2800b000400981ad0436087c10981a5000a001c06e874f0b1e04c409f89510319001e00180cb0002004c0038005003a04dc1b2806100bd001600180010026001c1dc8029000600040098fe100020d9400281d11a3d00160018005097603dc1dc80010026001c0d6821b034a0d9423d805d0052065c1338019046a05b40894019819600640f583210a3202943e5881f09e606e2002c00108f600ec00180f7077200040098007054600a2000c09308f609e40008197026e0184002409388f601540cb81e6800b06a4040800504f203d4000408d8b6616c406580231edd) (q (ReplayFast.packedGroup 5 0x3d2416384b902361912003c001002e000c0168055000e00f429d8011009500160028001002e000c02a81fb032e03bc05d4003802a002c0038003001200dc2d9800f0046037c033806302523412004c00700d616c40048051000e019c0318df50bb235ca004c00700d600240008083031d002600980070016000404185b11cba018c0ba80670f1237d44e980748007001c001806b0011000e00380150006006c028806300320072004c001001a002400f800b000e005400d80510a320c8456185b300ce00c200fc0010106001c00f800f0345007e0068009003e0004041800b0b62008403b80cd1f8100860fb8000803f0004003806700b5002e00380030002005c0058055006e0312005c01f000e000c0338063001609b467c401f806e001c00181ae802b00140008015000e005c00f8057012e010200fc00700d6001400a800700c635c200ac001000e005c04c801500a2015c010806703c9005600283b9000e000400b801500821ad200ac263000a0644003c02b00060dfc00f802b000e00dc0f94007804a001c02880010056005c2d985b109fe01b400a806902c6009c02f80651b090096015803b003f150c0124007803e001c0008017004a150c01f401f80ae0982003c0010056015c00f853b000e00942e189370042006c2a1802f0b66339401c8eae805f000c273401f80ca00940158003003e00f400885b307f9007e01e80110a76001c49b809500ca16cc2a1801f1a4500ae0128001002e0b8a014c0050002005c02a8029008e21d401780cd06aa000c0008017006600ac79a8e411d2a26c47b240338002005c02a803700063ca471a8e8913623d1a015c001002e01540238a330636000c28a802b1c6233247428f310946077432587228057000400b8055008e28cc18d8003135e383c748886f05fd0096021803500660144012802b008a16c40678d86808b0004001801700de16c409a804500323eb2022c5b100d23812021c001006e04ca00ac2c509760054090402f8052000c0174035804a000400b8eca805f017c0174033804a000400b803300aa00b429d8f5e8067015c01280b70a4500ae01280050002005c2168f52804b009401580050006000400b881a805700940158033000a0d42019c005000200ac1638025053e186c2d8827f0f0a3f1c01980350a2e37f480280771f6900d60028cea806700140148cea805700140008025002e3b0a012c025005601cc002805700a2003c2da80370002020c00185b10b5a18e40018141003100ae0018001002e3af2012c0010266008e00080571026014200ac7850f123f6c4e980a08007008c00185b900b2051402140038046) (ReplayFast.packedGroup 0 0x28001002e000c02a80150016001c02880bb005216d4519831b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33133 : (runProg 6 (evenMask 217) (s33133,get4 s33133 0) p33133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h98 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33133 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3852,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z5583,Z1029,Z1029⟩,⟨Z1899,Z6395,Z1899,Z1899⟩,⟨Z2818,(R Z7163 u118 118),Z2818,Z2818⟩⟩,⟨⟨Z288,Z4839,Z288,Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5809,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6652,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3032,(R Z7305 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5071,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z6020,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),(R Z6896 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3259,(R Z7466 u77 77),Z3259,Z3259⟩⟩,⟨⟨Z741,Z5263,Z741,Z741⟩,⟨(R u32 Z1629 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),Z7020,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3533,Z7705,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3871,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1127 85),Z5658,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,⟨(R u116 Z2873 116),(R (R Z7194 u74 74) u77 77),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u5 Z315 5),Z4908,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1316,Z5836,Z1316,Z1316⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨(R Z3077 u52 52),Z7345,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z562,Z5133,Z562,Z562⟩,⟨Z1485,Z6060,Z1485,Z1485⟩,⟨Z2327,(R Z6927 u118 118),Z2327,Z2327⟩,⟨Z3326,Z7498,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5303,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z6260,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R Z7051 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,Z7794,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z176,Z4741,Z176,Z176⟩,⟨Z1181,Z5695,Z1181,Z1181⟩,⟨Z2015,Z6570,Z2015,Z2015⟩,⟨Z2959,(R Z7214 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R Z352 u69 69),Z4946,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1360,Z5868,Z1360,Z1360⟩,⟨Z2217,(R (R Z6788 u77 77) u118 118),Z2217,Z2217⟩,⟨Z3141,(R Z7403 u77 77),Z3141,Z3141⟩⟩,⟨⟨(R u5 Z620 5),Z5184,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1533 32),(R Z6104 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),Z6952,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3412,Z7539,Z3412,Z3412⟩⟩,⟨⟨Z941,Z5417,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6306 u77 77),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2614 113),(R Z7080 u77 77),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3675,(R Z7848 u118 118),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4778,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1219 32),Z5737,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z6612 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2994 u114 114),(R Z7269 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z405,Z5046,Z405,Z405⟩,⟨Z1401,Z5968,Z1401,Z1401⟩,⟨Z2238,Z6856,Z2238,Z2238⟩,⟨Z3182,(R Z7436 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z688,Z5233,Z688,Z688⟩,⟨(R u32 Z1577 32),(R Z6150 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),(R Z6987 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,Z7563,Z3462,Z3462⟩⟩,⟨⟨Z989,Z5531,Z989,Z989⟩,⟨(R u98 Z1845 98),(R Z6346 u77 77),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7104,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),Z5591,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6406,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2830,Z7167,Z2830,Z2830⟩⟩,⟨⟨Z293,Z4858,Z293,Z293⟩,⟨Z1286,Z5816,Z1286,Z1286⟩,⟨Z2110,(R Z6682 u118 118),Z2110,Z2110⟩,⟨Z3042,Z7312,Z3042,Z3042⟩⟩,⟨⟨Z541,Z5097,Z541,Z541⟩,⟨(R u96 Z1444 96),Z6032,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R (R Z6902 u74 74) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R (R Z7480 u77 77) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z767,Z5267,Z767,Z767⟩,⟨(R u96 Z1643 96),(R Z6224 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),(R Z7030 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3560,Z7711,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,⟨(R Z1147 u118 118),Z5674,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1988,Z6498,Z1988,Z1988⟩,⟨(R u113 Z2927 113),(R (R Z7199 u74 74) u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z332,Z4915,Z332,Z332⟩,⟨Z1335,Z5852,Z1335,Z1335⟩,⟨(R u98 Z2164 98),Z6729,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u116 Z3087 116),Z7368,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z567,Z5140,Z567,Z567⟩,⟨Z1499,Z6074,Z1499,Z1499⟩,⟨Z2335,(R Z6935 u77 77),Z2335,Z2335⟩,⟨Z3335,Z7514,Z3335,Z3335⟩⟩,⟨⟨Z883,Z5309,Z883,Z883⟩,⟨(R u98 Z1749 98),Z6268,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2487 112),Z7055,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3642,(R Z7808 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z181,Z4751,Z181,Z181⟩,⟨(R u85 Z1188 85),Z5700,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2019,(R Z6582 u118 118),Z2019,Z2019⟩,⟨(R u50 Z2963 50),(R Z7224 u74 74),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z359,Z4981,Z359,Z359⟩,⟨Z1376,Z5872,Z1376,Z1376⟩,⟨Z2224,Z6795,Z2224,Z2224⟩,⟨(R Z3152 u117 117),(R Z7408 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u5 Z627 5),Z5192,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1547 96),Z6114,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),Z6957,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3428,Z7544,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5476,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1808,(R Z6318 u77 77),Z1808,Z1808⟩,⟨(R u116 Z2660 116),Z7086,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3699⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4782,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1235 96),Z5743,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6620,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,(R Z7275 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5058,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1406,Z5980,Z1406,Z1406⟩,⟨(R u48 Z2248 48),Z6862,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3208 u118 118),(R Z7441 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z697,Z5240,Z697,Z697⟩,⟨(R u32 Z1581 32),Z6164,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z6991,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3488,(R Z7583 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z1001,Z5541,Z1001,Z1001⟩,⟨(R u116 Z1850 116),Z6359,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2750,(R Z7123 u118 118),Z2750,Z2750⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3861,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5624,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1950 u34 34),Z6420,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2834 u117 117),(R Z7179 u74 74),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R Z298 u69 69),Z4880,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1299,Z5826,Z1299,Z1299⟩,⟨Z2119,Z6692,Z2119,Z2119⟩,⟨Z3047,Z7317,Z3047,Z3047⟩⟩,⟨⟨Z548,Z5110,Z548,Z548⟩,⟨(R u96 Z1451 96),Z6040,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,(R Z6909 u74 74),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7486 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z773 u77 77),Z5287,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1647 96),(R Z6234 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,(R Z7726 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨Z1165,Z5683,Z1165,Z1165⟩,⟨Z1994,Z6508,Z1994,Z1994⟩,⟨(R u113 Z2934 113),(R Z7204 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z343,Z4925,Z343,Z343⟩,⟨Z1342,Z5857,Z1342,Z1342⟩,⟨(R u98 Z2176 98),Z6771,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3105,Z7375,Z3105,Z3105⟩⟩,⟨⟨Z591,Z5146,Z591,Z591⟩,⟨(R u85 Z1510 85),Z6088,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R Z2344 u77 77),(R (R Z6941 u77 77) u118 118),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3352,Z7519,Z3352,Z3352⟩⟩,⟨⟨Z921,Z5353,Z921,Z921⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6284,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7069 u77 77),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3649,Z7815,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z186,Z4757,Z186,Z186⟩,⟨Z1193,Z5705,Z1193,Z1193⟩,⟨Z2024,Z6590,Z2024,Z2024⟩,⟨Z2975,(R Z7245 u74 74),Z2975,Z2975⟩⟩,⟨⟨Z375,Z4994,Z375,Z375⟩,⟨Z1385,Z5938,Z1385,Z1385⟩,⟨Z2229,Z6802,Z2229,Z2229⟩,⟨(R Z3157 u117 117),(R Z7414 u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z634,Z5211,Z634,Z634⟩,⟨(R u96 Z1558 96),Z6126,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z6963,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3436,Z7549,Z3436,Z3436⟩⟩,⟨⟨Z979,Z5505,Z979,Z979⟩,⟨(R Z1814 u97 97),(R (R Z6330 u77 77) u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 Z2671 116),Z7091,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3706⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4818,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1242 96),Z5749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z6634 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R Z7290 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5062,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1410,Z5996,Z1410,Z1410⟩,⟨(R u48 Z2259 48),(R Z6884 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3228,(R (R Z7456 u77 77) u118 118),Z3228,Z3228⟩⟩,⟨⟨(R Z723 u74 74),Z5253,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1601 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z7009,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3503,Z7617,Z3503,Z3503⟩⟩,⟨⟨Z1017,Z5561,Z1017,Z1017⟩,⟨(R u98 Z1857 98),Z6371,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2795,Z7142,Z2795,Z2795⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1121,Z5645,Z1121,Z1121⟩,⟨(R u98 Z1957 98),(R Z6432 u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2840,(R (R Z7188 u74 74) u77 77),Z2840,Z2840⟩⟩,⟨⟨Z308,Z4901,Z308,Z308⟩,⟨(R Z1305 u81 81),Z5830,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R Z2130 u97 97),Z6704,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3051,Z7324,Z3051,Z3051⟩⟩,⟨⟨Z558,Z5122,Z558,Z558⟩,⟨(R u96 Z1458 96),Z6048,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R Z6915 u74 74),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7493,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5292,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z6244,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R Z7045 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,Z7774,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3886,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1175 85),Z5687,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2006,Z6524,Z2006,Z2006⟩,⟨Z2942,(R (R Z7210 u74 74) u118 118),Z2942,Z2942⟩⟩,⟨⟨(R Z347 u69 69),Z4931,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1356 u74 74),Z5862,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2203,(R Z6782 u77 77),Z2203,Z2203⟩,⟨Z3121,Z7395,Z3121,Z3121⟩⟩,⟨⟨(R Z613 u74 74),Z5167,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1523 32),Z6096,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z6946,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,Z7532,Z3394,Z3394⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5389,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1765,Z6292,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7075 u77 77),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3658,(R Z7825 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z190,Z4770,Z190,Z190⟩,⟨(R u32 Z1212 32),Z5727,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),Z6598,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,(R Z7264 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z380,Z5028,Z380,Z380⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨Z2233,Z6831,Z2233,Z2233⟩,⟨Z3166,(R Z7420 u77 77),Z3166,Z3166⟩⟩,⟨⟨Z677,Z5227,Z677,Z677⟩,⟨(R u32 Z1573 32),Z6138,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z6970,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,(R Z7559 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z984 u81 81),Z5513,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1825,(R Z6338 u77 77),Z1825,Z1825⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7096,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3756⟩⟩,⟨⟨⟨Z267,Z4824,Z267,Z267⟩,⟨Z1254,Z5792,Z1254,Z1254⟩,⟨(R u112 Z2076 112),Z6644,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7299 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z5067,Z518,Z518⟩,⟨(R u32 Z1419 32),(R Z6012 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),Z6890,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3248,(R Z7461 u77 77),Z3248,Z3248⟩⟩,⟨⟨Z737,Z5259,Z737,Z737⟩,⟨(R u96 Z1606 96),(R Z6184 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),Z7014,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3510,(R Z7626 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z1023,Z5571,Z1023,Z1023⟩,⟨Z1871,Z6388,Z1871,Z1871⟩,⟨(R (R Z2808 u51 51) u53 53),Z7150,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1030 116),Z5584,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6396,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2821,(R Z7164 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z289,Z4843,Z289,Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5813,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6676 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7307,Z3035,Z3035⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5072,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z6022,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z6898,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3260,(R (R Z7469 u77 77) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z742,Z5264,Z742,Z742⟩,⟨(R u32 Z1633 32),(R Z6218 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2461 48),(R Z7027 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3553,(R Z7707 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1129 85),Z5660,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1978,Z6444,Z1978,Z1978⟩,⟨(R Z2890 u118 118),(R (R Z7195 u74 74) u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u5 Z316 5),Z4909,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1317,Z5837,Z1317,Z1317⟩,⟨Z2146,(R Z6716 u77 77),Z2146,Z2146⟩,⟨(R Z3078 u52 52),(R Z7348 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z563,Z5134,Z563,Z563⟩,⟨(R Z1488 u21 21),Z6066,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2329,Z6929,Z2329,Z2329⟩,⟨Z3328,Z7499,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5304,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z6262,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),(R Z7052 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7798 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z177,Z4745,Z177,Z177⟩,⟨(R u85 Z1185 85),Z5696,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2016,Z6572,Z2016,Z2016⟩,⟨(R u50 Z2960 50),(R Z7219 u74 74),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z353,Z4947,Z353,Z353⟩,⟨Z1368,Z5869,Z1368,Z1368⟩,⟨Z2218,(R Z6790 u77 77),Z2218,Z2218⟩,⟨Z3144,(R Z7404 u77 77),Z3144,Z3144⟩⟩,⟨⟨Z621,Z5185,Z621,Z621⟩,⟨(R u32 Z1534 32),Z6108,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z6954 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3418,(R Z7541 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5453,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,(R Z6308 u77 77),Z1796,Z1796⟩,⟨(R u113 Z2615 113),(R Z7081 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4779,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1221 32),Z5738,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6614,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2996 u114 114),(R Z7270 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u65 Z446 65),Z5053,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R Z5970 u77 77),Z1402,Z1402⟩,⟨Z2239,(R Z6858 u118 118),Z2239,Z2239⟩,⟨Z3184,(R Z7437 u77 77),Z3184,Z3184⟩⟩,⟨⟨Z689,Z5234,Z689,Z689⟩,⟨(R u32 Z1578 32),(R Z6152 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),Z6988,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3464,Z7564,Z3464,Z3464⟩⟩,⟨⟨Z992,Z5534,Z992,Z992⟩,⟨(R u98 Z1846 98),(R Z6348 u77 77),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2745 50),Z7105,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5597,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨Z2831,Z7170,Z2831,Z2831⟩⟩,⟨⟨(R Z294 u69 69),Z4866,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1290,Z5823,Z1290,Z1290⟩,⟨Z2113,(R Z6684 u118 118),Z2113,Z2113⟩,⟨Z3043,Z7313,Z3043,Z3043⟩⟩,⟨⟨Z542,Z5101,Z542,Z542⟩,⟨(R u96 Z1445 96),(R Z6034 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,(R Z6903 u74 74),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7481 u77 77) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z768,Z5272,Z768,Z768⟩,⟨(R u96 Z1644 96),(R Z6226 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z7031,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3561,(R Z7713 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z1148,Z5679,Z1148,Z1148⟩,⟨Z1989,Z6500,Z1989,Z1989⟩,⟨(R u113 Z2928 113),(R (R Z7200 u74 74) u77 77),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z333,Z4916,Z333,Z333⟩,⟨Z1337,Z5854,Z1337,Z1337⟩,⟨(R u98 Z2167 98),Z6745,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u116 Z3092 116),Z7370,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z573,Z5143,Z573,Z573⟩,⟨(R u85 Z1503 85),Z6076,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2338,(R Z6937 u77 77),Z2338,Z2338⟩,⟨Z3337,Z7515,Z3337,Z3337⟩⟩,⟨⟨(R u50 Z898 50),Z5312,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 Z1751 98),(R Z6274 u118 118),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2512 113),(R Z7063 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R Z7809 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z182,Z4752,Z182,Z182⟩,⟨(R u85 Z1189 85),Z5701,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2020,(R Z6584 u118 118),Z2020,Z2020⟩,⟨(R u50 Z2964 50),(R Z7239 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z365,Z4986,Z365,Z365⟩,⟨Z1377,Z5874,Z1377,Z1377⟩,⟨Z2225,Z6798,Z2225,Z2225⟩,⟨(R Z3153 u117 117),(R Z7409 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z628,Z5197,Z628,Z628⟩,⟨(R u96 Z1549 96),Z6116,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),Z6958,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,Z7545,Z3430,Z3430⟩⟩,⟨⟨Z967,Z5480,Z967,Z967⟩,⟨Z1809,(R Z6320 u77 77),Z1809,Z1809⟩,⟨(R u116 Z2662 116),Z7087,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3701⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4783,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1236 96),Z5744,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z6622,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R (R Z7284 u74 74) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z471,Z5059,Z471,Z471⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨(R u48 Z2249 48),(R Z6864 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3210 u118 118),(R Z7442 u77 77),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5242,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1582 32),Z6166,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z7001,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R Z7600 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R Z1014 u52 52),Z5558,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1852 116),Z6366,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2754,Z7125,Z2754,Z2754⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3862,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1095,Z5627,Z1095,Z1095⟩,⟨(R u98 Z1951 98),Z6422,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2835 u117 117),(R Z7180 u74 74),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z299,Z4882,Z299,Z299⟩,⟨(R Z1301 u81 81),Z5827,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2121,Z6696,Z2121,Z2121⟩,⟨Z3048,Z7318,Z3048,Z3048⟩⟩,⟨⟨Z550,Z5115,Z550,Z550⟩,⟨(R u96 Z1452 96),(R Z6042 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,(R (R Z6912 u74 74) u118 118),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7487 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z5288,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1648 96),(R Z6236 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R Z7039 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3579,Z7769,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1166,Z5684,Z1166,Z1166⟩,⟨Z1996,(R Z6514 u118 118),Z1996,Z1996⟩,⟨(R u113 Z2936 113),(R Z7206 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z344,Z4926,Z344,Z344⟩,⟨Z1348,Z5859,Z1348,Z1348⟩,⟨(R u98 Z2179 98),(R Z6774 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3108,(R Z7388 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z599,Z5147,Z599,Z599⟩,⟨(R Z1515 u77 77),Z6090,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R Z2345 u77 77),(R Z6943 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3357,Z7520,Z3357,Z3357⟩⟩,⟨⟨Z923,Z5357,Z923,Z923⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6286,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7071 u77 77),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3651,Z7817,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z187,Z4758,Z187,Z187⟩,⟨Z1199,Z5706,Z1199,Z1199⟩,⟨Z2025,Z6592,Z2025,Z2025⟩,⟨Z2976,(R Z7257 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z377,Z4996,Z377,Z377⟩,⟨Z1388,Z5951,Z1388,Z1388⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,⟨Z3158,(R Z7415 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u5 Z638 5),Z5217,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1559 96),Z6128,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),Z6964,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3437,Z7550,Z3437,Z3437⟩⟩,⟨⟨Z980,Z5506,Z980,Z980⟩,⟨(R Z1815 u97 97),(R (R Z6332 u77 77) u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 Z2672 116),Z7092,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3708⟩⟩,⟨⟨⟨Z261,Z4820,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5751,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R Z6636 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7293 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5063,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1411,Z5998,Z1411,Z1411⟩,⟨(R u48 Z2260 48),(R Z6886 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3233,(R Z7458 u77 77),Z3233,Z3233⟩⟩,⟨⟨Z724,Z5255,Z724,Z724⟩,⟨(R u96 Z1602 96),(R (R Z6176 u74 74) u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),(R Z7011 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,(R Z7623 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z1018,Z5563,Z1018,Z1018⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6374,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z2796,Z7145,Z2796,Z2796⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3867,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),Z5649,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1963 98),Z6434,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2865 u52 52),(R (R Z7189 u74 74) u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z309,Z4903,Z309,Z309⟩,⟨(R Z1306 u81 81),Z5831,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2133 u97 97),Z6708,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3052,Z7325,Z3052,Z3052⟩⟩,⟨⟨Z559,Z5126,Z559,Z559⟩,⟨Z1466,Z6050,Z1466,Z1466⟩,⟨Z2315,(R Z6917 u77 77),Z2315,Z2315⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5293,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z6250,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R Z7788 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,Z4733,Z173,Z173⟩,⟨(R u85 Z1177 85),Z5692,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2007,Z6526,Z2007,Z2007⟩,⟨Z2946,(R Z7211 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z348 u69 69),Z4932,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1357 u74 74),Z5864,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2204,(R Z6784 u77 77),Z2204,Z2204⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7398 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z5171,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1530 32),Z6098,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),Z6948,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R Z7534 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5391,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6294 u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7077 u77 77) u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3660,(R Z7843 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z191,Z4771,Z191,Z191⟩,⟨(R u32 Z1215 32),Z5730,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z6600,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,(R Z7265 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z383,Z5030,Z383,Z383⟩,⟨Z1397,Z5960,Z1397,Z1397⟩,⟨Z2235,Z6848,Z2235,Z2235⟩,⟨Z3175,(R Z7421 u77 77),Z3175,Z3175⟩⟩,⟨⟨Z678,Z5230,Z678,Z678⟩,⟨(R u32 Z1574 32),Z6140,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),Z6983,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,(R Z7560 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z985 u81 81),Z5524,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1827,(R Z6340 u77 77),Z1827,Z1827⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7098,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3758⟩⟩,⟨⟨⟨Z285,Z4825,Z285,Z285⟩,⟨Z1255,Z5794,Z1255,Z1255⟩,⟨Z2083,Z6646,Z2083,Z2083⟩,⟨Z3026,(R Z7300 u77 77),Z3026,Z3026⟩⟩,⟨⟨Z519,Z5068,Z519,Z519⟩,⟨(R u32 Z1420 32),Z6014,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),Z6892,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3250,(R (R Z7463 u77 77) u118 118),Z3250,Z3250⟩⟩,⟨⟨Z738,Z5260,Z738,Z738⟩,⟨(R u96 Z1607 96),(R Z6198 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),Z7015,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3512,Z7631,Z3512,Z3512⟩⟩,⟨⟨(R u116 Z1024 116),Z5572,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u5 Z1875 5),Z6390,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7151,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1031 116),Z5585,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6398,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2822,(R Z7165 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z290,Z4848,Z290,Z290⟩,⟨Z1281,Z5814,Z1281,Z1281⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6678 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3037,Z7309,Z3037,Z3037⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5078,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z6026,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),Z6899,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3261,(R Z7471 u77 77),Z3261,Z3261⟩⟩,⟨⟨Z748,Z5265,Z748,Z748⟩,⟨(R u32 Z1636 32),(R Z6220 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2463 48),(R Z7028 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3555,Z7709,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,Z5661,Z1133,Z1133⟩,⟨Z1983,Z6446,Z1983,Z1983⟩,⟨(R u113 Z2921 113),(R (R (R Z7197 u74 74) u77 77) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4910,Z320,Z320⟩,⟨Z1327,Z5842,Z1327,Z1327⟩,⟨Z2159,Z6717,Z2159,Z2159⟩,⟨(R u116 Z3080 116),Z7362,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z564,Z5135,Z564,Z564⟩,⟨(R Z1490 u21 21),Z6068,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2332,(R Z6932 u77 77),Z2332,Z2332⟩,⟨Z3331,Z7500,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5305,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z6264,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R Z7053 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,Z7800,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z179,Z4746,Z179,Z179⟩,⟨(R u85 Z1186 85),Z5697,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2017,Z6574,Z2017,Z2017⟩,⟨(R u50 Z2961 50),(R (R Z7222 u74 74) u118 118),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z354,Z4971,Z354,Z354⟩,⟨Z1374,Z5870,Z1374,Z1374⟩,⟨Z2219,(R Z6791 u77 77),Z2219,Z2219⟩,⟨Z3147,(R (R Z7406 u77 77) u118 118),Z3147,Z3147⟩⟩,⟨⟨Z622,Z5186,Z622,Z622⟩,⟨(R u32 Z1535 32),(R Z6110 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),Z6955,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3424,Z7542,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5459,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1798,(R Z6314 u77 77),Z1798,Z1798⟩,⟨(R u113 Z2616 113),Z7082,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4780,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1229 96),Z5741,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z6616,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2997 u114 114),(R Z7271 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z5056,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5974,Z1403,Z1403⟩,⟨Z2240,Z6860,Z2240,Z2240⟩,⟨Z3190,(R (R Z7439 u77 77) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z694,Z5236,Z694,Z694⟩,⟨(R u32 Z1579 32),Z6156,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z6989,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,Z7565,Z3465,Z3465⟩⟩,⟨⟨Z995,Z5537,Z995,Z995⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6352,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2748,Z7120,Z2748,Z2748⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3859,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5603,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1934,Z6414,Z1934,Z1934⟩,⟨Z2832,Z7171,Z2832,Z2832⟩⟩,⟨⟨(R Z295 u69 69),Z4875,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1292,Z5824,Z1292,Z1292⟩,⟨Z2115,(R Z6686 u118 118),Z2115,Z2115⟩,⟨Z3044,(R Z7315 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z545,Z5103,Z545,Z545⟩,⟨(R u96 Z1446 96),(R Z6036 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,(R Z6904 u74 74),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7482 u77 77) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z769,Z5284,Z769,Z769⟩,⟨(R u96 Z1645 96),(R Z6228 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z7034,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,(R Z7724 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨Z1154,Z5681,Z1154,Z1154⟩,⟨Z1990,Z6502,Z1990,Z1990⟩,⟨(R u113 Z2930 113),(R (R Z7201 u74 74) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z334,Z4921,Z334,Z334⟩,⟨Z1338,Z5855,Z1338,Z1338⟩,⟨Z2168,(R (R Z6749 u74 74) u77 77),Z2168,Z2168⟩,⟨(R u116 Z3093 116),(R Z7372 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z588,Z5144,Z588,Z588⟩,⟨Z1505,(R Z6084 u118 118),Z1505,Z1505⟩,⟨Z2342,(R Z6938 u77 77),Z2342,Z2342⟩,⟨Z3339,(R Z7517 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5332,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u98 Z1753 98),(R Z6276 u118 118),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z7065,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3645,(R Z7810 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z184,Z4755,Z184,Z184⟩,⟨(R u85 Z1190 85),Z5702,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2021,Z6586,Z2021,Z2021⟩,⟨Z2965,(R Z7240 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z366,Z4989,Z366,Z366⟩,⟨Z1380,Z5883,Z1380,Z1380⟩,⟨Z2226,Z6799,Z2226,Z2226⟩,⟨(R Z3155 u117 117),(R Z7410 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u5 Z632 5),Z5198,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1556 96),Z6118,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z6960,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3433,(R Z7547 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z968,Z5487,Z968,Z968⟩,⟨(R Z1812 u97 97),(R Z6322 u77 77),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2663 116),Z7088,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3703⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z4794,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨(R u96 Z1238 96),Z5745,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6624,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,(R (R Z7285 u74 74) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z472,Z5060,Z472,Z472⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u48 Z2254 48),(R Z6875 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,(R Z7443 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5250,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1599 96),Z6168,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R Z7004 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,(R Z7607 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R Z1015 u52 52),Z5559,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1854 116),Z6369,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2758 u53 53),Z7126,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨Z1954,Z6424,Z1954,Z1954⟩,⟨(R Z2837 u117 117),(R (R Z7183 u74 74) u118 118),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z300,Z4897,Z300,Z300⟩,⟨(R Z1302 u81 81),Z5828,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2122,Z6700,Z2122,Z2122⟩,⟨Z3049,Z7319,Z3049,Z3049⟩⟩,⟨⟨Z551,Z5117,Z551,Z551⟩,⟨(R u96 Z1456 96),(R Z6044 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R Z6913 u74 74),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7490,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z775,Z5289,Z775,Z775⟩,⟨(R u96 Z1649 96),Z6240,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),(R Z7040 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3589,(R Z7771 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3884,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1167,Z5685,Z1167,Z1167⟩,⟨Z2001,(R Z6516 u118 118),Z2001,Z2001⟩,⟨(R u113 Z2937 113),(R Z7207 u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z345,Z4927,Z345,Z345⟩,⟨(R Z1354 u74 74),Z5860,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2185 u74 74),Z6776,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3109,(R Z7389 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z600,Z5152,Z600,Z600⟩,⟨(R u32 Z1520 32),Z6092,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2346 u77 77),(R Z6944 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3363,Z7521,Z3363,Z3363⟩⟩,⟨⟨Z926,Z5362,Z926,Z926⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z6288,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7073 u77 77),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3654,(R Z7823 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z188,Z4763,Z188,Z188⟩,⟨(R u32 Z1209 32),Z5707,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z6594,Z2027,Z2027⟩,⟨Z2978,(R (R Z7260 u74 74) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z378,Z5001,Z378,Z378⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨Z2231,Z6804,Z2231,Z2231⟩,⟨Z3163,(R Z7416 u77 77),Z3163,Z3163⟩⟩,⟨⟨Z671,Z5224,Z671,Z671⟩,⟨(R u96 Z1560 96),Z6134,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R Z6966 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,Z7551,Z3439,Z3439⟩⟩,⟨⟨Z981,Z5508,Z981,Z981⟩,⟨(R Z1817 u97 97),(R Z6334 u77 77),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 Z2673 116),Z7093,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3710⟩⟩,⟨⟨⟨Z262,Z4822,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5785,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6640,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7294 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5065,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1412,Z6002,Z1412,Z1412⟩,⟨(R u48 Z2261 48),Z6887,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R Z7459 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z735,Z5257,Z735,Z735⟩,⟨(R u96 Z1603 96),(R Z6178 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),Z7012,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3506,(R Z7624 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u116 Z1019 116),Z5564,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1859 98),Z6376,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2797,(R Z7147 u118 118),Z2797,Z2797⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1124 85),Z5652,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z1968 98),Z6436,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2866 u52 52),(R (R Z7191 u74 74) u77 77),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z310,Z4904,Z310,Z310⟩,⟨Z1307,Z5834,Z1307,Z1307⟩,⟨(R Z2134 u97 97),Z6710,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3074 u52 52),(R Z7327 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z560,Z5129,Z560,Z560⟩,⟨Z1476,Z6052,Z1476,Z1476⟩,⟨Z2319,Z6918,Z2319,Z2319⟩,⟨Z3322,(R Z7496 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5298,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z6252,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),(R Z7049 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R Z7789 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z174,Z4734,Z174,Z174⟩,⟨(R u85 Z1178 85),Z5693,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2010,Z6528,Z2010,Z2010⟩,⟨(R u50 Z2957 50),(R Z7212 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z349 u69 69),Z4941,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1358 u74 74),Z5865,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2205,(R Z6785 u77 77),Z2205,Z2205⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7400 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z616,Z5178,Z616,Z616⟩,⟨(R u32 Z1531 32),Z6100,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z6950,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,Z7536,Z3397,Z3397⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5407,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6298 u77 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R Z7078 u77 77),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3663,(R Z7846 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z192,Z4772,Z192,Z192⟩,⟨(R u32 Z1216 32),Z5731,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z6604,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,(R (R Z7267 u74 74) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z403,Z5036,Z403,Z403⟩,⟨Z1398,(R Z5964 u74 74),Z1398,Z1398⟩,⟨Z2236,(R Z6851 u118 118),Z2236,Z2236⟩,⟨Z3177,(R Z7422 u77 77),Z3177,Z3177⟩⟩,⟨⟨Z679,Z5231,Z679,Z679⟩,⟨(R u32 Z1575 32),Z6142,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z6984,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,Z7561,Z3456,Z3456⟩⟩,⟨⟨(R Z986 u81 81),Z5526,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1843 u52 52),(R Z6342 u77 77),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7099,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3759⟩⟩,⟨⟨⟨Z286,Z4828,Z286,Z286⟩,⟨(R (R Z1275 u9 9) u17 17),Z5801,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2084,Z6648,Z2084,Z2084⟩,⟨Z3028,(R (R Z7302 u77 77) u118 118),Z3028,Z3028⟩⟩,⟨⟨Z522,Z5069,Z522,Z522⟩,⟨(R u32 Z1425 32),Z6016,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),Z6893,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3255,(R Z7464 u77 77),Z3255,Z3255⟩⟩,⟨⟨Z739,Z5261,Z739,Z739⟩,⟨(R u96 Z1608 96),(R Z6200 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R Z7017 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3514,Z7697,Z3514,Z3514⟩⟩,⟨⟨(R u116 Z1025 116),Z5574,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u5 Z1886 5),Z6392,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7153 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3856,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1036,Z5586,Z1036,Z1036⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6400,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2823,(R Z7166 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z292,Z4854,Z292,Z292⟩,⟨Z1283,Z5815,Z1283,Z1283⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6680 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7311,Z3041,Z3041⟩⟩,⟨⟨Z539,Z5083,Z539,Z539⟩,⟨(R u96 Z1440 96),Z6030,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),Z6900,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3262,(R (R Z7479 u77 77) u118 118),Z3262,Z3262⟩⟩,⟨⟨Z749,Z5266,Z749,Z749⟩,⟨(R u32 Z1642 32),(R Z6222 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R Z7029 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3559,Z7710,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5671,Z1138,Z1138⟩,⟨Z1984,Z6448,Z1984,Z1984⟩,⟨(R u113 Z2924 113),(R (R Z7198 u74 74) u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z331,Z4911,Z331,Z331⟩,⟨Z1333,Z5849,Z1333,Z1333⟩,⟨(R Z2162 u34 34),Z6728,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u116 Z3086 116),(R Z7365 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z565,Z5137,Z565,Z565⟩,⟨(R u85 Z1497 85),Z6070,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2333,(R Z6933 u77 77),Z2333,Z2333⟩,⟨Z3333,Z7513,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5306,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z6266,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),Z7054,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,Z7801,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z180,Z4750,Z180,Z180⟩,⟨(R u85 Z1187 85),Z5699,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2018,Z6576,Z2018,Z2018⟩,⟨Z2962,(R Z7223 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z356,Z4979,Z356,Z356⟩,⟨Z1375,Z5871,Z1375,Z1375⟩,⟨Z2223,(R Z6792 u77 77),Z2223,Z2223⟩,⟨Z3150,(R Z7407 u77 77),Z3150,Z3150⟩⟩,⟨⟨(R u5 Z626 5),Z5189,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1546 96),(R Z6112 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),Z6956,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,Z7543,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5473,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1800,(R Z6316 u77 77),Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z7084,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4781,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1232 96),Z5742,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6618,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2998 u114 114),(R (R Z7273 u74 74) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u65 Z452 65),Z5057,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨Z2241,Z6861,Z2241,Z2241⟩,⟨(R Z3206 u118 118),(R Z7440 u77 77),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z695,Z5237,Z695,Z695⟩,⟨(R u32 Z1580 32),Z6162,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),Z6990,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,Z7566,Z3467,Z3467⟩⟩,⟨⟨Z997,Z5540,Z997,Z997⟩,⟨(R u98 Z1848 98),Z6358,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2749,Z7121,Z2749,Z2749⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5618,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1946 u34 34),Z6416,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2833,(R Z7174 u74 74),Z2833,Z2833⟩⟩,⟨⟨(R Z296 u69 69),Z4877,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1293,Z5825,Z1293,Z1293⟩,⟨Z2116,(R Z6688 u118 118),Z2116,Z2116⟩,⟨Z3046,Z7316,Z3046,Z3046⟩⟩,⟨⟨Z547,Z5105,Z547,Z547⟩,⟨(R u96 Z1450 96),Z6038,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2306,(R Z6906 u74 74),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7483 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z771 u77 77),Z5286,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1646 96),(R Z6230 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),Z7035,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,(R Z7725 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z1155,Z5682,Z1155,Z1155⟩,⟨Z1993,Z6504,Z1993,Z1993⟩,⟨(R u113 Z2933 113),(R Z7202 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z336,Z4924,Z336,Z336⟩,⟨Z1340,Z5856,Z1340,Z1340⟩,⟨(R u98 Z2170 98),(R Z6764 u77 77),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3101,Z7374,Z3101,Z3101⟩⟩,⟨⟨Z590,Z5145,Z590,Z590⟩,⟨(R u85 Z1507 85),Z6086,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2343 u77 77),(R Z6939 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3341,Z7518,Z3341,Z3341⟩⟩,⟨⟨Z920,Z5342,Z920,Z920⟩,⟨(R u98 Z1756 98),Z6280,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7068 u77 77),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3647,(R Z7811 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z185,Z4756,Z185,Z185⟩,⟨Z1191,Z5704,Z1191,Z1191⟩,⟨Z2022,Z6588,Z2022,Z2022⟩,⟨(R u50 Z2966 50),(R (R Z7243 u74 74) u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z374,Z4992,Z374,Z374⟩,⟨Z1383,(R Z5934 u118 118),Z1383,Z1383⟩,⟨Z2228,(R Z6801 u118 118),Z2228,Z2228⟩,⟨(R Z3156 u117 117),(R Z7412 u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u5 Z633 5),Z5203,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1557 96),Z6120,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z6962,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,Z7548,Z3434,Z3434⟩⟩,⟨⟨Z971,Z5501,Z971,Z971⟩,⟨(R Z1813 u97 97),(R Z6324 u77 77),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 Z2664 116),(R Z7090 u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3704⟩⟩,⟨⟨⟨Z247,Z4812,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5746,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6628,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R (R Z7286 u74 74) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z475,Z5061,Z475,Z475⟩,⟨Z1409,Z5994,Z1409,Z1409⟩,⟨(R u48 Z2255 48),(R Z6877 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,(R Z7453 u77 77),Z3222,Z3222⟩⟩,⟨⟨(R Z721 u77 77),Z5252,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1600 96),(R Z6172 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z7006,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3501,(R Z7613 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z1016,Z5560,Z1016,Z1016⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6370,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2787,(R Z7140 u118 118),Z2787,Z2787⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u21 21),Z5642,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z1955 98),(R Z6430 u118 118),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2839 u117 117),(R Z7185 u74 74),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R u5 Z302 5),Z4900,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R Z1304 u81 81),Z5829,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2128,Z6702,Z2128,Z2128⟩,⟨Z3050,Z7323,Z3050,Z3050⟩⟩,⟨⟨Z557,Z5120,Z557,Z557⟩,⟨(R u96 Z1457 96),Z6046,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R Z6914 u74 74),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7492,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z5291,Z777,Z777⟩,⟨(R u96 Z1650 96),Z6242,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),(R Z7042 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3595,Z7773,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3885,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1168,Z5686,Z1168,Z1168⟩,⟨Z2004,Z6520,Z2004,Z2004⟩,⟨(R u113 Z2939 113),(R Z7208 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z346,Z4929,Z346,Z346⟩,⟨Z1355,Z5861,Z1355,Z1355⟩,⟨Z2189,(R Z6779 u77 77),Z2189,Z2189⟩,⟨Z3115,(R Z7390 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z612 u74 74),Z5164,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1522 32),Z6094,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2347 u77 77),(R Z6945 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3393,Z7531,Z3393,Z3393⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5368,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z6290,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7074 u77 77),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3656,(R Z7824 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z189,Z4767,Z189,Z189⟩,⟨(R u32 Z1210 32),Z5712,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z6596,Z2028,Z2028⟩,⟨Z2979,(R Z7262 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z379,Z5007,Z379,Z379⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨Z2232,Z6805,Z2232,Z2232⟩,⟨Z3164,(R (R Z7418 u77 77) u118 118),Z3164,Z3164⟩⟩,⟨⟨Z676,Z5225,Z676,Z676⟩,⟨Z1572,Z6136,Z1572,Z1572⟩,⟨(R u112 Z2389 112),Z6968,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R Z7557 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z983 u81 81),Z5511,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,(R Z6336 u77 77),Z1818,Z1818⟩,⟨(R u116 Z2674 116),Z7094,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3735⟩⟩,⟨⟨⟨Z263,Z4823,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5788,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6642,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7296 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨(R u32 Z1414 32),(R Z6010 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),Z6888,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3235,(R Z7460 u77 77),Z3235,Z3235⟩⟩,⟨⟨Z736,Z5258,Z736,Z736⟩,⟨(R u96 Z1604 96),(R Z6182 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z7013,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3509,(R Z7625 u118 118),Z3509,Z3509⟩⟩,⟨⟨(R u116 Z1022 116),Z5565,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6384 u118 118),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2807,Z7149,Z2807,Z2807⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3869,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1126 85),Z5657,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1974 u118 118),Z6440,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u116 Z2872 116),(R (R Z7193 u74 74) u77 77),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u5 Z314 5),Z4905,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1315,Z5835,Z1315,Z1315⟩,⟨(R Z2135 u97 97),Z6712,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3075,Z7329,Z3075,Z3075⟩⟩,⟨⟨Z561,Z5132,Z561,Z561⟩,⟨Z1482,Z6058,Z1482,Z1482⟩,⟨Z2326,Z6919,Z2326,Z2326⟩,⟨Z3324,Z7497,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5302,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z6258,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),(R Z7050 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R Z7790 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z175,Z4740,Z175,Z175⟩,⟨Z1180,Z5694,Z1180,Z1180⟩,⟨Z2014,Z6532,Z2014,Z2014⟩,⟨Z2958,(R Z7213 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z350 u69 69),Z4942,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1359 u74 74),Z5867,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2209,(R Z6786 u77 77),Z2209,Z2209⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7402 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z5183,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1532 32),(R Z6102 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z6951,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,Z7538,Z3399,Z3399⟩⟩,⟨⟨Z936,Z5414,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6300 u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z7079 u77 77),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3672,(R Z7847 u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z193,Z4773,Z193,Z193⟩,⟨(R u32 Z1218 32),Z5733,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R Z6610 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2993 u114 114),(R Z7268 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z404,Z5042,Z404,Z404⟩,⟨Z1400,Z5966,Z1400,Z1400⟩,⟨Z2237,Z6853,Z2237,Z2237⟩,⟨Z3181,(R Z7435 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z680,Z5232,Z680,Z680⟩,⟨(R u32 Z1576 32),Z6144,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z6985,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,Z7562,Z3460,Z3460⟩⟩,⟨⟨(R Z988 u81 81),Z5529,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6344 u77 77),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7102 u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3760⟩⟩,⟨⟨⟨Z287,Z4831,Z287,Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5807,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6650,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3031,(R Z7304 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z531,Z5070,Z531,Z531⟩,⟨(R u32 Z1426 32),Z6018,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z6894,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3258,(R Z7465 u77 77),Z3258,Z3258⟩⟩,⟨⟨Z740,Z5262,Z740,Z740⟩,⟨(R u32 Z1628 32),(R Z6206 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),Z7019,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3528,(R Z7700 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u116 Z1028 116),Z5576,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6394,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7155,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33133 ok33133)
