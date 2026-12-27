import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s26308 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7600977371862391160848) (lf 2113540) (lf 2113540)) (node (lf 97318390292621) (lf 93469293838378) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 1107975676206415908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566517)) (node (node (lf 11745353871) (lf 8043699236229295472668) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 8781343808202534502408) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 129757942218856) (lf 135804250415315) (lf 135804250415315)) (lf 137454927200446)) (node (node (lf 32437673631771) (lf 7600977388355065577518) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 9224443970540092112908) (lf 4094074925) (lf 4094074925)) (lf 14832853149) (lf 3162411)) (node (node (lf 1315079681179164676) (lf 9530515470) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 118211393167559) (lf 8707773011286746021908) (lf 118211393167559) (lf 118211393167559)) (lf 128108474212521) (lf 3309933))) (node (node (node (lf 1368207) (lf 7896026202248525037592) (lf 1368207) (lf 1368207)) (node (lf 8707709976289488486564) (lf 15972966510) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 9076707902657212792870) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577650871)) (node (node (lf 97316510998665) (lf 7895990176750040891422) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512784544570728470) (lf 111059801817096) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8120901657) (lf 8707908148962381332554) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 33537051025429) (lf 9298140900131284402234) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 91268994875406) (lf 4228341815) (lf 4228341815)) (lf 14967038159) (lf 3375425)) (node (node (lf 11745435815) (lf 891801246838079508) (lf 11745435815) (lf 11745435815)) (node (lf 1044953874766045382) (lf 130851950936086) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 139104396091621) (lf 3408249))) (node (node (node (lf 11342585993) (lf 8043492070646436053020) (lf 11342585993) (lf 11342585993)) (node (lf 131403519221927) (lf 1044950573076250706) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399313) (lf 909820591002435626) (lf 14027399313) (lf 14027399313)) (lf 1121531562716496056)) (node (node (lf 98966516727957) (lf 9297996769550045495326) (lf 98966516727957) (lf 98966516727957)) (node (lf 16711622839) (lf 9076743914961557405704) (lf 16711622839) (lf 16711622839)) (lf 67626341195803) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 765700456466169864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516153) (lf 8560235084195285319694) (lf 516153) (lf 516153)) (lf 1826977) (lf 3342663)) (node (node (lf 101716168335525) (lf 1125988427595989014) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241755211) (lf 111061009776666) (lf 6241755211) (lf 6241755211)) (lf 1648379043718479918) (lf 5829855753602429288464))) (node (node (node (lf 94568470151309) (lf 8043564128240474112028) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288719377) (lf 630578722407284744) (lf 3288719377) (lf 3288719377)) (node (lf 7852433491) (lf 13288505414) (lf 7852433491) (lf 7852433491)) (lf 114852675792889672658288700)) (node (node (lf 14429708439) (lf 7379517376979811090472) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 93467883945996) (lf 138001394393243) (lf 138001394393243)) (lf 138003407855771) (lf 3490077)) (node (node (lf 8191075032088930599054) (lf 738678858970333196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 8707610881700160389140) (lf 1515681) (lf 1515681)) (lf 15638257863) (lf 3359067)) (node (node (lf 163830319906859) (lf 1107975679092113444) (lf 163830319906859) (lf 163830319906859)) (node (lf 1062970472298815690) (lf 7305676355290286866468) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 132507057856721) (lf 7600770206279531741200)))) (node (node (node (node (lf 73733) (lf 5829873772398985314328) (lf 73733) (lf 73733)) (node (lf 130303739125925) (lf 13288874054) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967751) (lf 7748398214159633039398) (lf 131405666967751) (lf 131405666967751)) (lf 68727329169461)) (node (node (lf 1187857) (lf 8855419025868775440412) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 91268592222216) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 137454523727976) (lf 135804116164807) (lf 135804116164807)) (lf 1056881)) (node (node (lf 1270046982769180699) (lf 9298086850338686091310) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107757) (lf 6272559595874242691086) (lf 8389107757) (lf 8389107757)) (lf 16980353229) (lf 3326251)) (node (node (lf 125906229502117) (lf 1044923633766301710) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865450695) (lf 1062930883705405460) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 136904835670185) (lf 3285391))) (node (node (node (lf 1630375) (lf 7822347312344609701912) (lf 1630375) (lf 1630375)) (node (lf 26941189349391) (lf 16778215457) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465169) (lf 8707908129171172032550) (lf 5436465169) (lf 5436465169)) (lf 66528440393833)) (node (node (lf 7674638256168252850316) (lf 8043591150937750011934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287310998) (lf 130851011411976) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564368585) (lf 1062964968565866578) (lf 14564368585) (lf 14564368585)) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 88520753422358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 8560054940210190172174) (lf 4228243487) (lf 4228243487)) (lf 14966972575) (lf 3506497)) (node (node (lf 1035927981531660455) (lf 1062938032678469652) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769480) (lf 945838392905187350) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057627309) (lf 3506553))) (node (node (node (lf 15944059559941) (lf 6862945485923151052828) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015105904783) (lf 129753177555052) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 9076843012845057409066) (lf 5839167571) (lf 5839167571)) (lf 68727731871803)) (node (node (lf 954862087519273109) (lf 7600977379558972555294) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416524441) (lf 78074720927756) (lf 12416524441) (lf 12416524441)) (lf 104576584825608357357961242) (lf 3326231)) (node (node (lf 17044242358287) (lf 891801246032773128) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 1071934784425279502) (lf 499761) (lf 499761)) (lf 1777873) (lf 3244363)) (node (node (lf 128104984289445) (lf 891801247240732698) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315529805) (lf 130852219371546) (lf 7315529805) (lf 7315529805)) (lf 16175194287) (lf 5829873768000938803216))) (node (node (node (lf 918828892453732493) (lf 8043600157037493141532) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670225) (lf 6272532570977943535624) (lf 3288670225) (lf 3288670225)) (node (lf 7852433429) (lf 127556905664586) (lf 7852433429) (lf 7852433429)) (lf 139104999932092)) (node (node (lf 84626873552489231146975240) (lf 7600959370658021179432) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260044443) (lf 108861046964236) (lf 138001260044443) (lf 138001260044443)) (lf 9224371956933029609626) (lf 3195173)) (node (node (lf 1318945) (lf 891801246301208588) (lf 1318945) (lf 1318945)) (node (lf 5167980549) (lf 8781415872393642328084) (lf 5167980549) (lf 5167980549)) (lf 16040911015) (lf 3440993)) (node (node (lf 102266259734699) (lf 909818394999078950) (lf 102266259734699) (lf 102266259734699)) (node (lf 1062970472298815628) (lf 111061680865316) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1085498367650955440) (lf 6420241635954756255760)))) (node (node (node (node (lf 2483200005) (lf 6862900447727854010392) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 13557047370) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491851) (lf 127554489745446) (lf 131406606491851) (lf 131406606491851)) (lf 7986667575)) (node (node (lf 44533509398537) (lf 7379454321087469649950) (lf 44533509398537) (lf 44533509398537)) (node (lf 103366442524836) (lf 7305676339897124077576) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061571222) (lf 137454792163436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260675)) (node (node (lf 120409073901723) (lf 7896107283534492270646) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 8781316789903305113614) (lf 12685107357) (lf 12685107357)) (lf 6376087631) (lf 3522861)) (node (node (lf 125356406538405) (lf 1107974028549603342) (lf 125356406538405) (lf 125356406538405)) (node (lf 7047028807) (lf 8781388851895389683734) (lf 7047028807) (lf 7047028807)) (lf 9150666052579047833768) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 6641539521041959993372) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743823) (lf 1044943976006484038) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448525) (lf 115460130095146) (lf 14027448525) (lf 14027448525)) (lf 113643749955258445950812216)) (node (node (lf 15944596496389) (lf 7379535385880762466334) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825639449) (lf 7453376393276635529224) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1108016358136643694) (lf 14564270233) (lf 14564270233)) (lf 3326221)) (node (node (lf 121506572230805) (lf 10805583988) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 115458251046926) (lf 1564859) (lf 1564859)) (lf 761945) (lf 3195205)) (node (node (lf 22542605918217) (lf 765700457405693974) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 738675009069023258) (lf 181425459003467) (lf 181425459003467)) (lf 139104127393965) (lf 3375485))) (node (node (node (lf 42333143932933) (lf 7527046286976412385308) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384938639) (lf 6051162634893771505672) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 9224434979833511772202) (lf 120410953392339) (lf 120410953392339)) (lf 138555311210682)) (node (node (lf 47832447000599) (lf 9150512888952648220702) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 81373255860236) (lf 1531963) (lf 1531963)) (lf 138003542139083) (lf 3490073)) (node (node (lf 52228882915343) (lf 1071945231127920648) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 675621315750838292) (lf 1564861) (lf 1564861)) (lf 1892581) (lf 3490125)) (node (node (lf 128105521160329) (lf 88521021751322) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 8707809043382299934746) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040714415) (lf 7822122127965194256400))) (node (node (node (lf 43433863553039) (lf 7822257242551085383708) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 8559928836122088685576) (lf 11879702673) (lf 11879702673)) (node (lf 990910679573217428) (lf 135253487173706) (lf 990910679573217428) (lf 990910679573217428)) (lf 16846348511)) (node (node (lf 84122774184073) (lf 9298059825442386935848) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 129751768203276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6241869853) (lf 3211559)) (node (node (lf 270353) (lf 88520082227212) (lf 270353) (lf 270353)) (node (lf 178126521434116) (lf 115458653700116) (lf 178126521434116) (lf 178126521434116)) (lf 1908841) (lf 3539297)) (node (node (lf 1417261) (lf 1125991177113255974) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 130852890460196) (lf 61028197556295) (lf 61028197556295)) (lf 958547) (lf 7600842263873569800208)))) (node (node (node (node (lf 1237129) (lf 8043492068447412797464) (lf 1237129) (lf 1237129)) (node (lf 130304812884133) (lf 15570575464) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 135251071254566) (lf 131405532684431) (lf 131405532684431)) (lf 136905775440055)) (node (node (lf 82209907429036952849055752) (lf 8043555122140730982430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 846777897163456660) (lf 8707628889501600137224) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5973401673) (lf 16509747316) (lf 5973401673) (lf 5973401673)) (lf 3350935)) (node (node (lf 119859250954395) (lf 8043708259921224646714) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091061) (lf 7748326143371455447054) (lf 16980091061) (lf 16980091061)) (lf 14967070935) (lf 3359035)) (node (node (lf 161631296618535) (lf 738678859507204116) (lf 161631296618535) (lf 161631296618535)) (node (lf 7047028745) (lf 111060741341206) (lf 7047028745) (lf 7047028745)) (lf 68727060930605) (lf 3539313))) (node (node (node (lf 9740205143287027277828) (lf 7526983236581629083676) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 91277957943850287122137102) (lf 1044946175029739594) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 11409457194) (lf 14027432137) (lf 14027432137)) (lf 136905775456441)) (node (node (lf 46732801187861) (lf 7896044219945569435678) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 909801899304763400) (lf 8120639513) (lf 8120639513)) (lf 51133398278219) (lf 3440913)) (node (node (lf 121506572181645) (lf 725162012505718792) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 9530408974) (lf 12819226783) (lf 12819226783)) (lf 106390194915959185433296928) (lf 3162439)) (node (node (lf 57727112224777) (lf 1062938032812687382) (lf 57727112224777) (lf 57727112224777)) (node (lf 13826097355) (lf 7748398207562563272730) (lf 13826097355) (lf 13826097355)) (lf 1135039063399170220) (lf 3473789))) (node (node (node (lf 9887797121271134789636) (lf 6715398554930970476572) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8781505959783715651726) (lf 7748263089678137262088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14631469267) (lf 115462009143366) (lf 14631469267) (lf 14631469267)) (lf 68727732084797)) (node (node (lf 1252047979033116695) (lf 9150566932148176764958) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67623924883483) (lf 7748326142271943819276) (lf 67623924883483) (lf 67623924883483)) (lf 138003676356811) (lf 3293467)) (node (node (lf 105014032031895) (lf 725157614727577612) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548473) (lf 7748371182666264117268) (lf 1548473) (lf 1548473)) (lf 15906676901) (lf 3342675)) (node (node (lf 8560118005452542083208) (lf 891802896977936420) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793849485) (lf 7305658340891777351716) (lf 121509793849485) (lf 121509793849485)) (lf 111225898279995991998988336) (lf 6420178585559972954128))) (node (node (node (lf 10671497359) (lf 9150422815860589019164) (lf 10671497359) (lf 10671497359)) (node (lf 16174686381) (lf 666607519426314248) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 130855977467986) (lf 47834326425623) (lf 47834326425623)) (lf 16846151871)) (node (node (lf 119309428007061) (lf 7822320301741961707564) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094124085) (lf 137448349712396) (lf 4094124085) (lf 4094124085)) (lf 8389369885) (lf 3424553)) (node (node (lf 1319057) (lf 747686058359308302) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 9933062164) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1621357445551554600) (lf 3342697)) (node (node (lf 59926403964941) (lf 945849391041364010) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104501263) (lf 7453376408669798318116) (lf 52232104501263) (lf 52232104501263)) (lf 1666398940256174162) (lf 8043618164838932889616))))) (node (node (node (node (node (lf 872488965) (lf 8043708236831480463376) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 1107978977626996778) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300615) (lf 1125990074984333348) (lf 114912858300615) (lf 114912858300615)) (lf 7852433461)) (node (node (lf 13892837519) (lf 8043708243428550230044) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864357) (lf 6125057697579801018376) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 130857453863016) (lf 135804250415303) (lf 135804250415303)) (lf 135255903944894)) (node (node (lf 50029859676187) (lf 7822347324439237607470) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 1107962482066882572) (lf 4094074909) (lf 4094074909)) (lf 14832804045) (lf 3195179)) (node (node (lf 1315079681447600132) (lf 891801246435426318) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127007486189767) (lf 8560235087493820203028) (lf 127007486189767) (lf 127007486189767)) (lf 136905372803273) (lf 3342701))) (node (node (node (lf 1630351) (lf 8043618169236979400728) (lf 1630351) (lf 1630351)) (node (lf 8707709976289488486540) (lf 1319028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 8707809049979369701414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 135805189939383)) (node (node (lf 114908697043081) (lf 8043564129339985739806) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 115457848393736) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 1071967769774112842) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 51129237069845) (lf 88519813898248) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 7748380186566983991310) (lf 4228341807) (lf 4228341807)) (lf 1827031) (lf 3408193)) (node (node (lf 12282306727) (lf 909815645347594260) (lf 12282306727) (lf 12282306727)) (node (lf 972891882211819656) (lf 10067279894) (lf 972891882211819656) (lf 972891882211819656)) (lf 132507057823917) (lf 3424633))) (node (node (node (lf 13490266249) (lf 8855148809891132719132) (lf 13490266249) (lf 13490266249)) (node (lf 105015105904807) (lf 1071972170840522834) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948497) (lf 945849388021465130) (lf 16174948497) (lf 16174948497)) (lf 136904768684216)) (node (node (lf 116558702772373) (lf 7600959365160463040542) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416622761) (lf 9224443968341068857352) (lf 12416622761) (lf 12416622761)) (lf 50033349713947) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 9127075848) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516145) (lf 8707809036785230168078) (lf 516145) (lf 516145)) (lf 1810649) (lf 3490121)) (node (node (lf 128104447402149) (lf 747686059164614682) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315497035) (lf 115459056353306) (lf 7315497035) (lf 7315497035)) (lf 201218077605934) (lf 6420151563962208682000))) (node (node (node (lf 112160656195725) (lf 6862999529118679597084) (lf 112160656195725) (lf 112160656195725)) (node (lf 7583703087) (lf 9076428662987640897544) (lf 7583703087) (lf 7583703087)) (node (lf 5704933397) (lf 135253218738246) (lf 5704933397) (lf 5704933397)) (lf 114852675792889672121417788)) (node (node (lf 963870386419859607) (lf 7896026211044618059816) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015911211163) (lf 7453250294686092181516) (lf 105015911211163) (lf 105015911211163)) (lf 138003407790235) (lf 3359007)) (node (node (lf 8191210140627843104918) (lf 747686058225090572) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 9076545763175022510100) (lf 1450145) (lf 1450145)) (lf 15638257831) (lf 3318163)) (node (node (lf 163831125213227) (lf 765703206922960934) (lf 163831125213227) (lf 163831125213227)) (node (lf 990906280989769868) (lf 8560054952304818077732) (lf 990906280989769868) (lf 990906280989769868)) (lf 132506789224625) (lf 7895918111459421437968)))) (node (node (node (node (lf 1409392645) (lf 6862891440528599253016) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 13288611910) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439695047) (lf 108862791794726) (lf 122609439695047) (lf 122609439695047)) (lf 2023543)) (node (node (lf 9346855575561) (lf 9150566931048665137180) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 7453232278088559411208) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 130857722298476) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 1270064574955225115) (lf 8043618184630142189620) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107741) (lf 81373390077966) (lf 8389107741) (lf 8389107741)) (lf 14832738461) (lf 3391789)) (node (node (lf 98967590600869) (lf 1062938032275816462) (lf 98967590600869) (lf 98967590600869)) (node (lf 1646665) (lf 9076861015148939018260) (lf 1646665) (lf 1646665)) (lf 9150666052579048063144) (lf 3309935))) (node (node (node (lf 891803995751956616) (lf 6198817663272125448220) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 26941189316623) (lf 16778535034) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 9076861025044543668262) (lf 5436448785) (lf 5436448785)) (lf 66528440393817)) (node (node (lf 7674638256168252850312) (lf 6863008537417445982238) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076653869361651826838) (lf 9127755784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 9076861049233799479378) (lf 16711885013) (lf 16711885013)) (lf 3178765)) (node (node (lf 85837127663781805736280076) (lf 91270270689318) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 765690009763528718) (lf 12819325111) (lf 12819325111)) (lf 1826975) (lf 3522881)) (node (node (lf 1384489) (lf 1125988427461771284) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045320) (lf 9076743922658138800150) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 139104127590605) (lf 3539321))) (node (node (node (lf 24740957921293) (lf 7379454319987958022172) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746027) (lf 1126029660020228204) (lf 131404458746027) (lf 131404458746027)) (node (lf 6107603027) (lf 8781713122063677227050) (lf 6107603027) (lf 6107603027)) (lf 8255135803)) (node (node (lf 1237015) (lf 8043699237328807100446) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 7748272099076415275020) (lf 16711622825) (lf 16711622825)) (lf 121510733439179) (lf 3408153)) (node (node (lf 34636696870935) (lf 909815644542287880) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9076870019049658892302) (lf 466993) (lf 466993)) (lf 1777825) (lf 3293515)) (node (node (lf 101716168319113) (lf 909815645750247450) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448781) (lf 10335715354) (lf 5436448781) (lf 5436448781)) (lf 132507191861423) (lf 6420169578360718196752))) (node (node (node (lf 1171471) (lf 7379535384781250838556) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 78074452492296) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530389) (lf 129755928952906) (lf 119311307530389) (lf 119311307530389)) (lf 1139548160517701820)) (node (node (lf 84628054252200188107210772) (lf 7822320299542938452008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855787295844155546) (lf 111060070252556) (lf 855787295844155546) (lf 855787295844155546)) (lf 6241869909) (lf 3309861)) (node (node (lf 270367) (lf 945844441829752844) (lf 270367) (lf 270367)) (node (lf 178126521466952) (lf 765693308298412052) (lf 178126521466952) (lf 178126521466952)) (lf 16577781959) (lf 3473761)) (node (node (lf 11678351531) (lf 945847192018108454) (lf 11678351531) (lf 11678351531)) (node (lf 1695823) (lf 115459727441956) (lf 1695823) (lf 1695823)) (lf 1085497268139327664) (lf 7600833256674315042832)))) (node (node (node (node (lf 172037) (lf 7379409281792660979736) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 14093533217) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439694991) (lf 129753513033766) (lf 122609439694991) (lf 122609439694991)) (lf 16712130791)) (node (node (lf 82208726765350394861289480) (lf 8043537107742221467678) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103366442524820) (lf 7453250292487068925960) (lf 103366442524820) (lf 103366442524820)) (node (lf 9076770979996205891734) (lf 15972860014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293443)) (node (node (lf 102265185861787) (lf 9150548930943806783542) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091067) (lf 666610817961197582) (lf 16980091067) (lf 16980091067)) (lf 6376087583) (lf 3457327)) (node (node (lf 125356406571173) (lf 1125988427059118094) (lf 125356406571173) (lf 125356406571173)) (node (lf 4899528713) (lf 91269531746326) (lf 4899528713) (lf 4899528713)) (lf 9150666052578913616040) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 6715326497336932417564) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810447) (lf 1071965573770756166) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448521) (lf 127554758180906) (lf 14027448521) (lf 14027448521)) (lf 113643749955258445145505848)) (node (node (lf 29139004497941) (lf 7527109338470707314718) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 8560199052099731406856) (lf 8120639541) (lf 8120639541)) (lf 16711884953) (lf 3211535)) (node (node (lf 121506572230797) (lf 725156514947497992) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 127552879132686) (lf 12819292335) (lf 12819292335)) (lf 761937) (lf 3227973)) (node (node (lf 57727112241189) (lf 10805755926) (lf 57727112241189) (lf 57727112241189)) (node (lf 181425459019851) (lf 9224110711864247484442) (lf 181425459019851) (lf 181425459019851)) (lf 1135039063399366860) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 7822194192156302082076) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 6272523563778688778248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119861130461395) (lf 1071950177588068394) (lf 119861130461395) (lf 119861130461395)) (lf 2072701)) (node (node (lf 47832447049751) (lf 9298086841542593069086) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 7453151215494289850380) (lf 67624059232283) (lf 67624059232283)) (lf 138003542139035) (lf 3522841)) (node (node (lf 52231030431771) (lf 88519813791752) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 84672327663636) (lf 1564857) (lf 1564857)) (lf 1884388) (lf 3539277)) (node (node (lf 6789194545579406164104) (lf 747687708901818404) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323595) (lf 945840591928442906) (lf 130306155323595) (lf 130306155323595)) (lf 1080995317645164718) (lf 8043483056850111528976))) (node (node (node (lf 43433863667727) (lf 7896044218846057807900) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 639585921662042120) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315028) (lf 137452510462026) (lf 120960776315028) (lf 120960776315028)) (lf 16846348479)) (node (node (lf 101715094462613) (lf 7527055302971760164908) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126003273486385306) (lf 130851279847436) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 8389369941) (lf 3227943)) (node (node (lf 1319071) (lf 725160913396727822) (lf 1319071) (lf 1319071)) (node (lf 178126521466884) (lf 127553281785876) (lf 178126521466884) (lf 178126521466884)) (lf 66528037642313) (lf 3178857)) (node (node (lf 33538124898341) (lf 11409825834) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 11006804004) (lf 43435743043599) (lf 43435743043599)) (lf 1007735) (lf 7379517363785671557136)))) (node (node (node (node (lf 1368201) (lf 7379454317788934766616) (lf 1368201) (lf 1368201)) (node (lf 130303739076749) (lf 15839010924) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 137450094542886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775308983)) (node (node (lf 79724190736521) (lf 6862972508620426952734) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 8781415865796572561416) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 16778215540) (lf 5973401625) (lf 5973401625)) (lf 3449251)) (node (node (lf 119859250970779) (lf 8043744288718243676218) (lf 119859250970779) (lf 119859250970779)) (node (lf 12684992669) (lf 6125057700878335901710) (lf 12684992669) (lf 12684992669)) (lf 14967070927) (lf 3473723)) (node (node (lf 161631833489447) (lf 747686058761961492) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485877768) (lf 115458787917846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639378441600868396) (lf 3473779))) (node (node (node (lf 9740205152083120300036) (lf 7600770212876601507868) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318524510375) (lf 1062960573539254346) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948557) (lf 135251339690026) (lf 16174948557) (lf 16174948557)) (lf 136905775325369)) (node (node (lf 10182981059645553156100) (lf 8043618172535514284062) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639157) (lf 8560235080896750436360) (lf 12416639157) (lf 12416639157)) (lf 51133398212635) (lf 3457297)) (node (node (lf 121508719730837) (lf 725164211529007112) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 135249460641806) (lf 1564847) (lf 1564847)) (lf 1827037) (lf 3211591)) (node (node (lf 89464347826477860678582280) (lf 1071945232067444758) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14631403723) (lf 765696606833295386) (lf 14631403723) (lf 14631403723)) (lf 1135037413527748780) (lf 3506557))) (node (node (node (lf 112710479126669) (lf 6862972507520915324956) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715618958) (lf 8559919828922833928200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14631485651) (lf 127556637229126) (lf 14631485651) (lf 14631485651)) (lf 68727732019293)) (node (node (lf 10671562903) (lf 9298140884738121613342) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751533025091610) (lf 6272631652368769122316) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 138003676356763) (lf 3391773)) (node (node (lf 122606218076311) (lf 725160913262510092) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548465) (lf 9076536755975767752724) (lf 1548465) (lf 1548465)) (lf 129757943210148) (lf 3359063)) (node (node (lf 8560118009301034123400) (lf 909817295487451172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871693) (lf 7748380198661611896868) (lf 130305886871693) (lf 130305886871693)) (lf 111225898279995991730552880) (lf 6862900443329807499280))) (node (node (node (lf 11745239183) (lf 9297996768450533867548) (lf 11745239183) (lf 11745239183)) (node (lf 11879653521) (lf 82472499068936) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 14093811794) (lf 65426780905495) (lf 65426780905495)) (lf 16577847487)) (node (node (lf 7969714099905612644488) (lf 7600869301964008489006) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124077) (lf 8781596011980690964492) (lf 4094124077) (lf 4094124077)) (lf 14832853205) (lf 3457321)) (node (node (lf 1351717) (lf 765700456868823054) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 135249863294996) (lf 179225630408775) (lf 179225630408775)) (lf 1621361843598065704) (lf 3178861)) (node (node (lf 59926403915789) (lf 1044928582843695146) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 891802893958037540) (lf 61028197523471) (lf 61028197523471)) (lf 8389599349) (lf 7600959357463881646096))))) (node (node (node (node (node (lf 1409359877) (lf 9150512881256066826256) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 1125993376136511530) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 9224480012531250675748) (lf 131405666967755) (lf 131405666967755)) (lf 68727597867093)) (node (node (lf 113811198828687) (lf 8043735265026314502172) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661720085) (lf 6272631650169745866760) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 15570206824) (lf 122609976631495) (lf 122609976631495)) (lf 1056893)) (node (node (lf 50031738724379) (lf 8855364992568851546158) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 1125976880844800012) (lf 8389107765) (lf 8389107765)) (lf 16980353237) (lf 3244331)) (node (node (lf 99517413531813) (lf 909815644944941070) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 8707809040083765051412) (lf 13893181639) (lf 13893181639)) (lf 136905372803241) (lf 3211631))) (node (node (node (lf 1368215) (lf 7822320290746845429784) (lf 1368215) (lf 1368215)) (node (lf 8707709976289488437388) (lf 1056884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 8781596026274342125606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1117028512710705334)) (node (node (lf 6493974569610265067656) (lf 6862999530218191224862) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802505322663) (lf 127552476479496) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 8707908153360427843666) (lf 16711885015) (lf 16711885015)) (lf 3211529)) (node (node (lf 33537051025421) (lf 88520082333708) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 93468018163726) (lf 4228341791) (lf 4228341791)) (lf 14967038111) (lf 3440961)) (node (node (lf 15503532199) (lf 945844442366623764) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 135249997512726) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 900812294652559497) (lf 9150296715071022415900) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 96218744414351) (lf 127554154299496) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855378520966094717072) (lf 9076743933653255077930) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056315)) (node (node (lf 116560313385109) (lf 7896107270340352737310) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622745) (lf 1107960283043627016) (lf 12416622745) (lf 12416622745)) (lf 67626072694811) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 10805641224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056831) (lf 945833994858676238) (lf 1056831) (lf 1056831)) (lf 1810641) (lf 3162443)) (node (node (lf 128104447402121) (lf 765700457674129434) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996941) (lf 127553684439066) (lf 5167996941) (lf 5167996941)) (lf 16175194343) (lf 7600743184681767469072))) (node (node (node (lf 112161729937549) (lf 8043591149838238384156) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288702993) (lf 9224002615577585745928) (lf 3288702993) (lf 3288702993)) (node (lf 7852466261) (lf 137452242026566) (lf 7852466261) (lf 7852466261)) (lf 114852675792886373586534460)) (node (node (lf 1253401) (lf 8043618178033072422952) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 765688910251900940) (lf 138001528610987) (lf 138001528610987)) (lf 9224371956933029675210) (lf 3490079)) (node (node (lf 8191210140627843104910) (lf 765700456734605324) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 855787295642878112) (lf 93468420816916) (lf 855787295642878112) (lf 855787295642878112)) (lf 16577847527) (lf 3375457)) (node (node (lf 163831125229611) (lf 11141390374) (lf 163831125229611) (lf 163831125229611)) (node (lf 1062963875027697804) (lf 8707628904894762926116) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1085498367919587504) (lf 8043492064049366286352)))) (node (node (node (node (lf 2483134469) (lf 8043483061248158040088) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884139) (lf 13556596769) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717255) (lf 111061815083046) (lf 131405532717255) (lf 131405532717255)) (lf 8121147447)) (node (node (lf 26939175854089) (lf 9298140883638609985564) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 8707610875103090622472) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 15838642284) (lf 135804116164759) (lf 135804116164759)) (lf 3195139)) (node (node (lf 1270064576834273307) (lf 7822320306140008218676) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107381) (lf 7748299121773691174926) (lf 12685107381) (lf 12685107381)) (lf 16980353181) (lf 3457325)) (node (node (lf 1026919682631073957) (lf 1071945231530573838) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436416071) (lf 84672461881366) (lf 5436416071) (lf 5436416071)) (lf 8855486620552901755048) (lf 3342703))) (node (node (node (lf 1122313) (lf 6346391615862070296604) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 909835987185123398) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 108863060230186) (lf 5436416017) (lf 5436416017)) (lf 66528440393785)) (node (node (lf 7674638256168252833928) (lf 7379517371482252951582) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 135249057988616) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 1071972167820623954) (lf 14564368537) (lf 14564368537)) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 93469293944874) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 108861181181966) (lf 12819325103) (lf 12819325103)) (lf 778333) (lf 3547567)) (node (node (lf 26940786663461) (lf 738678859641421846) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1107967979625021462) (lf 1663051) (lf 1663051)) (lf 139104127590573) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 8043537106642709839900) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 5239505895649074839560) (lf 131403384971407) (lf 131403384971407)) (node (lf 6107619411) (lf 1062942978333311018) (lf 6107619411) (lf 6107619411)) (lf 139105067032763)) (node (node (lf 30238650343447) (lf 8043708244528061857822) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 639588120685297676) (lf 16711622809) (lf 16711622809)) (lf 138003542139091) (lf 3424537)) (node (node (lf 52228882915351) (lf 945844441561317384) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056817) (lf 1107963581578510350) (lf 1056817) (lf 1056817)) (lf 1712289) (lf 3342667)) (node (node (lf 128105521160357) (lf 945844442769276954) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241755149) (lf 135250265948186) (lf 6241755149) (lf 6241755149)) (lf 16040911055) (lf 6862891436130552741904))) (node (node (node (lf 25840603766799) (lf 7527109337371195686940) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 7453124191697502322696) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785941) (lf 130855440597066) (lf 121510330785941) (lf 121510330785941)) (lf 139104060407996)) (node (node (lf 84628054252200188107210760) (lf 7896107275837910876200) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261226) (lf 115458116829196) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 6241869901) (lf 3326245)) (node (node (lf 270365) (lf 1044923633632083980) (lf 270365) (lf 270365)) (node (lf 1459212463857270788) (lf 108861583835156) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 16577781927) (lf 3490145)) (node (node (lf 12483657899) (lf 1071947981584711718) (lf 12483657899) (lf 12483657899)) (node (lf 44535523139655) (lf 127554355527716) (lf 44535523139655) (lf 44535523139655)) (lf 974965) (lf 7379481334988652527632)))) (node (node (node (node (lf 303109) (lf 7600770210677578252312) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 14094180434) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 130853024677926) (lf 131405532717199) (lf 131405532717199)) (lf 16712130775)) (node (node (lf 82209907429036952849072140) (lf 6862963501421172195358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101167217803412) (lf 7748398197666958622728) (lf 101167217803412) (lf 101167217803412)) (node (lf 9076798002144061472918) (lf 135255903092846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3318163)) (node (node (lf 119857371906203) (lf 8043681238323460374586) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058221) (lf 82472901722126) (lf 12685058221) (lf 12685058221)) (lf 6376054815) (lf 3506479)) (node (node (lf 1368103) (lf 725162013311025172) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 93468555034646) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 6862900449926877265948) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770711055) (lf 108862456627270) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948559) (lf 129753781469226) (lf 16174948559) (lf 16174948559)) (lf 113643749955257345633878072)) (node (node (lf 46731190542357) (lf 7600896314765679738910) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 8707773004689676255240) (lf 3825541145) (lf 3825541145)) (lf 9150562459341049888920) (lf 3244303)) (node (node (lf 121508719730843) (lf 725157614459142152) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819292319) (lf 129751902421006) (lf 12819292319) (lf 12819292319)) (lf 1056857) (lf 3293509)) (node (node (lf 57727112241161) (lf 909815645481811990) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 91269800181786) (lf 120410416455883) (lf 120410416455883)) (lf 1135039063399366828) (lf 3416479))) (node (node (node (lf 9887652997286160605188) (lf 8043555121041219354652) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8781505959783715651750) (lf 76974940848136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119861130461395) (lf 1107978974741299242) (lf 119861130461395) (lf 119861130461395)) (lf 68727732084845)) (node (node (lf 1252030385236410391) (lf 8043744273325080887326) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 34638576050203) (lf 82472767504396) (lf 34638576050203) (lf 34638576050203)) (lf 122610245066955) (lf 3244315)) (node (node (lf 86441664369572614550765582) (lf 1107974028146950152) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564849) (lf 6125057704176870785044) (lf 1564849) (lf 1564849)) (lf 15906709733) (lf 3359055)) (node (node (lf 8560118009301034123428) (lf 765702107411333156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 9076743924857162055706) (lf 114912724082829) (lf 114912724082829)) (lf 1974385) (lf 6198817656675055681552))) (node (node (node (lf 1216014783430656015) (lf 8043618171436002656284) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879686313) (lf 81372987424776) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 127557442535506) (lf 1761367) (lf 1761367)) (lf 16846282975)) (node (node (lf 101715094446217) (lf 7527109346167288709164) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 9396191244) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8389369933) (lf 3309863)) (node (node (lf 1319069) (lf 725164211931660302) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 129752305074196) (lf 1630279) (lf 1630279)) (lf 66528037642281) (lf 3211625)) (node (node (lf 24741897609229) (lf 891806195512819754) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534031) (lf 135250937036836) (lf 52232104534031) (lf 52232104534031)) (lf 974931) (lf 7896026197850478526480)))) (node (node (node (node (lf 1630345) (lf 7600842268271616311320) (lf 1630345) (lf 1630345)) (node (lf 130304812884109) (lf 15972810785) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 9076689888258703278118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577781975)) (node (node (lf 97316511015053) (lf 7379481342685233922078) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307581975) (lf 765686711228645384) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 137455463252086) (lf 5973385241) (lf 5973385241)) (lf 3482023)) (node (node (lf 1286173) (lf 8855419042361449857082) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 90169483231246) (lf 16980091053) (lf 16980091053)) (lf 1827035) (lf 3506491)) (node (node (lf 161631833538599) (lf 765700457271476244) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035271) (lf 127553416003606) (lf 128107132035271) (lf 128107132035271)) (lf 1639371844329504812) (lf 3252619))) (node (node (node (lf 9740205152083657170948) (lf 7822131141761518780444) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524510351) (lf 1071967772794011722) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 137450362978346) (lf 14027432081) (lf 14027432081)) (lf 136904835801273)) (node (node (lf 117110136316053) (lf 8855274911780210950174) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 8707809033486695284744) (lf 12416639145) (lf 12416639145)) (lf 67626206978075) (lf 3490065)) (node (node (lf 121508719730829) (lf 738678858701897736) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564831) (lf 137448483930126) (lf 1564831) (lf 1564831)) (lf 1827033) (lf 3227975)) (node (node (lf 89464347826477860678565896) (lf 88520753315862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14631420107) (lf 9224137733462011756570) (lf 14631420107) (lf 14631420107)) (lf 1957999) (lf 3539325))) (node (node (node (lf 112711552868493) (lf 7527055294175667142684) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 8707493781512778776584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 129755660517446) (lf 1744981) (lf 1744981)) (lf 68727732019261)) (node (node (lf 14429659287) (lf 7379472340983537303592) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 90169349013516) (lf 103916399583387) (lf 103916399583387)) (lf 138003407855819) (lf 3440925)) (node (node (lf 105014032031887) (lf 725162012774154252) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548449) (lf 7748380189865518874644) (lf 1548449) (lf 1548449)) (lf 16040927463) (lf 3424599)) (node (node (lf 8560118009301034107016) (lf 1071946882073083940) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323533) (lf 8560036937906308562980) (lf 130306155323533) (lf 130306155323533)) (lf 111225898279994892218925104) (lf 7379409277394614468624))) (node (node (node (lf 13892722831) (lf 7822320292945868685340) (lf 13892722831) (lf 13892722831)) (node (lf 16174686377) (lf 84671522357256) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 135254024044626) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577716415)) (node (node (lf 7969822190145161576584) (lf 8043618181331607306286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 945832895347048460) (lf 4094124061) (lf 4094124061)) (lf 14832853197) (lf 3506473)) (node (node (lf 29140078370853) (lf 9529729038) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167279687) (lf 137448886583316) (lf 179226167279687) (lf 179226167279687)) (lf 132506789404841) (lf 3195245)) (node (node (lf 90673421238059478307651596) (lf 1062942981353209898) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61029271330831) (lf 8560199067492894195748) (lf 61029271330831) (lf 61029271330831)) (lf 8121131061) (lf 7822320286348798918672))))) (node (node (node (node (node (lf 2483101701) (lf 9298086833846011674640) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 13288128545) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 93469628776486) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867061)) (node (node (lf 927837191354318991) (lf 8043744272225569259548) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325524299813) (lf 90169080578056) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804653068499) (lf 135255500439656) (lf 135804653068499) (lf 135804653068499)) (lf 1056889)) (node (node (lf 50031738740763) (lf 9150512897748741242926) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 9224479999337111142412) (lf 4094009373) (lf 4094009373)) (lf 14832803997) (lf 3309867)) (node (node (lf 125905692598437) (lf 945844441963970574) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 1044916485195890708) (lf 127008023109831) (lf 127008023109831)) (lf 132506789159081) (lf 3244399))) (node (node (node (lf 1630359) (lf 7896107267041817853976) (lf 1630359) (lf 1630359)) (node (lf 1433647) (lf 16510099574) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 945847188998209574) (lf 5436465225) (lf 5436465225)) (lf 2039929)) (node (node (lf 7674566190327676371080) (lf 7600869293167915466782) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 855785096552431766) (lf 129751499767816) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384921) (lf 9076843034835289964626) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 51129237069837) (lf 88520216551438) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 7748398200965493506062) (lf 4228309023) (lf 4228309023)) (lf 1827023) (lf 3473729)) (node (node (lf 15503581351) (lf 1044923634168954900) (lf 15503581351) (lf 15503581351)) (node (lf 1044953874296258696) (lf 137449020801046) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104396091565) (lf 3473785))) (node (node (node (lf 1155085) (lf 9297870667660967264284) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 1126027460996972648) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1044928579823796266) (lf 1728595) (lf 1728595)) (lf 8389615675)) (node (node (lf 116560313417877) (lf 8043681222930297585694) (lf 116560313417877) (lf 116560313417877)) (node (lf 16711622837) (lf 6272532573176966791180) (lf 16711622837) (lf 16711622837)) (lf 67626072629275) (lf 3277079)) (node (node (lf 8117414157133615890572) (lf 9127862280) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 499769) (lf 9076743918260092289038) (lf 499769) (lf 499769)) (lf 1810593) (lf 3195211)) (node (node (lf 97318121808009) (lf 10805788698) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 129752707727386) (lf 59928551710733) (lf 59928551710733)) (lf 16175194319) (lf 7822104113566684741648))) (node (node (node (lf 112161730035853) (lf 6863008536317934354460) (lf 112161730035853) (lf 112161730035853)) (node (lf 7583703085) (lf 5682236760618164142088) (lf 7583703085) (lf 7583703085)) (node (lf 7852499029) (lf 115462277578826) (lf 7852499029) (lf 7852499029)) (lf 139105067180253)) (node (node (lf 13745439023113) (lf 7527172394363048755240) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610971) (lf 9076563773175485513740) (lf 138001528610971) (lf 138001528610971)) (lf 8191345281055680184474) (lf 3178789)) (node (node (lf 8191210140627843072142) (lf 10805673996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5704884297) (lf 8560054943508725055508) (lf 5704884297) (lf 5704884297)) (lf 16040911047) (lf 3408225)) (node (node (lf 102816082665643) (lf 891803996489564198) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464460) (lf 108862657576996) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1085498367919390896) (lf 7379454313390888255504)))) (node (node (node (node (lf 106501) (lf 6420178589958019465240) (lf 106501) (lf 106501)) (node (lf 130303739125901) (lf 13557309514) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 115459861659686) (lf 113813078204559) (lf 113813078204559)) (lf 66528440148023)) (node (node (lf 26939175837705) (lf 6862945487022662680606) (lf 26939175837705) (lf 26939175837705)) (node (lf 846777897163456660) (lf 93467615510536) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8191327264458147414166) (lf 135255768875116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227907)) (node (node (lf 1270064576834289691) (lf 8043618185729653817398) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107373) (lf 8559955861018387841038) (lf 12685107373) (lf 12685107373)) (lf 6376087639) (lf 3506477)) (node (node (lf 125355869667493) (lf 88520216444942) (lf 125355869667493) (lf 125355869667493)) (node (lf 5973286983) (lf 90170020102166) (lf 5973286983) (lf 5973286983)) (lf 9150634525732254580904) (lf 3408241))) (node (node (node (lf 13745036271621) (lf 6420178592157042720796) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049810471) (lf 945864784204152902) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 111062083518506) (lf 7583965201) (lf 7583965201)) (lf 66528440295481)) (node (node (lf 1220629) (lf 8043600158137004769310) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 137448081276936) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 9076870056433054236754) (lf 16711885001) (lf 16711885001)) (lf 3293453)) (node (node (lf 86322065875085) (lf 111061479989322) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 111060204470286) (lf 12819325087) (lf 12819325087)) (lf 778321) (lf 3178821)) (node (node (lf 31338833174565) (lf 747686058896179222) (lf 31338833174565) (lf 31338833174565)) (node (lf 181424653697099) (lf 90170288537626) (lf 181424653697099) (lf 181424653697099)) (lf 130307497500845) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 6862963500321660567580) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746023) (lf 5460866824533992112136) (lf 131404458746023) (lf 131404458746023)) (node (lf 1522266157846528083) (lf 9076861027243566923818) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16846119099)) (node (node (lf 47830836387863) (lf 8855364983772758523934) (lf 47830836387863) (lf 47830836387863)) (node (lf 9150418326558640242840) (lf 6124985642184786214924) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 121510733439131) (lf 3473689)) (node (node (lf 34636696870927) (lf 1044923633363648520) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 7748308132271480815636) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 999920078052524192) (lf 3457357)) (node (node (lf 128104447385737) (lf 1044923634571608090) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315496973) (lf 137449289236506) (lf 7315496973) (lf 7315496973)) (lf 16040911023) (lf 7600761199080276983824))) (node (node (node (lf 43432789811215) (lf 7600896313666168111132) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702697) (lf 7748272096877392019464) (lf 11879702697) (lf 11879702697)) (node (lf 120960776315090) (lf 13556940874) (lf 120960776315090) (lf 120960776315090)) (lf 16846348527)) (node (node (lf 84628054252200188107194376) (lf 8855337967672552390696) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004373065261210) (lf 127552744914956) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8389369947) (lf 3162407)) (node (node (lf 270361) (lf 1071945231396356108) (lf 270361) (lf 270361)) (node (lf 178125984563204) (lf 111060607123476) (lf 178125984563204) (lf 178125984563204)) (lf 15503777959) (lf 3514795)) (node (node (lf 12483674283) (lf 1107976778603741222) (lf 12483674283) (lf 12483674283)) (node (lf 52232104534087) (lf 129753378816036) (lf 52232104534087) (lf 52232104534087)) (lf 1007733) (lf 7527055287578597376016)))) (node (node (node (node (lf 1171593) (lf 7822131139562495524888) (lf 1171593) (lf 1171593)) (node (lf 103915460010125) (lf 14093918290) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491847) (lf 11141021734) (lf 131406606491847) (lf 131406606491847)) (lf 16712130743)) (node (node (lf 82209907429036952849072136) (lf 7527046288075924013086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366241058964) (lf 8560054936911655288840) (lf 103366241058964) (lf 103366241058964)) (node (lf 9076798001593970114710) (lf 137454926381166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 981886983952629915) (lf 8043699252721969889338) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 84671925010446) (lf 12685058205) (lf 12685058205)) (lf 6375989279) (lf 3359031)) (node (node (lf 1324087980348211239) (lf 725164212334313492) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7047159881) (lf 108861718052886) (lf 7047159881) (lf 7047159881)) (lf 68727060930637) (lf 3506545))) (node (node (node (lf 40134926082057) (lf 7379409283991684235292) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 945866983227408458) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 130853293113386) (lf 14027448465) (lf 14027448465)) (lf 136905775456473)) (node (node (lf 46732801155093) (lf 7822257243650597011486) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 8781559980984648679432) (lf 8120639529) (lf 8120639529)) (lf 1794139) (lf 3293455)) (node (node (lf 103914386137229) (lf 725160912994074632) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 130851414065166) (lf 1564855) (lf 1564855)) (lf 1056849) (lf 3342661)) (node (node (lf 57727649128485) (lf 1044923634303172630) (lf 57727649128485) (lf 57727649128485)) (node (lf 119860593524939) (lf 93468823470106) (lf 119860593524939) (lf 119860593524939)) (lf 1080994217999302828) (lf 3441021))) (node (node (node (lf 9887797121270329483268) (lf 9297933718055750565916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 7305541231908302716936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14363033811) (lf 111063962566726) (lf 14363033811) (lf 14363033811)) (lf 68727732084829)) (node (node (lf 1252047977422454807) (lf 8855419026968287068190) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624193450011) (lf 84671790792716) (lf 67624193450011) (lf 67624193450011)) (lf 122610245066907) (lf 3277083)) (node (node (lf 87421577519247) (lf 1125988426656464904) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564833) (lf 90169885884436) (lf 1564833) (lf 1564833)) (lf 15638241445) (lf 3457359)) (node (node (lf 8560081976655523119240) (lf 11007172644) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629963) (lf 91270471270436) (lf 130306960629963) (lf 130306960629963)) (lf 62129856946281) (lf 6346391609265000529936))) (node (node (node (lf 1216014783430770703) (lf 8855274910680699322396) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686289) (lf 7748299118475156291592) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 129756465823826) (lf 65426781003847) (lf 65426781003847)) (lf 16846282943)) (node (node (lf 119307280490633) (lf 8043618180232095678508) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 135249326424076) (lf 1548349) (lf 1548349)) (lf 6241755165) (lf 3326247)) (node (node (lf 1319065) (lf 738678859104550926) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 130851816718356) (lf 47834058006599) (lf 47834058006599)) (lf 66527500509225) (lf 3309929)) (node (node (lf 59926403964965) (lf 909820594022334506) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556239) (lf 137449960325156) (lf 61028197556239) (lf 61028197556239)) (lf 1007699) (lf 7379535378184181071888)))) (node (node (node (node (lf 1237135) (lf 7379517368183718068248) (lf 1237135) (lf 1237135)) (node (lf 6936768500368374268044) (lf 15973228654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 8560199068592405823526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16577781943)) (node (node (lf 114908697059469) (lf 7600842271570151194654) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 108860778528776) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 1062958371496099910) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 15944730714125) (lf 9150566947541339553850) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 7748371179367729233934) (lf 16980091037) (lf 16980091037)) (lf 14967070879) (lf 3350935)) (node (node (lf 100617059377319) (lf 10805739540) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 129752439291926) (lf 128107668906183) (lf 128107668906183)) (lf 1639378441399271468) (lf 3375481))) (node (node (node (lf 10268844169) (lf 7895918118056491204636) (lf 10268844169) (lf 10268844169)) (node (lf 131403519221931) (lf 111061479882826) (lf 131403519221931) (lf 131403519221931)) (node (lf 16174948553) (lf 891806192492920874) (lf 16174948553) (lf 16174948553)) (lf 136905708208312)) (node (node (lf 117110136348821) (lf 9150422816960100646942) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 945830696323792904) (lf 12416639129) (lf 12416639129)) (lf 52232909840411) (lf 3522833)) (node (node (lf 6936696433977169445004) (lf 747686057956655112) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516157) (lf 891790799330131982) (lf 516157) (lf 516157)) (lf 1827025) (lf 3293511)) (node (node (lf 97318121824421) (lf 1107974029086474262) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 108861986488346) (lf 1679437) (lf 1679437)) (lf 62129856700463) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 7600842270470639566876) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719401) (lf 8781280757807751200776) (lf 3288719401) (lf 3288719401)) (node (lf 6241820755) (lf 130855172161606) (lf 6241820755) (lf 6241820755)) (lf 68727329366077)) (node (node (lf 12282224791) (lf 7600842277067709333544) (lf 12282224791) (lf 12282224791)) (node (lf 138001394393259) (lf 91268860657676) (lf 138001394393259) (lf 138001394393259)) (lf 120410684874907) (lf 3473693)) (node (node (lf 122606218076303) (lf 725164211797442572) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515697) (lf 8560036929110215540756) (lf 1515697) (lf 1515697)) (lf 16577798375) (lf 3539287)) (node (node (lf 1400875) (lf 90170758955044) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 93469494558756) (lf 130306960629901) (lf 130306960629901)) (lf 132507192107241) (lf 7526983229984559317008))) (node (node (node (lf 96217938927759) (lf 8043681221830785957916) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 7748326140072920563720) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 137453047332946) (lf 119311441748167) (lf 119311441748167)) (lf 137455464071358)) (node (node (lf 1269787) (lf 7600959373956556062766) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1071933684913651724) (lf 8389107771) (lf 8389107771)) (lf 16980353243) (lf 3522857)) (node (node (lf 1315075283132653572) (lf 10805690382) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 179226167328839) (lf 8560199058696801173524) (lf 179226167328839) (lf 179226167328839)) (lf 128108608430249) (lf 3244397)) (node (node (lf 97318390292645) (lf 1071950180607967274) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 8707773020082839044132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389566549) (lf 7896107262643771342864))))))
set_option maxRecDepth 524288 in
private def p26308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c404946318d0e18c204cc171013102560b880948bbb1a242ee40ef82de03ba075c16f01d503a60b780e881db05bc07646618d0a1982332c6850cc9198e34286628bb31a242ec47118e5a1c4238fc76f0e851b963b786e48d2f1c7c34b46c98e3e1b22358c71f0d611aa638f86a88db31d8c36c46af8ec61aba353c7630d4d1d5e3ca87568e9f1e543a747138f2a1c4a386c7950e191d763d2875c8daf1e2436b46c38f121b0a3b8c79d0efd1ab63ce86ac8ed71ebc3ba46a58f5e1a923b4c7ad0ee517e63cd85f88a731dc429c47678ed614e23b2c7690a711ca63b385388e4f1d9429c434f8e520d3a345c727069d000634580008d2f1a5c000468d8d1a000204bc171012d05560b58154815305e40544d5382e235ca69fc6891aa534f62548d3c90af0b0c42b458188721602699c2c31a6502b60bc80ac814f05e405340a582f20292055c1790155050e0ba8142828305d40a0413f82ea04fa0a2c1750289059e0b9816682c705cc0b140fb82ee03ea0b0c17302c105960b9816484ff05e413f46f98f4a1be2395c34f0a7234fc3954721869e0b6c38c8720884b1c841a7441f869e1cb4395409b8136019212ec4250a7e107a12bc25706aa09726d5c149113d1ba665d86e89b53083c0f646918d2200026d3c2e903dd36966ac837a9b4700541b846b78ec61ada6d0c3910e721cbc1b548d1803a076a402c8d100da20126cfc0e1023536760da819a9b37137c1de4d99802a0dca6cbc37f1b2b32ec3814d938f0e1cf26c6cd8d0e791e1e3ce87869b231bc4398469380021a4c37a4d8f801a05fa6c6c79d0f0e170a6c5c4791b0d362626f845a9b0f0dfc39dc0010e761ebc34647858f5e1e126c2ccf3033934161c8836e900334140f147ef8fde200403987de9b0701bc03888a28ff722743fd4cdd82921ad603b800119ba1ad205ac16d016a0ad40774d81806609940258d6a815309dc05444438b820ebc1d3c74b0f1509fe221827f01550e961d28549074d35fe21c84fd0a9d176e34485da9afb098c2ec414782ea051a6bdc30b0cc5358e29c8d6302a935e60b8804d09ee04b26bbc16d060e012c0964d7585122db235dc2b9094214e435d80ea8def1bdc0cd404380860ea23c9c79306e10ade15b81bc8d7b1dbc35e4d7384d610bc04a46e18ede1b82685cd0b0bb935c616c81e29a9b0c2c27c86611a9a18c26b7c5571adb157c2a94d6582de13e40598d648df71e5437d46db82de1b6a366c7a50d991c96392834e9ad705bc07780990f7f1b343d286b88e2f1efc38b46d18ede1b426b4c5590b69359e01082549acb0c2c0964d518c0e35426b1c6e30ec9358629c86bb8d9a1e943b4469d8d3a1aea371c7bf0dc5332e66583ae8db703bc36d812c8d7f0bbc0f746a18d421afa6afc1dd003607523dac36f0f2735240bf46db8db61ed436545938d3a1e4a2c8c5930aa2164237fc6a10dfd35760e7818e9ab70df46acc3711aaf1cbc39c4d55815e11ca6a9c26b085e17726a8c3050cc9353e18584f90c6a19946a6c7a10f671ed43d94d4b802a0dcc39b86ed0305352637587358ec61cd2369c6a10da533c637786a38f5a1a8a37bc6f719e20df265ec2891979351e2c2864290af09d40c281d286130c2417f82fb10ad0c26427830910f534f621c83a28f4734f409645ab8b56154a199c3330f4535162ab81909a8701c4037880e8b03140c1f1457f8afe16042a94815902a01b440e47238e460d3a6a0c5d70b81230e10b8192913b230c038806f1139230e461806d11fd1a7e37082db0d3e1c7269fc6a10ee11e8e0cf82a68d371a6c3d14d3d8a721b6c3da87668e171ed4385476d8d3e1db429c4385870a00aa3a8c76f0ea11b163d786c48dab1e7436a4d3b86a20a4a69cc56f0aa534de17281ee8b1316243214d3592c20d92699c1851a5934c62b185529a5f15542a94d2d862a0a42695c55907c1266e4cd836493c7278c1b24d29851607040c84d25818234940634d278ca214243364d25895a347a691c99d06c9334e1d78cd303c534862b4855281fb05dc25880fc9a3f05dc07e46b38d661ebc3a34d1d80ee346e689873c9a331bc43a34d178ace154a68ac5650aa5344e3ce86b49a231d1c1d747198f7e1c622cdcd0d0b35343e3da86da9a1b1a242ed8d0b869e1e4c3ca87268ec314e43b087bf0ec9342610380608eb71efc3ad47558f7e1d52683c7010ef71eb43bd4d0599a60ec2681c22d19b61c0c0f04d018aca1892363c7890d8d33fe676837a8e7f1d8c39f4cfd99be0eca347c68f000133ee0cc81810e131b9c37746998d321c2267cc7070d2b0004349c6950d2533de1d98cd303c9332e665837a99eb1a6437b4cf38dee0dfc678c6990e8133be3d786b299db1cfc3b186f48e931e743a446ed8d321bb2675c18319d31b9c3804cc1800233040c146c18f5a1b02673c22f03c1339611b819c99c70e441bd40bb823e002c05d46e78f5a1b9a355c7ad0d5533861d88cdf80021d2466ec79d0d1d336e378819899b300540bf4cd78e960eca66accc706dd334e383874b8ec61d2a668c3c30761333e1d98ccd86fe332e65d874699930ec41b98cc78e8a1cbe3d6872e998b0a7c0cd4cc38002330637387ad0d1532fe1e18372997b00440c14cbb8f5e1cea382c79d0e09122e245845a9973067465bc7030de31ebc3784cb587e20dfa659c22f03c9) (q (ReplayFast.packedGroup 6 0x3c6e2aa8e0e9e330fcc6c34f1786be0d6415d8191031615641114ce387f6338a3dfc26b085e176a24bc2b9094203b43df80968927125c29e84929e2b01b419481549e270af4137819f03b5086629581668427086410983649e23084410b83649e1f0f0c2214f0d8e6a1dda785c5630b193c262b685529e0f10541dc4f05888202aa781c4370a36108a780c3db0436019277fc20703d93be677c8efd9dfa0fdc1fd8c569dfb31b41f98c5e9deb07fc77a4efb83da07bc10281ff04860d9277ccb37165a0fc45974ef78386155c16381909deb08142b181c30aae079c0d4832b03220aec1b243e78aae0f9a779c2071de51df63c2877c9de707ac0f68e8f1dc13bc6103820907d13bbe28e864f0cfd3bb619d833103dd3bae1e2836e9dc3081c7268ed91dc2064a71bce370cc13ba611381ea9dc707b40f5818f03263b7c1868ee29dc30c347704ee785d20462772c1ed03d63b8e1968ee184de0d920a3c50b028d3b7e0c982c3031d3b760e581909db70e641b74ed9840e393416181929daf022c01d4ed5887e17a2769c39318b53a661468e989da3063c18a819087cf070c0c743e587ce15141f24ecf8a4e1a02766c6a90e6d3b2e1c9836e9d93039c01e45218a42116a763c39106e13b1626e845a9d8707bc18781ea9d830fdc1d94ebf848e369a160c2c10c853af616f81ec9d77083c032427583de09d40f54eb98a4a059a75bc3f70d670ecc35980769d6b089c03b427584ea0c3c1b24eb388d20dc2758c1c30ac6163a757c11f126d3ab623183729d5705e40ba80629d530bb40894ddf836206646ef86ee9d4f05cc0ba85f7138e27cc515843585d2044a139c4350b9609cc2f44ea58aa216ec2da843b0bd13a8e29281608d931b243a04ea18946058e290854e82230cbc28f811102c5183e3788cbb06fa183c0cd4793802a1e4a74fc31b028518661608def0c861864697461b8c3637ba74ec5991d3916261658588825713e43d98d0f0e16198c09582d903f90ace15986070c613a7613385d89d37148c19b86210cfd3a6609b80c0902b07e46fb881503c13a5e25986429d2b155c0c64e9389ba0eea748c2471c713a3e0f5832d03d93a362ae85df0ba53a2e2a285430a760084014848f1d123a1c280850708b13a2627e850308b13a1e033806304ee02aa09cc54302723a1623682f5818e030c1628d1e85e7177c2db429785e60d4417a4295852e0d6414a4203840607aa741cdbb06e136566ca837a9d030efc1f583b89cff39ac46d4e7d820621ea73dc6e702fd035636380d491eb22044658101122d2266270811490a323d44288101112d22564168899020a225273cc06f00da372a73bc2e903d939d627c812c8def11ec14f86f69ce70e2c1bd4e7187860eba737cd431cdb001c6614e6b9242040444644c7898e0b6467b4e6983f2372a733c1f707861ed2724c0111c91399600a836e9cc71a6c3b24e61802a0e2c1b84e5f88c20dc272ec12f00cd396e09780c69cb31dc42ce4e5789be0eea72ac14903ca374c03b4e53917222ac06888109ca3197c3954e4f87e6332a726c207031d392e0d981989c930a240c04e4786de1cbc38047b5802a1ed2722ccf50ef1390e1748da89b97372c1d74e41829201da71fc1ab19b138f60d9819a9c7708dc0cc4e39841e07aa71bc7b30e51335e66b87069c6b0fc46654e33802a0e443da4e3187b60ee2717c39106de38b66ab837a9c5715642a941418282051418b80c49c5313ec274416582c6007c0b24e278952128c1c44e2589c21162711c73b06f538861c5858c9c3f0fc41d749b7936e0d9270ec7b30e45386e1e183730762386622e84b708b1385e67c81e29c2b1ab43474e1388ea384622e84569c1f15742a94e0d88ba114a705c4e108b536ce0f88db29c131a4436b810a92d725ac1b249cd939a0d92703c6290af5381667c81e09c0710ec2f54e0180021cbc65f4dff84f2179a3b0c39314d513263b084c89bfb1d241d84dfb8586076a054c43d015137e60098469197d37de0fc80569b97372c3a64a8380122a0a6fac3731be7117422c4df189d60dca6f7c2c10c7d2d5e0098b569bdb041c03b4deb88ba37a66dd83729bcf11b422c4de5896e378e23a845a9bc3194433683510d05377e3738d429bbb027403047a5825e1e7408a80c3018e0b8417381730f49376e6dd836e9bb300143484dd78bae15e26eac11502ea04cc2a74dd38d6e1c1a6e8c38b06d5373e35887369b9b0a7c0ce4dcb8d3207826e4c2b90e55350e0d88d429b8f08cc0f04dc5800e1a526e1c6e5069d370625b83b29b7f08b40ce4cb9997207826decce903c136ee39780009b73002c34a4db7845a07826dac39506f936ce0d5818e999b0fcc66683ae9b63001434b4dad85c236b26d7c43d015536b617383649b0312cc0624d7d851a064a6bdc2d103c51e863d087b30cc135ce19a81669aa30f0c004836e9a9f022c02b4d4d83ee06e46a1c00702fd205635787068f5f089c2ea85d28f5b022c001868f0d5a015a3d2c2c506c91e8e3468cbb06f91e7609781188f370fcc1bf47958bb21e262c987668eff05b43d14775885a36023b9c6851a991aee0b786ba8edf1a146a74333857a0cca24ecd43102902d624e80b48ec71a246be47438d0a35ea396c6871aa118d634386348c671a1c319412b82da04aa094c16d025104b60b6812c8127) (ReplayFast.packedGroup 6 0x1b3c0bd86fb056d11f615a826900620d3c23e86bd09811d760bc81730fca05a42a683630bce171c32c88cd010e228c2148d830646249c7b544bd82e60a840808819097a0ab415c88af11b2185e2a586171bdd12f6150810102e6024425e8321115e1c5c46d875d05a715041ab82d28ebb05cc305861711b217ec3b9475b8a820d5c32e471786ba151c336465d8ca21a0232cc54d06c6196225ec2a1020205e40b987e50a9a0d8c25e826104d6228c46b86598b92179a25ec2a1020212f40bc81730fca0bf440c854b02d21c941a786cd0d7a192446386590b12236232cc2a1020205cc40c81790fca05a425e82fd0e4a1b341a786bd0c92231c32988d7083e1ef41ae85470cda0a8417e8101012205cc0ba8f7111b61d0c33086070b3222a469988948ca715341b185870bd51926019842d098b03bc260c11f013112f60b986890d0e235c7b688d8854305d41ae8547054219b4446447d806209a479480ee884b00b41d442a182e605d4420832510320bfc150888b0572128421286530ca110962a083570cfe1a140ba81790fa605a42a6860b084a15c431987ab083e0994130826b10aa218444485c91bfd1096305809114961a140ba81790fa605a42a683630bd6291c444826b0aea166420f884d10aa1eac1598d3310c90a86329854106ae0a84169c6510cfd0a8617f868502e605d4420832502f21f4c40c809102d215341b181770c16185c30a886901c6033415689c10cde179c444826b084a1c5c15040918a8205cc0ba835d0a8e0d5c0bb86450cd619fc16986170c2a038c04884c1103211f40808e6b110e12f4434447d82e605dc071854706ba191433588db115e2354068847c898305cc0bb80e30a8e0d74322866b1176248448d890f097b034c23ec9b90caa26f2048c6450a820d5c33f860b0d02151c1ae866b02e605a40bb84bd098a13041a2865714921a1404881030cb6394c45c849b0eca1d7423e40918d0a05cc0bb80e302f205a40ba88350f9a219c43980cd055a0c9c24d847d13721d7c3ad865d0da61094393809101d90d160b981750c910b4e2a3835d0c8a19ac0b9817505a60d14324c107020a192442343458c8a15041ab867f0c161a040bc81751cfa0d1432c865b02061f34217842910ee171c43746598cae128415c854706ba19143358a490d0a130425e817902d205d42a683631cc61db42b887a90bd618c432c872b1016040c3e6826b10ed202e0bc81730fb609ac45e43458a8e0d74322866b1492195c2a083570d0216f433f860b10160d1273ec17302ea22fc0818878949305cc0ba8e7c901705e40ba865b02060ca43e6885b085e172443b465b82f205cc3ed842f085222f42e388b48caf05cc0ba81771016040c408434586860d041a284c1097a05cc0b481750a9a0d8c2508e630eda15c43d487970bd618c432a85d9117a040c43b42d38c8a15041ab86810b7a19fc305854706ba19ac0bc817302d215341b181770cae17ac42c82d311761fe44908823123e2474342830b05721284135842f0cb61a84369841f029e052c3d3cd53023e03aa169c17902e605a416982d71032040446c88db0fca1e9c46b485982f205a40ba817710ea223444587d3101a222416982d70f4f1a1415c84a104d610bc20f865b8f561e6431886550bb1195e322854106ae19fc30586810a8e0d74335817302ea15c47b782d305ae195c32d879f9116040446c465b9032182c0bc816902ea1a1c15c84a10c661e7c3d387ab0e2e164c20f865b1cc6292408085170a2a05343e98883110e0a8413085d10c422162524c5bd02f205cc3f287bf04c2235c2e488a28cb716f40bc81730cb604043f287bf0852235c2e388cc8cb716f40bc81750fa61efc21488890b8e220a32bc54706ba1914335817302ea3dc444686570cb629227b8c10109f2236a40cc17302ea05dc40c81011019398e34382b90942398c3194f6f8b7a05e40b9816902ea05dc45d87f9124221d4411891f0d0a13e415c84a10c661e9c3d485930f7e24742e389190a2e10a43b64f6d8a9a0d8c2c285ea9ed7025c34e868a9b8703341568dc302a939f673e88c08173004c05c83729ed30cec2e7825b1ecf15b43414f6584da08927b1c5011d3d3d860fa817e9ebf08cc2e04f5d8a0205127adc2c70c8502b613b80ac9eb312b42374f57849a07ba7aaccef00e91ace1fb82370d6535666ac83789ea70eec21883bc9d970024765452b88ba031a124c52b0cfd08f6124823d06c93d462ac8ee29d4310c4744845b1d4211627a7c1c30b193d362a6854707c23aaa7a5c1fb1b1d3d262f889709e8f17c44c74f4587220e644b4801d1265359e0bc817306c60d5c6b380869e8717c45114f418a9a151c2a9855507d13cfe39f837a9e7b05e40b9824d082a021a4bac98709be25d279dc01d0a9605e42a681770742357c02247098e1205fa79cc3931e6f06c43da4f358c8e167a799c17902ea0182754c8991d513cc62448456927324e40d889ac9e5f28142f78a009e5b27d41c989409e5705e40b98175010e0ed40314d5f86c20d8c6af4f298d9a1c92793c30b0cc13c962fb89aa9e471a8c0004f218a9615042b6856f092902de39786e706e202dc0c04f0d82f205dc0d58031008a24ca3f9c17902ee238440f80310fe525261cc8391129118a61cc862906e23c342bd4f1f8436064a78ec3930ded))) (q (q (ReplayFast.packedGroup 6 0x5cc1ae854700860bfc15bc66d108d010e0c382a1020e04140b981750a2220ec2e8882f064616f40bb88090a1e20fc30a8845057205e43e48197108610bc135854b02d2153468685710ae615d441b882b0702010a0cbc2a1030e0414083817302ea15341b185e7032e14442e3883a832f0a840c38107020a0b4c0cb817302ea15341b185e70e2e211c17f84ef0d0a05e43e48177101202442a5836102d21db429c87bb0dfa1b4c33082b7106e00cc25e88451eda18fc022866f12ad12f60b9817702ea20242a58547057218140778d5510790ade169817302ea15341b185eb0e2e211c2b881790f9205dc404836106ba18b4329884510560ae4303803104d20adc41880ef02f602bc14c42d382e605dc0ba8809093e128441b862d1089065e0c381730542041c082817502f21f2421486e31075061e0bc8173032e1f6c0c3842f085222f437188b4830f0a8432b862b1cfa128415c82d302e605d40cb883509e215040b4835d0a8e0d5c0c3876d0f5212f4341860b0c6219b42fd8a48897b0b4c15086570c5639f4250817302ea065c41a84f102d2061c29c86a102f21f6c39288b5097a196444d826100e21c5404a44bd82e6065c16982a10cae18ac73e84a102ea20d42788169030e14e436986a1057205e43ed854b0a9a12f2392c2d30542195c3158e7d094205cc0ba8197106a13c40b481870a721b4c35082b902f21f6c2a5854d0dc612f640584bd0c9222c426286fb805a0eaa262c6d30d4213120c3c2a10c5639f40b98175032e02441ae854706c6144445a86e3117a1c943ae85d10b9a1bec3358a4b148e29242cc81ef0aea22542a9888f030e0882394c17307021034458857314711c960cb81730542144445a86e30a820d742a38357097a1be637c8680897b15c40cb880b02e622f415086570c5639f425082b902ea20d427881790fb602442de87170f7e29243cb878f06161af437087b30e4a1d0c30385970b32229445984bd11291b8e2a683630b8e179a315c2d302e6065c15086e30ebe18ac287872885a705cc0cb835d0a8e1a14169475f82e6065c150865709361ca630a88b88e2b05cc0bc87db02ea20d42a68547008e01341f488b28c5b15341b1862c8dc705cc0bc87db0a9a0d8c217842d117a22c4316c5830bd518ae150817302ea065c41a84f102f21f6c32b81690a9a0d8c3b687290a721eec68786a10da618ac45e85eb1eda160c44788b104d20ad4324462b854205cc0ba8197106a13c40bc87db0cae02441ae854d0a8e09ac3368a490e86165c2cc88b3112a12f44528d65008e0fa225ec17302ea20d418581790fb60d841ae84bd008e39d404c80af00620a640c2888e897b15342a383e885a719b44604197832e05e40ba82a102061f3428980910a960d840b981690a9a0d8c16988770bce19642e3871710b621bc04384bd1492098403684291316264c342866f132218fc4c78e7d0c5618b472842d3832e05d415081030cae02442a5836102e605dc169875d0dc639f430b861510ce038c06689c10cde18fa371c5bd02f205d408187cd10b601b4217826b0d12144c32b8169094212f43b687270a721c543cb86e30d4208e42ed8f15012e15d4066819b005e1a4a3aec54106ae1d72169c197054215041ab82d30ebb1a0437dc35d0a8e1be6336865085a705e40ba81030f9a10bc34485130cae05a42de85d110de01bc25e82d31cfa185c30a886710e6033424d8d6285a7128416944bd82ea0d742a384ef0cda21ea169c17902ea1f34217826b0d12152c0b4854d0eda1c9c29c87970eaa1a842ed8401012e15c42b98375005a0ea4435419782f205d415081030f9a195c0488343029e052c194832710b6219c32c861710ee39f42178497006200bc34a88490dea1c5c0cf81970eb627c433782d2854305cc15088bb0df6247425e83290cb223f225ec175054221d40b988bb0df6247438b8e6b061613e40bb8823097a247c25082b90df215341b185e702f21fe40b988bb02d219642e388fd1232098428b84290e551c963d086348df705dc1508823097a247c37c817510ea05e43fc8173117605a41ae85470d761d720a9c153085e09ac395834f0246049c35e86d11aa60524075415384d6054a35dc26b09420ae418586bb02a7054c0a8814d069e1af436887a68d770c2c27c842f04d6128415c872b0a72053c0a586a11aa6047c35d44bd8df20a840bb8823097a0ab43b946f9854205cc45d817506ba151c342875c897b0a84432875f097a05dc411817510ea05e43fc8173117602442a5836102d20d742a38363069e1c8c39286bd0d9e1ecc37c89150df62394018866d0c8639ac2b8858309f21d0c0de891d02f610bc2cc809911ee011c11246fb854221943af84bd0df521960b988bb064e1dce30b890e8ebf05d4150887502e622ec1ae854706161d763368e6a8df705dc411817510ea05e43fc854b02d20d3c367858912291b3e36886bd093e192225ec1790ff209a413588e51eda2472150c17310320a8408084bd0936128446a88d90c2b152c1b086150c7d13060b983210c2e22ba25ec173054204040bc87e505fa20641b0816906ba12f4449803104d20ad43ae88d70d1210bc23e8321115e185c46c8575098235ac04c80af01661ae445486f9056e05ec14c44c1856a09a4018817302ea0d741b180470096047c44a80ef044a) (ReplayFast.packedGroup 6 0x165416b812d1ee21be43a187bb0d9e231c3dc85930646228c19088af005a00c44498f130ae2161c69f86fa825b045c07588190202049c095812109821b8c250817302ea0c8c4518321115e0b540bc87e505fa010c2ca854102d2153409686fb085e054c44a85b10b5a232c02684f707fa1e5c35e87510eda02541e883f500d60eb446685d108410ff60bc81730fca10bc2a083570c560e0e2de86830c3e154a0a9c42f009607f4387870b0d7a1e3c04c85dd005a00c42b88f13112504b62a0854d06c60d5c2d085c90bd235b4341412b82f205cc08b80eb02021f9402181750d121a1437d88db0b4a169c4658069009a2492093c17902e6045c07581010fca010c2a0817506ae0994130826b112a228c37d85a7024b172432e412182e6045c07581011032048424d84a111aa1854371412182e6045c07581011032048415682b9115e048e30b86e2824305e40b9811701d604043f282fd1032010c2ca854b02d205d42a6868b0e460d3c3a785930da21b3c463812508fa0484093872b1ee213dc09188f501de169401686fb075615c438c4127822e03ac08081731126231c0bc87e5008616542a68363024e176437d85870bd2171c2e48d831199049e296806b02e6045c075810102f21f9402185950a8215341ab85bd07fa23342108423075a0e0c34086510b56232c02683d0824305a407582fd0e46049420f87bd0d16164c34e817902e6045c08087e5008616542a0817506ae048404a852d0096013444a88f50b6216a437c86fb0cc618ac32285bd0d0104960bc8173022e03ac08087e505fa010c2ca8175085610bc47a86fb0b4a16a437c8895009604aa090c68b0e561a74093809481d705dc411812d0dc612843438125024205e43fc81731176045c0b480eb123a09ac2178153029e052c1948327092e23f4335802d006200cc47289150afe3c4a075c1731176010c2a0854d06c60d5c075832911fa17242f483478d060c1e2af8d2e81d705dc411812d0dc61284343812501d604840bc87f9008616540b481750a9a0d8c1a385710bd214c420f83070f7a23dc025897100d2169437c84f90cc914c60bc87f904c2172447e43478d0e16543b7863512421eac2d3841f04ca23da096c12501d604840bc87f902ee208c02185950a960d840b488651262190c2b88719123a351c2c188e5008a00c44a9412582ee208c15c83030dc503ae0bb88230086152c07582ad057219ac30c86e281d70d740bb882306c203ac05780b3068d03ae0bc87f9024a23dc132812102ee208c0b480eb0a6a14c42508d770dc61b84432834e81d705e43fc812511ee012c13281771046152c2a68775122a03ac2998d6b005a00c4472857f075503ae0bc87f902ee208c09288f70eea24540258265024205cc45d81170a9605a46bb86db0dba1b8401886cd11ca03ac2c4814b0dc61a1c1a74125824205e43fc8177104605cc45d81170086152c1b0835d024a1be434284f9060e0d2c134826b11ca24746a385a90dc6245c30384a1085601344858185053202bc096877f0dba053436680ea860f049437c84f902f21fe40b988bb008616542a0854d060e24742d489170856013435d869d0e9e02541e8806b00da01bc1d688fd1232172c21046bb82f21fe402181250df20c1c48e85a9122e0134090817710460d841ae86df1af2359405783478526242a183c685024205e43fc8177104605cc45d8117008616542a5836102d21aec371864310ca15c469f8799083e0c0e15686170cd5049609081790ff205dc41180430b4e16c448e8917009a13dc09286df025a02bc18180b312150c0e1b0835d052504960bc87f9085e09ac02185950a82153434e874f0b26354c1e885d900d60fdc1d685bd08422462090c11700860d1c1a48307024a0c0c090830b11ee242c49085a7123a1c940bc87f9085e05dc41180430b2a152c04c8d6b0d7a12843cb86e30bba15c47ad472591ee242c0bc87f902ee208c1b08363005a00c401988e5122a06142bf81dc8e3309ac2178d0a8e2f05d40bc87d310ea045c021826504d621542d386fa8e2b10bc3c48d3e8df705cc0ba88890202235a371c1170dc6247a37cc11702e605d473f46c181761b0400046e382e605d43cf466b822e05cc0ba890f1156040c43346598912116a329cf1b0c8518c620a83bc8c5b0d8c1ab82530ad20962315c26b0bb11816135842f0f2917ee2508dc88b330f6c1dd411782e605d408b89c6808705cc0ba81170086271a2cbc71905b50ade66f83ae8567175c6a0877d0b390a860d98e32832f0fcc0c3c22d1b9502461fb82331b95010e3ae85bd008605d41508187020e05e40b981050f92065c421842f0d1205a41ae854705a602443df8797056e1db2048c2a1030e041c08282d30eba010c0ba817902e61f240cb8843085e1a24048854b06c205a41ae85470ae2165c305866f0cd6292c42384ef0b321d9444a869b0c8621142ba82b3105634cc41845978ae205d40b981771012152c1b0835d0a8e190442282b90ae620dc2fd8597056f13bc15b459785a616f40ba817902e61f24217826b0d1205dc404816906ba151c3b287670d9a1a742c980ef01321764005868f0d5a0adc74e859700b117ee2a5854d0df512f63d9866285a705d40b981771012126c250883f0c2a2112021c54106ba151c1ab86f902ea0a840c38105020e)) (q (ReplayFast.packedGroup 6 0xb40ed81dd01d315b4715409382e6045c0468657008e010c2ca854106ae14bc25f85110a1e22d445c8093016a22f407486830c3a38ac6af40e982e605d441a81790fb60ae4250854b0a9a16f4394862b0f2e1e6436784c5084a22c205ac54d06c6171c2f4409382e614bc2ca85710126177445e80958afa34ba049c5710cae0ae4250854106ae1e4434d86330c163c6c3414047811a045c02185950a960d840bc817302ee024c08181050fb6204445f80470b12190c6a388b10ae222f44058d3f0f2e0c0c3674047811a045c049810302e604144478117011a024c082817702e6040c40881790fb600c413488bf008616542a583610c7e190c2af8095016a0264023804d1e8222ca05ac17302f21f6c1b0854b0c8602542b88177102200c413482b50a8e1ae435e86cd0f2e02d42ee88b7117a160c458849f017735540774095885e10b445e85831161024e0468117008616542a5836102f205d404a8643012602ec32b87cd01d203ac217842d10ee160c43540eb82f205d43e68849006209a4075809681d305e40ba87cd109200c413482b502e620d41b0854b0c8615c42ca816906ba01ac0a4806d00de053c42d886f024221dc3448d3f0e321e5c3cc86d10dfe03a40de80af02f60a1414c8862824315042a6836306ae177c12d8029084503ae0bc81750f9a21240188269056a05cc41a851306c2152c321857102d2151c0bb86b90d7a1a8436687970bba21dc2c1804510d6248c24f853901de13ac057847310e102ee1b0854b011a190c2b88117008605e40b9817506ba05dc08387c9101203ac41582b504d200c405d88430b06177c022883712a2254c24f842d02421bf40de81bb02f6054404b86b90d9a03bc0578289053220c20a8c19502e605d41b1835700d608dc12d882e824305d40bc81730f9210b40bb8809093e15042a686bd0e3e025c1cd806b06ea0fec211883a817705cc0bb8175022e0234083880902f21f240188269056a010c2ca81690d1210bc69f87970f321af437f8099037a0034348868f0d861ab4169800d0da20ad43b680ef09da13ac05d817d00b1024e08b808d012a0d842a586430ae2010c2ca80930b1204840bc817302d205d432b87cd106a21dc43585130d1209ac2178d3f093e00cc3cb86bd0eda026427684eb025b003c6f4412186c2152c04686430ae2045c021859502f205cc0b4817502ee041c3e48809108620dc344826b085e34fc24f80330f2e164c35e8099001e1a5c39b80eb0ece13b46f840eb811a05cc0ba850f0c2a20fa04ac17302ea39f408388448127152c1b081750126351c43c4093811a045c2a5836102e605d40838d471089023608b854b06c205e40ba809310ea1f4c04a826904d6213437d808d1a8e1b8a046c0430126025408b817510ea05e43e9826b0df6023413288550b4609a4426826110c20d2c0b9884102ee20341b08357094203ac07680cb019a033c4348887033e0aac311855281d7024c04a87170df205d40bc87d304ca2154021811710ea09ac37d85a9110213d42158349069a05cc420859502d21b2c36687b30eca198c28b80eb1105023e0a481511ac203b2046c17502f21f4c134884d04c22184132885502ee20341b0854d06c600b4019808f011a21fc2c381dd03b617a410d825112b10256021817501260254090806b02e621040bc87d300da21840378883025715042a683630ba23da421085ab077504860bb8175012620340bc87d3024200c4426803310fe00b4021854b06c215341b1857f024f0ea40ed81dd0ade38aa090c54b06c204ac093817502f2024c3e9812102e621040bb880d06c20d5c24b80cb019a0aa4434412b82ea05e404987d30242025c35e8173108205dc406812b0dc6125c06680cf10d21884443412b812a05d4049887502e62104192804302d204ac0a9834f05f621542d6812c82a705d40498875022e010c34486fb0b4204b63098552825705dc0ba8093101a0ab430b8868824f18fc37141238aaa345204ac17502e6024c42081790fa60254441812300da21842e8875a8247024c0ba809511061be409184f3110a05cc08b84f511ea14b443a82ff0d0a0484420832502ee20340bc87d302d2370c43486170dc60ae4345834f0d3a1b9404b8155005a00cc067887f110e0e0469e409582ea024c37c812309e622140b9811709ea23d4296887505fe1a140908841064a05dc40681790fa605a40378dc310d2185c37182b90d161a743ab8097012a00b4019804710fe160469e83ad06ea0ffa091c175012621d437c82ff0d0a04840b98841064a05dc40681790fa605a409380eb110601bc28b8dc30bf6048a075c6450a820d5c08b80930cfe182c34085bd0086152c1b080eb0ca62162093c175012621d417f868502e621041928177101a010c2ca81690cc61ef420f82ad0572048e0918868824305d4049887502e621041928177101a05e43e98117008616542a581690a6e14cc215842f085223d437d88830b52169437c830901d6198c3de841f056a0ab415c884d10d21b8c2c282c081d715041ab80b18c8a171c3404093822e010c2ca817902e603ac40c81010fca049c095812106820b5c19184c10dc6128409686f91ee21d0c3db87b90f7a1b3434e815301de1314076811f016210a466e809282a7045c075810102e605e43f28819024e04ac09083410086) (ReplayFast.packedGroup 6 0xa2458543478aa218942538523091d0d16194846e868708bc725434185b232ca19fc22f164d0cf6136825a865313ec28183ba864b0e7c28e854e86430e441be4309880a0f541dc430389c21e7217dc1f11dd10be626e8e9305af3a841de42d589863382169cb2f07862cd2160c17702ea03244b942b984163af215ac3d90a9d03f668f80fd055b129c1c442998716376a142c201047e07aa134c16f1b850996004862884c71a2438a425182e21c62124cf4512d902de00a80b684330cb477040eb8aba03aa0ecc00d1ec1075e15e8f1683ab000c6a741bd804a3a2a0ddc42f0c55067e27c8f2682fb07641af81d682ab08247a8415383f207820a8c5571d61024e2ac8092811b0cc4046414f8ab23c7a095c33d0491049e19e8218824b0b3474b4121894a186a08bc3311ddd0416307857a81db00241cc837081d7177c2c540bb8722399205ac3fb046e3612058c47b06f9025613682528127086c0c7408f84c6176a046c64f0a3a1a02023cd2f0cd9010e2a083570abe1574341402d8a8205cc0ba83570086165408b808d005a04140838093011e14b429785111076011c42382ff0cc61ee42c9865d02ea05e40b987c90b7a171c3158842808f05cc0ba8117011a00b408381050086024c04785111076143c41f8095097e14bc296804702ee202415c81790f921a1c2ca81690b56154c41c85ad112a01a402783d103da1d4c4b282d5016102562a083570b9a1874341409386ba151c32286690689023e0b98175022e011c046802d020a05dc0838809094205e43e48687008616542a0816906ae024c19f8321064620cc41780b5011e211c33187bb0eda10bc0928842811f010c0238687022e02340168105020e05cc0bb817510121284049833f064220cc191882f016a02ec38882d5068605e43e485950a8205a41ab808f0ece164c04a883901d622542d385ad10860e0c30240eb809e07f204ac08f0b2a05cc0ba85a50b62025442140b582e605d427784ed108e20e405a85cf0b5502d62a083570d06187c2d5409582ea05e40b987c906c60d5c04a85d9105616f40cf81ed04a9024e0b98175022e011c046802d020a05dc0838809057212840bc87c90d0e010c2ca854b0a8205a42a6835701261e6405a889505f6099405d853309de13b442388390b4a210c38c85d90ae215cc2de88370d0616ac2b583a081771ef42ca817302d205d429c8663011e211a05ac17502f205cc3e48169016a14e4215842f107216a442140b582e605d405a4093808e045c046802d020a05cc0bb8175020e202415c81790f921a1c02181690162225404980b589de13b442385b11071024e08b817502e60234016810702d2011c343810502f21f240bb8809057202c444a84a1008616542a0836106c60d5c0498847011e1d9c2c985a70b5a210c13586050e2a025439585bd0ae220ac17c8683106206142a9856d03a902c617d8265083d024e0238117011a00b4082817302ee05d40838809057212840bc87c90d0e010c2ca816905fe198c20f87bb04d609943b68843112a10ac2d48838811f05d40bc81730f9210ac21788390b4a210a016c17902ea023408b809302061f3432b808f006200b4424408f8086045c046808f09de2924049810302ea13ac43881790f9a02c443b80470cae02d4035806d00de216c095886e805b05d40bc87cd006600b42bf886a816b05e40ba87cd085e09ac15c84a10a96151c04b86b90d9a02ea016c17902ea1f342a5854d005a00cc1d5886a811f05e40ba808d022e024c08187cd016221dc217826b0a26011c32b82b909421a1c02185950a960d840b4854d06c6048438a8539109215c42b986a110d6023c0168126811f023c04b40b182f205d404681170126040c3e68513008e195c15c84a10d0e010c2a0816906ae053c0588849016a14e43b686a10da61eec0a8884f04ca03b443685a501d60c24322872b06521a042e4885a82a3053c0bc81750f9a195c15c84a10b2a0d841ae83630b4e29243968863030a0a6405780ef005a00cc0ee858710d503b60bc81750f9a152c2a68265009e0264016803310d6161c1d540eb829e16540ba85a90b4a0c243318a48816b023408b8093020605d4058884902f21f34214842d10de21ac2c380b48163010c08b808d0206053c0bc81750f9a144c023865705721284343854102d20d5c090842910de02c4081817502f21f340b486570a26053c090842b10da169452485a9061200c4134859501d6198c0a587b70d9a03b20a7c17509de13b452485a510d904860188269011e14e4350809681d705e40ba87cd0b2a05a4299842b10da16a42d283091492107c3de8662812705cc049888f02f21f6c023808d022e010c2a0835701d610ac217865b116622f434085a50ca103ae32b817302f21f6c018826902ea20d427882b909421a1c2ca854102d20d5c26287990a72144445a8095117a02d42e38346812b15d469f409382e605e43ed80430a9a0d8c049880b04c2226c04a85c90bd1024e046817302ea20d427881790fb6011c08b86570572128434380430b2a05a404980eb0ae2025438a88bc81d705cc0ba883502f21f6c2a581690a9a0d8c07588bd0bd202d42de865b0b9222d4393853911361d5435086d3098a01c42008649005a0dd41d488b081d716542a0836102d20d8c1ab842f0c0a14e42de84c50d06)))) (q (q (ReplayFast.packedGroup 6 0x15640c7466d8aa216ca2d6c1910b5a19b23b1c01902cd1436286866c8e1b07fc0e3818e84cf00541c88e2283fb099c386859303fa08bc3b148d9845e0662353c6a70e6a00f41b880e511af117406247759b3a06d4678877491ab03040628507028923362b085529197001c0d88cfa9153092c45441638652058a463c50d028923060ff823b03d502de00986a3036202dc01e48bf80c610dc03e8e8685af0b5c1dd41638946058a45ec3c5076122ee19782ec91730bb41978114916f08b41198c24896309b425848b5845a08dc61b42fb8362350c17d8198916707d431446cf881e194a344c12f00cd09a619382688a6b003c3674263802614d20b8c17104c50946344825081d7155407544b182360ce412d42ad89620ab21cfc39f1afd22c60978112915f0b1414848ab89c61e72454c23f06c9229611381ee91470e640dc8ed6912b013c01d4893887e37fa439cd1f0a86051215ec2a7057a1642438c87110e5223e1c88c86911b35046c9837a90e732ec378837b10e60662319c3910c321cfc39a863291170f146f44889853e36fa443c149046e1aea442c4a30c49220e0c8819303823c42431c86315ed21ee2fb887a9103003c34b434b8696166230bccf50c2d21fe66d868c90f717c464d4879886e21de13d80aa90eb177c2c64873835638823bac0130ee921c62ea85c090df1a4c672486d8d2636fa434c84f1a520d92433c4ff0b65043e0a4810e90cb0c5c14948638356024a430c3bf0b6d216e60c85f5181d185e0d9861690ab052442a86908eab05243aa869090b3003c34a48558d8e0362427c2051af9210e11786950dea1c1c421484d962e2f3414f8ce49093004c1cc81b501da3b347644847801e1b6a422c22f108707846d981989083081c0c9483f979e17bc5e5483d990e17b46424837967a17bc59c483586621a0a284c50907d120ce77982071e6520c61948452905731142f68c429047208c2f685f31935208e64e85ef1931206663e85ed18f520462f68cac901b306c2f98c1890173254404c5ed19251fe664a85f3192d1f9663887db8bda31ba3e9cc730bde31ba3e6ccf919651ef63ab8c588f770f0c66447b78bea17c464c47b38be2305a3d5cdb10e6d1ea60d9876e80ef08dc03b47a7861a0a4a3d0c5ed0912323a3cfc22d19b91e6600487908f2f305c3cac5ed18311e461cc8dda8f1317b459d43df8526062a1eec3dd07bd1dfe0fb81e08efb08cc66e477587323b223b9c23303c91dbe3498e3a8edb138c2cc476786aa08823b2c22d1c951d7e27183ba81930474064475d8be230e2372c013079e047c37283728a27160c1b9444387ee110a27bc4f709b21344289475b846638123abc5f118c11d5636b810e89ef0ef427b83ba8ea7189419b8ece8ea307ec3d6474f836a06623a1c4c319a11cee2f88c8c8e5b31ac2aa8c688e5317245f5472787861c9600984691bd11c8e1f98cfc8e3f17c4637471988d2380238bc3f3199d1c5629e81668e230fcc66e470f872214ca384c70f0ab21c22387cca10aae2ffa385c73b0a651c262aa8bfc8dff1d3470f46fd801e0e446ed46fb975e15645e346f983f2078a342c1490d091b966e780588dc732342aa8c848dc300340fa8cc08dbf06cc0ec46dd83661c2472546c185121b0236dc3cf1bd10c6e2f88af4827f04fc188831b03d91b4e2ac84e31cee0ba41dd82051a4d1b2e23186ca8da3118c2308b888bd7118c2308b8684f309e42f546cf879e3412366c4611d8d1b2e2308b6a8d8717bc5be46bb9a3a0dea077cd6101dd1ae61df8dea8d43076c0c5469b8bde2f3a345c3fb046e3372343c01516ad1a1623d80d88cd700540098b548ccb0e4432ec5d7036a15e472281988cb731ec2f78c7e8caf0fec1198e548ca7138c1de45d987261762326c0091bb519261df8dda8c6b0e443a087370c670dec74080ba8c5707dc314c6950e0e36da313c3fb1b0d188e0fb8db68c3f189c2bd461d882a3d5c30dc64f077918660d986eb0dea185e0bf82fb1c9518567408d868c27072c307c28b0315181e2f88c848c0b17c45d145fb8be22de22eec5f11795176e2f88aaa8bb338b476545cf8bde2fda2e6c5ef155d172e1cc81b90f6917262f88bf28b572cc42d3c5f1167116962f88bfa8b4700141c98eb28a6b0e4c23185348b430e4c1bd458988d232a22c2c5f11571160e72c87328b030b6470b457f872238b405d4575872636922b9c47906fd15be6dd80ec8137083c04d45399bfa1cca29bc4630722004c29ac3711aae14ce23c837c8a630184032850b028514be10081ec87bf0f7c2a7452d815601a228bc12f0185144e15a854f08060ee2287c5450a063a1a27bc40b0569019e0308daf00cd13d618a822089e30e443d1434b87b60d2c71844ef83ee3302214c2c5094e347a18bc317062a10a41ad8317062a02ac03044ed894611ca275c30d0521131618a830d03d9130621e83e0894b028c03244a1826e082c030449b8786125e1c98dda88fb1524215c3e11d0d10a6033843d00c10ad61ea82b4884b0e4c1be441f9d3e0192200c64d062619a20b1c3bd1ea6058a1ffc5450a9211ca0b0c51f02c10e6e22b839b08b506f600d81bc87fb0ce40b343f582ee05d406043d184e202aa1a4c34916710e6e27d8472870706ac0d44381848e3b0a1a6c21d042a0d921a5c51b1d223aec21b84228693) (q (ReplayFast.packedGroup 6 0x27fc4f189f512f6123c49082371c9e006440e87f10066250248bc931146628f448b898c926315042a6841b124e024448f8982924f05e40b98177145a27a44c283fb046e18a440e87f1113e32e401780cd129600644da46838d06287c2b3880c924b3d1c4c348a1804625fa44dc17302ea0d741ab8ea88d071a0c2b5880d843e0d741b18e2b1e9a088a341c3570a8216f434147b586c20d741b18357046608dc4f145af937a17b44df448f87e20fdc4c1442199ae078210fc04306c60d74755821e87eb263c2348972876b08b436e42f192a617b44aa42638a8205cc0ba8547022a044c17484e48087010c2a685471de207c41df826306c20d7416089df0e4a266414883f4858300540bc81771bb600041c586e71c7e0112131c0430a9a151c77881f1077e098c4a280290012275c6618d4313c9098e4a280091bb60e4c5044249805a0d741ab82ea8087098c1b1835d030e087c11185af00860924010802905821fb42a5854d075638ac01081a7056e25fa160c5410a9a34842114249877e061c13182490c9a24cc0078dda856f05e40b982b684930d741b18187044616bc10f83610086098c0ed8191077e0924007836102ea0d740bb8293053337ac0614043830e0d741b18223043e010c7154263830e0efc131854b0a8e11cc178836306ba087c160829902f205dc022801d039e37a434b84690e6e28d46828a448583006c1b0817906ba0d8c1ab8177133a266c6ed869507161bd402280170356061416083a1845a0662178c013001e256a131c26302f205d40bb83f5018634cc22e8dd10089098e39b801b03e2005c4f982631102258a131c7330e0a36dc4bf418783e20efc2a5817902ea15341ab8177030e086c7a6842104c6005c04a8197076a123c26e82f107ea030c00e8d3303121174022855307160e842ae855f06d61ccc3828f2f03c21fe4406823712fd0bc67a684df09ba111c00b835706ba0bc425b836106c600643da89fd1a462714502897b1362004c34a87550f023cd23dac7b500261a54383889b138635c44f8489b913636dc4c9489b9ae218a44ba47b586c205cc1ae836306ae25cc4cd89ab132a265c11682d90292226a247cf4d002e152c2a0889d0032007424787b5124a249c45080130ca63c92492c36106ba0d8c1ab8d2300262492450c36102e60d741b18357124e004c4b9899b132a265c4d0822d08f2052445047b593f22694009893084c7061c210821b03e20efc0b9817506ba0d5c131893d0f6a00b44a8889905d52546016835d06ae0bb23dac21b03e23d3426e84df1e5e1ed44e38581145524f61df817502ee030c22e893c9293288c2f78a2a927b25140048de884c7098c44e87b5124a24c649389eb0c52261a493c6970d1e1cdc3828ead06c20d741b1835712e636dc4cd492586c20d741b1835713f2348c3fdc4631bd1098e7a6817902e6008c3fd8415010e089c00f889d0f6a1a5438381e104c627e244ec54b02ea151c0bb846f01851fee7a6836306ae0954795819684c70d841ae836306ae27d44a089b104c6348a210c029030e006c210855703120fd41df87b51bb61fb64a4894f072628c23dac009002624da210c54106ae34847b38552856f227415b87ed00e61f7215bc17902e61fea0c3c187077e0d741b1822107b616bc2d487b4830f07c41df85410a9a151c1d683e107c6086c10785af0b52061c69c82b713aa2764010892712ee10741f98dcb044e15a42e94419896e0b4401642b79a7200541d685410a9a154c2b1856908363cec6b380251e42108415b8de91bb6118420c44219bd6115a15bca4313f202444c341978a9615040b9835d0a9a0d5c0168dd505d5061e2a3854d075a0f8c1f085a9041e086c0f883bf06ae108415b8095032e0fac49289d313aa061c4bb492583e200541d787450dce1cbc0c183730c06288a0cbce8d0ba6159c79d8197002a249449e81e305a200b425b83b119921d14373872f030624c41b7493d802a1c1c38087350dce0dbc1b981831263180c20cc9491489065e4e989d512ee065c4ec42b78a8e15341d683e307c2083c10d81f1077e05e40b982b7002e021c11380230832275449e81e1001233e220cc0151c0a249215bc3bf0a9a151c1d683e107c6086c107842108320fac1df8017056e24f44ec89238726332a15bc3eb077e005415b4421875a15040bc81730a9a0d8c1ab82550842021c011841a88430eb40f8836106c6249c49181d30841249e4ea89dd012225da210c5410a9a0eb4210836306ae09541b0835d124e27fc4a089e312f60fdc11b81b111bd249e493809112a227b46a18ce91b6d249e4c6893512f208bc6de8d42924b0d841ae836306ae25044f18f2d1e6d248e0f885410a9a0d5c00c801d002e3cec04a841d1d1a24864908a33130602444fa492186c205cc1ae836306ae05dc48f89ff13c625ec4d883f7046e333440e80cf113d247e48b898d12f2247611783f11b95245e1f980911b9608b44f647b583e2276c4fb87b5002a006c00b89e90c5226123dac9db122e34e44a5854b0a9a0e8c51683930f6a06ac0dc8f0b1471245e4a589db06c20d8c0e989e91e6e0e2c1cc83931472245c516491b81f2031248cc4ab1b01245e2b0858c922b0fec2e1490f894e12b422b490b8386351247ec2d9175d23de2ab8d5c91eb128c282854e91cb1a04680867e91b7) (ReplayFast.packedGroup 6 0x5e40bb847b0fea20844f280310335061e02885ae8207040c4a2418580a226ca081c0090d2901ce791803a80a300644a28073133e00140138a0907260144059c45d1d0501460288027141200644a2839300e6267c002821e80a3009c2a680190a960e8c5048945072601cc4cf805106c205e40ba835d0a8e05dc50a847108c621f43fe8825016600c448688eb051e061468488f90096259a039c34f00322514013805100e615041ae854d06ae002411a84df09ba040c34682ef05361bc40f781ed044e010c0ce8187077108d60138a09003225141c9800900e60d741ab802d046a0ef417783eb1d8a11d422c845d1ab1061e4f28021048e108a081c17302ea05dc0718451018501ce15b805100e6259c0bc8175004e282403183bf141e007c4bf83f31e660ebc3a286e71a12275c0f88d43020501ce20d8073096e283c2a0817902e615340bb806b004e282420e83f3091e0ecc07187470536009400c8cbb0de227944a2819b011612f41bd4103804a2792039c235138e283c2a0854d004e282400f897f083a0fcc039808b056d01ce0bc817302ea1f3c3f08103100501460c3805080db05e40b9817500e61fbc03688f300962172036c06d00e2232225ec0370f8912760098696830f0ea40c3448f88ea009c38b8a088753226c1a74187830e0d3e7a18a14830f0d741ab82eb138e27cc25b80271412061c4b3834f00920ea220dc01f12fd0ea6507896702e605d42a6854707c6003c1e28851076207d40fc874513ae286c3978e2b0ab234142db8a190afa063a1a7c0271412271c2a5817902ea153426e8a2b05b2003c00c894507460e4c3fb886b0096160215bc0191289061e79981871d550ac61ae835709ba00b444d82ea84ab152c1b0854d06c60ea40ed87f284931144071423582e605d408a422b82ea05dc06142238356011210fc45708ea1e8a0cbc3c50e49034e1e3822d1cd1034651f8725134501ce0bc817301a2034c0cb80530fae01cc3f4419782f205cc0ba87cb00e61f22069c17302ea013c037804d10590346068804d044503460bc81750fd6014c3e740cf92660e4c4b440498092065c2b6880c819b05cc0bb80cd103e204c0698826819b033448880cf1159033606880cd1189065e0248021009200940248029032e18b4406419786ae0d84154821f0092006c0dd8a09032e25fa0ddc1c30ac606a20cbc9451432152c2a0854d06ea0e5420e83a9056d040614f8a2681330efc40040498092007c4f286831412012400b868304aa152c2a083610a9a0d8c1ab880d0aba15940ed83a90c820aac24a8a27136605dc23d829f1042238c4888913006e15dc4a74049809226140dd89e9045a07c40f08049130a06ec4f4822d0d0628b41ab809502f205cc0bb870319761bc46df8199053606ac04c894b0056038c23a837d006e00d43e1409982f205cc0bb8045071600641be89b501a2034c4074049843e1a0c1ab80950a82153420e81bb009225fa028c17302ea0454124404983e205e40b9817501320fcc4f38db7045a1c1c3a580490fb21f2c02883b1096e040c08a89c880a307c41df8eab12d2014431440499b6e1c1c3a5822d07e605cc0ba806f105e01241d883bf009a3aac4b44049896e18a4024819712d102660f88101044608ac6698dcb075e39e417e8323045a08a43a3874913ce32ec04c80490d1d02660b98177093a0dec495817902e605a40bb838b006610b449f8099008a1af40c2834f0562229a115c22302ee05cc24e81f1077e3aac026896312d236dc116870319761bc4498422382e605d442f806d107504060f8817902e605d43f887e10f9e08b408083bf1d560f144b1410182e605d466982d10202044c4e141bb8d0615042a6841d06ae025412a836102f205cc0ba835d06c605dc4fb89e313ea25ec1f9841b03761f843e2822300c60efc7278ccd075e0e2c23a80cf0e8e26c437880e30536066c0d58037008a2502111c9f507e605e40b9822b046a0d741b1822312ca123c1e287ee891f3a344fd859502ea05e43e7892d0a9615041b0817302d20d5c2d885a9100e174c18584f90aca19fc3208a030c8a2014331862f1c3906ee20d83f30b7a15040b9817506ba0d8c1ab8177093a01b441d848f044625942ca804d119216c42d488d30ba606ec467448f87e605e40ba817700c60efc7278ccd075e0e2c019874712821bc40228019035626c4068819a88370fcc0bc817302ea05dc40e87f1113e106c03183bf1c9e333401980cf128200644d8441b82f21fc40ba885f0b7a15041ae836306ae088c4b28595009a24042d885a91212174c48281bb861613e42b281bb0cfe1e3c32284bc84ab1a0c10f81f10a820d840bc817506ba15341b18357083609546b3891704361ed44fb89ff13c625ec4b2848f046e217c3f8804d12411ed610f8917043615042a686830836359c1b1835704aa07c40bc8175124e247c3da8a3313da26344b783f3045a24f23dac91f06c60d5c12a817902ea123c3da897912b208bc49ec85f009a1fc23dac36306ae09540bc817502ee1ed40f0885f103a1fc4381804d19761bc44b18969126306647398f0c924f15042a6841b124e28f248bc5410a9a1a0c20d8d6706c60d5c12a81f102f205d41ae822300c60efc48b8920923f247c4c18091146524861b1835704aa15042a6841b06c205e41ae817713ee))) (q (q (ReplayFast.packedGroup 6 0x84a0a5c02d02a9043e016823c821300b477a4103805a3a82068c02d04e9033e0168ee4817300b477140ad805a0862036c02d1b5901ae0168d7e80d300b42a74051805a0d92027c2cb0956190a026c05d0159012e34b874106f101262448e0a808b0fcc1d740438ac234ba01bc3f7075d00be3a58e1e805b0124016817302ea04542718948805b01240168043008a0f6c01785611e8100be021801d030a012c0248043004600bc4c4802d008a0f6c4b681490a9605e40b9854d02ee0eac4a7808b0fba1f0401b87d5005201aa017c04b009200b402283db0086008c1df8799003a24cc49a800f005e3abc021801d005a0efc3cc8049008a0f6c0ba81771266003c14c404b8086012c00e893a8097010c01683bf0f32273c2b08049017201162a3854d005a040c1f44043805a010c2a68547008a3ccc1f440459412012401683db030a271c02183bf00a2152c2a0817902e605dc02780690d2e1a3434a87410e6e1bc4375806d009a033c24a88f701a20e2c02281ab038a005c084847b198a274c4bc82c1029200bc02587e2821300b402189e113de07640cc8ee9140503460c2802d077e399405889e0809b271c024802d07b6013c03480d1009a0e4c17840d1938e013c067c0490abe00b405cc3db1e8101b6024802d07b6013c03483bf00da033c6ed406d809200b41ed804f00d21a5437586970e6e01a40168043077e0d840bc817506ba0d8c1ab817711ee34d47328d990716117402281ab0186005c0c0895b12b202e40174069805a010c00a800f0012258447b8932809f012401683db009e003c4b3404f805a0efc34b87371a0a376c34786d5005a0efc0ba81770fda37a422e804f1482118c06189a6809f01240168043030a116425b84dd002e291c4c4810f05a20b640f689fa809b19240164049805a151c2a6821f07c500be0c286910dae0422016c02d001e3aac4b3402d929206141ae835700921d7c034802f009a013c03682eb005a12dc135811f113a267a036c2b11291013e4a480490ebe271a026c94900923a4c1dc83eb009a261c0118a2f0d2e1d041bd8393009d01364508185009a11e4504404d80920ee41f58d87141100be4a480490ebe0eec1dc802f096e13741f58925030a01341ab835d06c20d8c4e681df1d4d01a64a48049043e0d841ae836306ae0eec26e806c809b1d5466e82d111490126026804900d2087c4af406d9e9225aa034c049129205e40ba806902e605d40684049929205cc0ba804900da034644c826280db01344e34049809a0d741ab81690d2e1d3402489cb07460ec2024c169129201246f58e248093227402689490a96151c02483c5139611cc51f8e250be228da024c04d129201244cf872513a200bc1d4404f802e2532024c04d1292013c06889970296268c024899d0d2e1d3403640d1809e1c9434b874d029a012450080d100db0ebc1d883eb096e01b4016822705a20aaa0a6c949009a1c944e8814b82e605d421a404d9292107434786d5029600bc0a681b7078a061c026804f92e61c944c7404d878a061444087370e9a05cc0ba8149009e20e4026811f041226a43a18e1b134906de0c289a3130a047c084c14902121064135418791021cdc0c3897707ea36620c3c18502e605d40a4804f10721eb408f8937058226620a6c41d141e0f140ba81770531014e6998044809f05e40b98175009e20e402587de809f05e40b9817500a6013c3e4414b809210740a5814d0a96151c239817902ea268c51f80d1023e11a40c387d0829b22043a680ff06ba0d5c1d188bc829708ac024841d11021cdc22e8847029605346cc8169878a283a0a6c5711bd20f144ed8a3b0e1238ac1a7818e8297211c02488810e6e052c44589db147628e42ac83710ade0e440c7894b145a006c035414b8092061442c86eb11021cdc0b48d9906e20f141e583cd13ee24bc51f8a3903ea1b840ec8397009a0a1c14181b7029a052c3954069809201a44b3441d843e259a20dc56b1c550e8e25b82eb00590d3e2be85b6809b05e40b98175112e20b402687d686030e4c71142b784660aae67c81e4851f33ac6db426b82923822134c45d1991095638387811e6a078a11ac24703d5087e0818eaa83a700346604187809e214a081c0431e6504061cc83cf0c99033610488da80d70d841b188d0805f005c011802e80631a5430c402f928a05e4010805106c205d41ae854d06c60d5c5048101020603344d7803103b626dc3378395036a26ec2f487e7109623bc2eb89b9005e26b4684820912ba012c46e402f928a28241b1835706c201441ae80cd006226dc1ca81790202040c0b9802103b626bc0da87e70a9a19bc2f488ef04d605dc40d802f112226ec494806b0c321cfc153837d06f6095428a85bf04d2232c18086dc806301440bc8173004203344d789290202040c504894500d60d841ae854d0a8e0d8c0bb855f030e35bc697893903a626f4023839313721f9c40d889111c223c432f82351e7a087c2f3803111de14541358268846b01444dc854d0a8e26d41f083c311cd0336504894507260332018c17902ee1ffc413803111d903360818187019a087e23a894514120df43a080090d2d061e010805106c20d5c15341038a9615341d14101928a282401080510a96150424a81030dea061c10f810113c9087e0c3802106c20d5c02882ab144e) (ReplayFast.packedGroup 6 0x9fa442c395036a1dac0824883959607d458f427184da09c4298487583de0ae4087486b878a1e6227fc1b9000e0602238c35508e10bae16c82ea808f13fc023452b89c214aa247c40d091d0aa615d82a8892f002424b47b5840a1ed2219c35f08650ea61cc83a88b5b16b40c544ab881a12aa131c4d904c51f06145891a8e43158c7a74419802a1062360c4fd0f81100627f8400873b002c360425f801215ba0bac39d02e906de46081b6847708ec1014183802a07dc375870719b2060c0f181e1055e097c14383230e4112e600a83c303ee332465f84b90e661cdc38287710dda078c0f0859f19b2060c191825f05fe19841578e1c90d3095c1388e8f04b5217e1ad8142902b0f3c40a485d83f607d462547eb8fd6324a429cb490bda2d2a428c82f00d1212e23487e8907731846ba8be690731054329483587e6388a418c1f50fe90f2e14f83ca8a47148c41a482f8a3a194228cc4fd0a3201a2416c56b09120e22413c4d700d1209615282a300a110a621484569043002440fc3930c5b1a5c3d187370c59207626e83b690270fdc6f68ec0895715ac2448ec50ea6102c26588308817102c201806909561b72086cd7105b20432407c1f111ed203604980411e01201e1c983f11c45201602881691007071c0c540ad8ab236a40568e3885cb0b9402847ff8722375a3fec5a31a9239223fbc12f00c11fd646c8cb719cd02d623d829f016910d600486a30dce1cbc01e80e508691fce38187f18f0a170a3f7ce9309ba0efc1de83eb1c5d14ae1748da7023602043f743c78d561cbc02c8373023a14aa0eac1fb078e07523f7c3391d711fb63f68b5108c62ea23f6c46108d22d3a3f5c5f118f11fa65b8846116f11c261c887088fcf04bc06047e380c63d8c032448f8ace0e2424783b88fbf0d4c1ac82ec8e47130c391461f872218b41904379872600241bc83b308ea12dc70683708a4b149419744178d8e035a1b1c61f0c490d1e20b8362848b141c23741c58bda2aaa048c015012206960048a86812309142f88090824b04941a341a19a520712048c009012200845354091848a00243eb87df001208d40148a9f01222a941c88577034a2a9a048c009046a09140d083e703e2086c55383c30bde02442f682b08fc3155c70747df95421f760bc85cc8fb33a8c22d41a58126069471543359a56063a195c32b066a044a238c4710672044a3ebc009154507160e2860f851a0142122c009155508d6004800f14a90686004800f034208d40148a56846b002400781a114a6298411a860f0bda298a11ac009001e068452983e7046a052c52e423594b60e4411a8a5f03d6089c12287d11499183e46087cf0012003c1048a5d0c1e089c1238243048a297c0db8a4d0aae296c1c887d08c1f0814460860f0fab15b40e082a30351183e53080510ce617bc53241a18342183c10381ea8c1f002454741a1801206841038a8e834300241f387cf0c1e2a5c1138029004206845488a690126062c1c88a9905160c5c3e88a9b0482093c02847d187f62232307c8c104860914033813700a2068430747cb840e1f2c0f547cf8026002453a47cb9cee0ae4298807b04e2019c055854502851f262ac8e3107b6086c780841504fe16da3e2c013001e002452742a99a760aa23bec3fb0ef91f0e2f88c3e8f83146c21880688f6b07fc77680508f5b12bc31f40d184de0d7c1aa80d08f1f155c698475589562212395c35106b6094a38bc3cf03f2167a384c0131d651b7622c84570996120403446d98a4a36220a3c11b022a0c440a346d59b8e1b461fd8d948d070fdc1e283ae807700ec0cc466385460a940b4465f9dbe00b40f54649884a355c7654643822a0cbc08c4641825e396c00d84288c5f14542e9462d88ea38441b845e9896e37d2134c457096e09a22a7c1ed03d60b8c16e854e8b5f0d6c1af82908b0f0ba47ab45778786393a2bac73f0e6a0dec740836e8ac3138c773416389be058c22d454f847601422a6c4cf1bcd05060a080c2885310a4061416389be058c22c403b80e200ea2a5c12f117d151e26e84588a8309c478240d581aa1a4206fc0df1ae50a5e1778297065a07aa28ac33b0cfd0c4e189805089f30a5c177832d1c7113de13e85871da912ce00c8126859b0b342598d1e865f0cbc0b344bd81b6049a247c503087201a2026c43d0099121e243845a88ef2c8c45b8c0888e30c341968050886b06041b8828111ad10ce0ff80cf0315107627182e90ca11066004800f14a110262ae855510e90fd6257843300d10f8e14f8aac87bb2fd42f68bf2879b2aac2f68aac87972e5c23b8b9a87572ab42fa8aa287530e4454f43a3873e2a7c1c88aa4873f0e64769439783ee372a1b2c39118910d8e204806886c306c4003887e86bb171c767435789a20eea1a7c5f116e10d3600a8cbe821b1c1c36c810c864b1b445c242f98bbe16ca178c5f1181d0bae0fb8c9085af0f1463542cb86b60d7c14942c18016047c13542b5822a0c4417642b1955a2abc14cc66f15510a0e1ac82c311a909d6679819884c70c242688068847b06d4132422b801215d2016c02d1151087e01688f482c700b40b14219805a0b5a109c02d073d07160168882836f00b44344187805a0f720c2c02d09ed05e601682f882ef00b415a4175805a0c920b9c02d069905a60168f1082ab00b477d414d805a)) (q (ReplayFast.packedGroup 6 0x1f1e1e1801506df1a5c1b747af94fa005c58b412d878a04b23d3cbcd0f2317b45e5477587f608dc13a476986b234923a9c3931b451ce622e8d5a8e5703b46c8874e8dbb0a2c76e465d87321972317ccb507e23632306c2370fa117ae1c881848b730e442bb457b87d6094a29ccbb30bde2ec2225c3f1045e129a1bec74119ea1ce43b481b51b3a18342bd436b88960df4224844d0a720daa225c7390e7a1cbc3a4836b08960ec2284c3bb1ea614222c4c3f319ed0ad615a811a8b070d541ad82ec8ab707d40068e1682c305843ec454183ee07d457845238bde2de2285c4b719f9134643d8c7e894f0e5467f874e81f7243c07d431f863e231a139c5bb04e616e2248c35b04b511de36e84d508b109ce2aa8272880f101c456433f8b7a11dc11b833e891f0ee41dd84050425120e27e850308a90f4621e83d0881715ac2058752882f3b7c3d3432980d20ca436e425986a60962206c5230ca10f5e2918de087a72e5c5968149177d0eae05384890a450dbe3a687370762112c65f43458e9a129a134c48904d21962160c6f50e9d01be053806f10f509ae00783cf04d50ab61e7858306dd09e62ab8832814f029c037865a84a71d3c3d7864c81fb00246c88eda814f029c20685671c4e0ef426a8451091d029e037840d0ace03f429f8253105a029c1dc4253881a10e41dc40fd81fa1162109c4d5112d03f626a84cb01f903561eb80d481fb01a423f845681ab0f4c03440a7887618ba037c253081a0ee41df8179004e03f40378b4f0e4a2ea2037c253042610341de84b702f2007407e8653004601bc5378a7f157a29dc1608e3114b101be00e80fd0f9e094c1098567081a0ef426884d9004e05e41dc83ab00d20ab41df84b70ca6008c0b083450052035471888e3014e09e4337806e84f31e445c1406f81ce09e40378417168d01be037846915fa0b045e940d58cde2f445a18cab170a308c0a4829f01ce0352129c253003a03f42068483077101be40b882900de1f1a129c0fd042617d4129866f1715094e00e80fd0f9e10341dc83bf11c6376c6f485f10bd60e6453c42138ace10341dc83bf003a03f4109847507120e2c129441796820a7c3ba42538f9e376a109c40d0772009c0bc866f0426194c011801d01fa094c20b8483877e1f3c3fd441795822f545a384171755094e20683b9077e05e400e802701fa094c3e787ed1bd109e60148725184d094e2fa821302f200742068653004617b455f8bd3082e2d12109c595081a0ef426884d9004e05e41dc83ab00d2007401480fd0ca6159c01187cf04a6084c1c4847509062dec5a9827916a217c45a742798bea2d745868271853e2152109c17b0ace084c2ad855284a710341de84d107721654013817909b20eac1f4801d005203f432985670046094c109866f04e2150413f85d284e319dc13885d309221f2c04a872b0a61094e206865301fa0ee40138179077a13641d5859509a20fa42b3838904a60074445827100d2120c24885571a2d09c6701827906b614c2129c40d077a134426c802702f20ee41d58069090600a407e86530ace008c2e98677022e124477f872b04e2094a248cb5b0bea2d621d5c5670a9210e4337849107110c9619284630b1109ae723815281fb103407e83b8830b003c44840fd875623b40c28483081a194c2858567003a009c07e83450186047401183bd02f212dc47787d717362f0c1358b3091df23cc00488ee91e723cc2fa8ba491e717d42f88b4d04d62f32478c5f518a90eae2068567003a05e41df8389071619bc1d5464d836a15e21d5c64d075523be2fa8aac91db159c206850b003a009c07e8653068a0ef4268814081fb0b1407e450b881a159c2858359068a03141568027003a347a1a2c567081a0d12285c40d0ace142c1a2ce2702f20d12475c4fb08dd142e2068653018a031c1568185028a3d7428583b691c7155468b412b8aca04aa24fc63903a203aa216c22d0e9d05be0df81c100a103be1e1859e8067127c0b7842d006603ba401c1f5164915be0ff880289e3238c581416b95e205ac2a88e2b15b905ae57a84f102d6239c2b7801d14a915be47580150add23ae22e84611e622bb2473caf70bda2bd2471c5f3160909960dc826491c310d437744f195ea13c42f88aec8d931cfc39a86c906f913c600a84f102d62ba41c88dbb1b4523762fe857a89e3117400a84f091b72bd446bc5ef15f113c622b847502d613c45744203840601421b1c47506c51b2623a8e111b4502c6058829f0d921a12469c3fb1b2e1dca0b6c1b111b103660a4847901b105ae578855515dd042e0b5816d0215234634b874d076637946c348cf9e32384c6f442fb80021a3437386f105f5232637586f505f516c600a85198d1e1a5c3a484a78e6e386a189c4a70a31082e19683128153082c0f6405d80ba02a218ec31d0b623d92053c43d014d0bce2aa82f28c6318c478384151eae093408881eb009a021a462c3991dad22fe116887e8133018403181f1013122de7a983bb07ae01a2456c41300d1105e0a480e7082e3762454c5ed18c5229e6e98074914b3234450c5ed191d1e263c48b38913f1c7c633489d8c0e31d21a7c34f16f11ece3d98c0e8a1b0c7c28646ed9cda13fa30bc6ed0c2d074e0fd81d291370a5c0f644298852031a44bc4cb00d122461e78dda888708dc221488b8046) (ReplayFast.packedGroup 6 0x314061828100b6088c0c0416d802a1a54383868d0de21a9434b85f50e8217c40b68d6d12562ce20b6cba51676006401d8aac802305b42fd801107ae118c00b86970e6e1d4c2ed4343951e06c43fe416d82da0f5c01985f50686004423185730cde0dd407f8de9077e0eec1dc84d9086d15ce34b8737111e368a1a1c16d0bea2dec33780150ae61a343788633161e0d0c5884633845a392c5b9457396122d9c3d48b6882db0f5c0b685730c65185630a8de88ae7004423c86970e821d642b983eb077a12dc231844e8c6717d45bd8d6d0aaa00542f88b1316d618ac5c4416d87ae17ec00886330c0a157c00c866f02da249a319c5fb0bea004434b873708c617c43a98ac500322eb221bc423086e1f8a299c01715450fe600b8aa487430d94138c5f1002e2aaa057cd6d0f6d00ce01980af07ae00542ae8aec815f0c6c019c03307ae0e8400b800d015e09c21d0c03307ae005c2ed80af801a1a3435281b1072639bc44a849680670f5c05783650066176c1fc8365802a074e1c98575119102be01983d703a60d941d086db015e06c400a88be874300541d08a6f0fde29c21d0c3a1002a15721d0cabb14b20ed454a41d3806600541eb836503a614cc1eb803306ca074c057c393002a125c71183a1015d14ce2ae8a6e83a714cc2af8d2f0c66074c2828e6f0cde217457d4633802a1a542ae8803152914ce1fc81b1002a22fc365445f95523c6c55343f9802a09c62ae8aa283a73b142a3847508ba035e2128d570ea502be59388831cde29ba01dc015036216841c9803a806700541eb86cd006602bc2ae8c750be23214057c0150c65015e23d8270806705e42b883d70d0a157c6b68d2f0066205c00a800115da31dc0fd83cf1222074a019c5f10dc62ce42f888f1015e006400a868f0d5a1a3436286950dd61a5c3a08ba315ea289423c85330ae605240fd83cf108e3d2c1fc80d700ae117c0d7803291e317c45bc8af51057118c42346858f6e2cc400a868d0d8a006463e8b9b053e1a12366c01507ae0d94366855d112d041634b868d0ef20412366c365002a0f5c366855f1a5e1b6c2ae80151662207634a88038e0e08b43bf8c768db700542ae8c308d9b0d9400a83d70d9a157459846cd802a0f5c2ae86cd06ca08b400a86950dea1b6c00c8b9a8db7373463e46cd86ca0f5c365c01510561576762854708ea11746c38de907430fac1df881c86cb00541eb86950d2e1bac39b855d06ca0e8459986df0d9a2b321d0c0150d2a1bac5638b290366200c6c743658aba005434a87070dea0d9436583a103661b6c2f8892b1a291b6e48f81f515dd1b2e1b2855d07ae005434b87370d961b3461946cb8cde249462343658aba005434b8365002a1a5437a83a1036617d464343658e6e0f5c1b2846118710d962fa83651b4515762d38571002a1a5438386f50aba34bc36d86cb1ad91b6e00a86950e0e1b6c116877f0bea323a36dc01511e211842fa8de9189e0f3c573455d8aba157c00a86950e0e17c42fa8b0318aa244c65846cb8be2005400086e312562b9436d83cf03f61b2c660891185020f1a1ebc91100462484488806f07ae24a42d3486990d207aa496c0310c0d24a62f88c930a0a2aaa0b6c6950dea17c44948b4902da29ca495c22d0efe392c37149298ae21c1c116877f0dc6154a493c5f1153a2cac2828c52924b1ea46294921803a244248fcdc71905246e2f88c9f187e07dc48d491798ba30b40fb8916923730fc3148b3e922f30b43148b2c922707d467349118eae0f5a486cc5b165a30b4484c1b3117d24165968505153d225e63a8aed16620ed4618447f9d8a0eac242847f01a90e76234839c87af0f5c0bc8c590046007459885051545205e5768c7b10960e745b8476f98ee205c55143ab8a8e3b1426e8659090a0eaa282c00703621dba1ebc17918b201bc63c43ab87ae14141d58650876b00340fa83b48f230fc46c3844d19f911965e08465175e1e443d3856b0aca225a3c8c791178924061f888ee91f3371427f4885910a1a323c8c4650f22157c5e648f5836220c2436c86d0c2218ba479c39311dd082e10585df0b6911962ee8465178515fe1f8857e90ab0fc446847af99761682232c465175e21545e08029178a2efc1c880150d921ebc1f988ef86f6369439e845d0e92370422c47af979613fc3d748ed87e232d446ecde5076513fe0dc86eb0eee237427f44cd899a379a40dc3bf05e511962328bb4867b0cf40f6464b8362192a073c0e701f6206a232c465107d1bfe34b86fe816f0e4c05b4343802a1a4c1a148e3977a17bc5dd48c788921e8a232c5dd08c922b61a681838e6a060a438c22f07e21e121b7c3c306dd11965e187a708ca2ebc43888ac8c330e443648618915b19bc5e08bc5112f2f244458bbe91230fc4717488b87e2099a438c7a708ca2ebc00a848908ae117432c84b7004600745e0866f10e22f1430c87350e9603b45408ec114cd21c65e28bb7179229f4117872a8a230f14264c00f1c5d119642a8bc2884f0f0c0c187350e960d347328e710762119423384270a22132242acd2f175e2f1c2d88bc0905311d465a481783ee08b43bf8ce91a851e163c288708fe703940a047ed83621fb2325c22f11b232dc3bf43a7845e0fc43f9864b0b860e9c1d947f387e208bc3f981e48fdb1a4c46c47d9878601123ebc3c50df9))))) (q (q (q (ReplayFast.packedGroup 6 0x5d4535442d96762ccc58a81b30d2633120bac03b003a2cb201dc0150075040e0ba882c80af33b42d0403b80ae05c400881030d1a1bc435286970e8200ec1e5c4991541040e34686f102e2015c0088103079606c42828631085a12fc013866f00622e746628c86897f14140188c82885b06c401384bf0a6610b4337864a8a6719bc299463198b600c448643cb802205c402b81030d1a1bc43188aa9153e2a940d98027033629ec14f866f1559040e34686f102061ad40d885050796010c01386c50cde14645cf8cc5191d1b1628c8c8a87970f2c78d83d28d6b040c54f80430d0b146455341038d1a1bc455081b118ae040c0138b99198a15ca325cc3b198a2e52319c83b0dd918c63d48aa48c2b38ec3ba86f508ea1d2c2f0c45b0b8312dc760410382062a821e5c90518bd015e00a805702e212641e54057802a00441e5801917321a2c02b8c6d0ae719bc638452f8a5e1d1a2b8cc3b0abb17b461c44d98d26136224cc3f311a10f2e00a83ca883b17b463043cb803a0f2c20e801d093114ce6198b9d1112321a25fc8b51c96320a24cc3cb121910de4548c6087a7146462e43cb803a00440b883cb01fe00641e9868d0a3233bc62e8f1b1dfa01dc62f441387ee09421e5c01d18ad05c600a817087830064550427180322e620b8c43716620f2c1388011086e05c43378c790f5231d20b8cc670cde15c441a8f1909321a3467786970f1a1d341f98c79046e1bfc76085c100ea0f041e184bf02e10f2e1388011086e319c1f9868d1e321bc408383cb082630c42998c750c2238f2299c031194d104e34b8f1b0e9a01141e18c7687971a343788f1908260f2c11b881088271a5c3c683f3195e08dc2e143cb86ea0d840ce85730795041e1168cfd0826041c155452f846e0fcc3f84437886e169a26ccc690eca30ba21bc01104e2103e391871e84e3103c1388b30881f09c4207843718b20074245c69511922a8a21bc81d1861103e138840f086e00c463a44379862242463a440f8aaa233462c42718b4e103c138441d8062316a138c6970e9a09c43a1873a881f0f5c207892d0eb9103e34a86f5045a392c30343d780861d5a1b2c6831a3238ea193c8a31d9a3b6a138c0110e3d040e2828c6c802305e4008827117d5029e00b84d880230044138832709c6194c3af8103081e31641df83eb0bb214ca008c179014e00441388b3106ca00545e1876d10390d960ca8bc30a5e30c2053c27106ca0f5c18e875f09c6194c0818c3107d62e6c44b8b3115da08b40538c59086e31f423d829f1b09029e053801d18f223d455143d787ae005400882710aba2f0a1ebc365002a00441388bc3171a13741de85e1177e12ac34a86f510990d9613883d706ca194c3af84e307d60efc08185d90ae50d96008827106ca05e420e8b1886cb0f5c008827102f22ee41b2801914fd0c9e0088271064d0f5e13883d709c6194c3af8103004e316220ec01511662b621ebc01104e22f0c5df84dd09150c9e0bc8bc284e3172420e83d7064e18543af83bf0ca60fac2ec82708c2b194c1f5876d032a14bc30a875d0b4e00546c5862b173d18560ca852f0eda00643af83bf0ca60fac2ec8a8f0ca60fac3af83bf0bb20054535862b154d0c9e20e83d7064e194c20788390eda005c02f87c30ba3317454f864b18bd0c9e20e83d70c2a0654297876d064e007400a85db036222fc2d3452f8ca60ba46d38eed0a5e174412d461587ae107402f875c8ac339946cc838b08ba12d2193c0151235017e3af856100be39da128c22f0c52104c34b88bf0d1a1ea443781f3064e1e340d78cef1ebe094403a45e1977e01bc5e4441d883a172226cc01f0c6110de3af8653086235b42aa83e90a7619bc211441d86360f5c18e875d03ea00343af83bf0d1e1ab402c811d0d2a1c1c2718d7b02310f5e1eb85dc882708b435a431d8ebe369c73b831d08390f5e22383d6880f15ac2a943d780221ca2019c3930ae900460bc803300220f5c20380070a65101e299839306af125c7408e2286930d241dc83bd09b205da1a4c413080e05dc1ab403380220f5c0198179166200541b28aa300322e6c1a48057067f19bc63e416d8d2e18d2019c01502da004401983d702f20cfc2f08c3116621e7c34a83eb0dea1c1c71884368bc305e45cd8c31166200641168aa303620e4c4708198867f05e400a8349067e05e45cd857380322a8a0b6c03300220f5c00a816d02f230c45b88b3118f61e7c7408724886f08b4444877f0cde32aa1a4cb310d1631e20b6c16d002a15745cd416d802a05b40d883930aea1bac37a818103320d24116817918610cfe0d88015072615d437a8199032a05e419f8c7887431784211416d803205b40bc8a6f152a18ac55e416d8b321374551401187ae00441d0816c87b31cfc4644223800e09c20b6c3d7002200542fa82230032181423c816d0cde3264230861484470d942ed416d87ae00542f88c930d162ce202dce8710be02aa008c3d70022016c00a870b0be2005c1c98aaa8023004402d83d7003e0054000801714f606c41c9843481870064535405b802200cc1eb805b002a030c1eb868d0de21a9434b87410c6a2ccc5ce803b00322a92061c01100660f5c3ae816d00b7005423c80cb06ea065434b870b0d2a361c3ac838b0dd60fac1dc83bd07b20f5425b84d900d2113c22e802b01ee) (q (ReplayFast.packedGroup 6 0x5c54f4427884e00ea258c0d70076008c62d448b802a12c424585f10d1a32ec01d870f00463182258c0d70c0d0bee17d8a7a891700ec00f860488bf19bc5d242fb800e0bea213c023003e2e5a1f1c01d15410d9e2af88708447157c3c240d78446035c73b81f11b4e089c07283671bbe09421ecc3f10fd50f5e3f4884b08c631ea06bc01100760f5c1118e0b1c4a117400b848b004611d407f84b907b2035c2238645128e250c5558015084e2a9c22f8555098612c46b683e28973111c3228c2d18c2281c505842718ba0c1c454448b804611d455080d718ad0f6606b8a8e87af00541b3803b00220f5c1ec8aa31862319c0d8805718f219bc63e8f1d003e2e6a1ebc4b907ae0e4c00087a308921cbc3a943d78076122c01d83d71cde07dc0118c5c8973136425c85f50f220a6455644b9844603fc5478a9f0972142e2308aaa89b300442c244b98c8a251c4a18043154e22b425c44c387e208bc6c244bb8eba30c2245c0231859104e0f887f68447005411143d9804631621b7c8c906de1cd4061422384460f642458412896324041c9801f14f5122e42a8519085a0d9c22f441384460f64008803b002e0fbe2168aa0860b1cfc39a80c30849088e182822306ce122a02bc3f100ae23621c7c3930362232c0cc82810d4e1bd2182c01108ca088c1ec8c670c8a1a543c08413186231dc0fb84ef060a180407743058d2e1d3434a8781078607dc2778e711bb60ec450b8a1301de0c141f783ed071e12ec71b44138d1a155461888190abe21c43378c7887b30f64011803a87b30d9c16a83d908260bec54f441388263c6c227c5b118b9104e54f8c2d0fda317a1ecc22318b10d9e00b803a86771a5c3a683c5117a38646f442d58076008c0088c56844700ec111801108ca0cec16a871e867700ec011875685ab130c19d82d506ce231a1cbc01714e90dde00f803a86df0f64212433b8d2e33f43ac8737089e0ddc6d1430385720b9443a404f85d2013c6d34275825e138470588990f3a038429240e585d213842958e0a81930a0407280c88077005401d42518bb62a8a0c0caad1a2a2aa2027c79d009e22c2057c2e91b4e1e7445884db06721d8a027c4db07f900ee0578011007611940278b330b4e2cc42708e0b0d4a382c592818103cb2ce42f6866f1675060623a81b3166e08bc3c48489165a3be413a41759cb63d643f3404f82ea02bc008803b08ca094419d80310676013c33781b30ae208b41da8e4b0dde1bcc373870503ca0b4440c84e11c1638943288675043e06042f68e4915ee1e745bd418195ea1e741ff404f867606cc0ca8257116a392c37a86ef0de61d2c37387050f0e0604181839703ca0b441b786031c9217f4209804f0092225c3ce8b70809f3be412e88df1206013c4834413896e13847608c78872f30c461b80490c2a30b2181c8b51c961bcc3c387050dde1b9c0d98571076a0794168836f0bda392463e8af706062dea1b7cc9307ee170a19dcc751c1611d441e80491e32316a128c251006206cc45f875c84a302bc3034175815e00445978c6900621362057c01100761194057817504a20cec136c26d0cde206219dc2e909c21944286811884db19bc3db4251815e14cc008803b08ca1914128826d12fa26045928b350f8e2cc4712845d115a2ce2136c33b06de18ac136436f87e6234463b433b86de1cea128c0af0a66004401d84650c8a09444be8981165a2c9459a8b390bda2cec024862f166109460578011007611941288917067618ac61c8c311c1612242f68c3a867731dc64687a11c150946057852e82eb02bc2998011007611940ca817506ea3be4128850b096109461288b37164a2cd4117839684a322d4128833b0c5631dc6458e0b08ea12fc3cd433b986a09b66188e0b08ea0f0c666425184da18ac1288c8a84db0dbc61a4175802200ec232819502ea369c73b826d0676096a0bac0af02ea2cdc5968b25166a08bc0fb877f0e021b9c6a1801d14d505d629980af002200ec23288b50a5e05d420980490c4630c2209cc5d1df230b41cbc3c3072d05d645a817508261742311c01d0edd104e209862303ee1c0434c86e71a8600741a28aa28827104c64545d1986230d461d8027172a0d1467a8dcc82eb31746168c6302ea174400c8b968a5f14bc3ae462f88c222b2297c62b0e7502be008803b08ca14cc78d80af060e1e22057c5550d6a02bc6b6880b032a08dc29784b10ae21b2c63e8e0b08ea18ba365c23710d912c61748da7096239da297c4b70a5e3b02057c555015d1ad62aa8307119a10da325c5f1192514ce008803b08ca14cc2708e0b08ea192c61786a585d214ae6cf852a8c972cbc116864b18ae1a9463586230e0632ec1bf8efd18de17b42b946a598ae2cbc78d8c6d1df212fc1bf464b8086009c32c8c6b173231c40bac175111114ce008889e897f1cf43c3891482eb32dc311417198be3454631403b82e205d401d842d8726001c34b87a30e6e030e23a8e110ea500ee00a803b018605d40b88011097e2cbc42a842d0cde2cda25fc03b02ea05c425f88550a3214cc2af8d2f1669030e01d80c28c63384c190453390a63c6c59a4175807605c40ba8b2d0a66009c003842d0912115c22e80070d2e1cdc0768b328a6705c401d8175165a001c02184bf0d2e001c1a28b34897f004401d8b2e8933146459a41758076) (ReplayFast.packedGroup 6 0x1fdc03c88b080eb346c03a444789ee16da220cf090711109e5f985ef17ee05e42f88bea84e709cc6d44203805a080a200c395084d09ce71883db1c721664107840104e510c6109846b08ed109e2bd837a87db0fec711400380060fb2201c3fb110d0fb60da83950d2e388c43f87790b7e19321f1c5d51c410c9e1e2832683d30b740f441c78436024c0e38ea4848b031412280c0806f00dc3a58076878f003c77543b78bae110a1d5cc771d222bb21c4c7b71031010e0118042826b04d408c40fd81fa36721c3c5151d190cf6007833a857b382c2708e2509da199c20641c5840e21a468440cd83d607b41968491052d010e0e2856b0912010c066865908ae132c26a83c7105a389c03583b8838b208c066c043019a154c26e84471d8a0fb41c383b6819b010c03780cd088e15641d54043838a010c59741c5819a109c0e2425f8012210a0e2c1c500860af42b9804307120af412f819518e21964339864f067a07ba1c4c2bd008615cc15e8043071215ac638438984be03340218e2b18da31a445a8c6b0cba0f8a16ac28b00a1097e15e80430052307c610848908ae007422e825f15150af602187da843f00444114133800e208a081c2d90ee503360138043019a01bc5978029181a2fa400a8567026631c42448457003a040c22e8aa118d21cac076822d0e6e185c6174133819a01bc0218be90052303400385f318e5033610f8029019a2fc460a8133004e2e82099c01502660af464a41338d2a1bd466281b1003a2aa2066c21f0266033459e85f3057a2cea066c21f02660b545fb82bd01990b56014821f02660b541c485f30a0a0af400e8aac87130b542f982bd18310b5660d8505003a2aba15ec56b09121964255845709aa0ee41c48e2700d509ee3d6858a843f04cc0e2c0430fa504ce09984dd088e151c7628659090a103410f83ed08060eda099c02900860dd460682d517d1012613d8066808704cc0e2801d004e012402180290cb219bc13482bd096e10c40048a7a886300245548a7d02921aca0e2c01d03890fde00a8b1c838b010c14f8009038904ce00e80430f9e0eb4411848908ae1964099851d1c5104ce4118043046a122422b846b0cb2009c1d6812f09ae04cc1fb854b00c6110441643f78912115c235856b030e10c20d2c01503490cde00a8a82857b0024535429f80122ab2134c0091511066e544800315bd03362f98bf480ef1bd438388448087010c2b580771c560332021c0430f11033624c8043808611c40cd80cd0ad601dc3378e2b0d89033614f80cd004e2e92066c26900ee0334021429f853e009c2f68ba2853f010c14f826910de2022134c0770ace009c71582690a322e7a134c0770ace38ac1348519191d09a600e80770ace38ac2a98043053e155c34a84550dea17b46ce8aaa8337130c0cd80770ad638ac19b419b808609a434b819b053e0fdc64a419b808621bc3fc40cd8d2e1d3434a86f50336033414f8c950d06218c71d419b8a320af414f8c8e819b066c0ce81ab019a22d226cc6291b6622fa134c82300ee159c7158269078610ca215c28b1a8901de021842b000e2c7402184d90856001c283802700ee2e44238c69707ef0fdc11b847080ef0eb40248465000e05243478d1317e20fdc03b4507808610ac2838007004e2e3a283c0430856001c5fa80430856136414f800710de2fc226cc043085619bc00383dc899f1a5c1a28bee82fb05f460085ef180910ae411842b068d130e01384b1974e17bc5d1448b8786015a241cc930bde325a23fcc890bde32121c2cc390bde30f21a3c5cf17e50cde28c8432857b21bc36241038912007432c845709f6040c1c283470c6e1d5419b85c70579040e32c848908ae13ec0814431890610c2077c65501dd10c61f0843908620e22238c78d0b85117e1198eb6808700a402144558a323202073c0e709d910ce64885ef1919010e3cb84330d2e1cdc2b58e2b0086146461484891c2203b400e8a8c88672f5c3cb842b8912196422b84b708ba33f434b83eb0e6e398441644278aae2332021c0290086102e28c8c1287db01bc23f43c780de102a1d7c00f118904c62a18130864f003c19342ad801e0ab21c7c35308e10a0e164828286ef003c451436f86b610ca19fc0091db50bee40687c884cf155c390400782f6001a0fec00f078d07ce004880682fb17cc2f68c02826304c4742413380d2133c22a85070c85041629f842a81cf14ec09984cf0c85035e1c8888c81971cdc224837080af33541d7403b91b239146eb403197d6001e00a833f05f604141ba80070916035c01d80110c8a0654018805703660e4437b801702fa0e941b782670196399c1f68dc509fe1bac37a87770bf205fc725857903e607f2065c6f718e2032c1c7822f0cde31b2065c0cb01ce2dba1b7caa1155a222c14c405787f231a40d880571e3a320c3378c86867f0bec082803103ea0cfc36f86e909850cfe17d80d700220cec6344031820a001c008833f036600c41c88c2f0dee222c61d866f186d0cfe17d810501ae00ec619836f07f10bee245800701ae31d40088c6703660414445839118f21bdc19f4105802a00ec01184b1007612e431981b3073210d4000400781ae0ddc5ce81b300222e64213803b05f62e5400b8a7b000e112c1ca8ba1020a117a17dc3770076005c17d44c383660e4431887928973))) (q (q (ReplayFast.packedGroup 6 0x2b5c2f9830908ee2f32006c0ed001a01545978a6b16721a5c39b85ed16761d846a888f903e62cd45998123166d015600680ed00e60152064c3f30726122a039c42d0795015600680ed0d2e1d0439b82510476011e637846118cd0036076800d008e29ac24b83bf1d2620da023c00d009603b403980c906ea1a5c34a87410e6e1c1c02a850d02f203642b181030aaa38c42cc83db0a3605b40f8821d1ae2011c17c8c9682db15542db82f30741040e6458c910ea60c242f9845d08ee323a06cc74106ea036471883eb0acd03660b68c8080ab1a5438386eb0d2e1de439b87410a1a040c20780551ae232f45be8af9072603643a9405583e207d42a08af300aa206c24b41038a5e151a06cc45d007101ce076804b001a032406181f70d2e1a5470b87370f061bac38382d902f2326c514849700e61d4a064c0c9154e1a5438380d91ae205e455740d98d2a1c1c0f881f514aa16641ed816d09ba2a9455782f302062aa2064caab03ee1a5470b87070bda0b646e382b0818707dc6e386d507561c0401a8e7a80ab2bcc577816b0696345457b400d81da003459c8b310ec2030a006c04b01da0034551858d072631ec50986970d2a376c1f687370f061bac38383bf18f21d4c2b4845d00e631dc01c8aed0b320c240b68e8718ea04dc2ef8555008e16ca01cc0010d561a8c04581f50dc20154064803880e707dc2778d4d0efe0f240bf82af050e182411482310b35003634b87370bb60364202800d1c620fac6c58434801b01cc1f78f1b0019103e57a8525193500361ba839f018632140068af4880b118464643ef99260e4c06140d980e61a4436386950e0e1bac0fb877f02fe089c0d5864b0ad206a4012829b01b218121d5c3fb0466229c6e340738d2a1e2c1fd82330b85012e03980ed08ca29f42ee804b178501ce0398b2501da29ac1d58b2f0ec2376c0f983c3078a2cdc59a8e9115910eae2d38b3102f220da11dc3f30b4101ce03980ed047630bc5478c3907e60e4c06188f3186108ee076823b0d2e1d3439b83ab07de0fcc0be8aa91c36233c55383c51d2229521d5c6970e9a1d0431384750bc2143455043838bde31ca1a5c3950a7108ee07686970e6e09442078c67072607cc6a883c7075631e2039c073151e08ec07643418a8e0d04762423b98720e4c0618c310d2e0fb439b8c370ea6117424b83bf077217b420284771875030e6dd8e5e80e701cc076841f00971a5c39b80c3009501ce0768383083e0dd434b8741089231ec63b834b04760e4c31a850d15da01cc2f68c7518f206ac63e8563048e0e0427a4449883e012c23c8435804a18121c1c0ed083e163434b80010e82112463d83930af618d42868aed0bda31d463c828518fa158c1238381104a0e0c21a44498e6e03b402584490ea516366dd83d70ea5161639d8c76883f2aac2f887dd1545016e02d841f1d0d14361fd85a088c311843a9404b8726125c740804a89eb20940d444d180122a120eec517115e396a076c1dd01da12b663285ef18c1113e08a86d90c850dde11084f50ed109661af85af1a490036006837683bb010c076865b0bee03b402184d081db03b428641b980861ca2076c02901da0c9c62b858518b211c422740ed805203b463085ed0cde318a076c02901da2cb425681df18be3bf412e82330036316c54f83a5075206e447488ff04de09640ee44ad80520c9e3ab817918b1075672d84ad0fcd01ce045807281db00a4616875718b22cb45f3858d02f2315c00a81d515d21a5c3a68737068a31742388c5b01da3a4422e8c5f0b8211620eac015064e316c2388c5d068a1ac40ea458d80362a7a2c2c0290ead14a62718653022a14a432143779e460dda2bdc3cf0ea115e616c855a8ae7137c261456b8bda32522b3c39f06f5152e2428bf889330e4c24c45398372381a09ac4d300da04d2299c3c3092d14be22e87528a570bb418687688a4b07d46b8427b84f61632290c87b0cb514561c8839315651436394850580862f9a0a3c1b5117d0216042814689ef010c27b448d8a021392242cbf102c21ca41a3848510aa03941d6846507e214340d28bd7002e006458e8b8f046e100c2468e4089ef137c6cd8f530a42108a112cf65044a07bc1aa82ee86f300c45ed431d8a8614f427242b780be0c720b0c16117e105f63a0874d0e6e0de20b0cbdf056e141427b837502fa0eb412e83f10e522c741198b8f0a2a095c42a800f0d0e2b7413a846502c236aa246ccef06d2123215bc17d056e14560be87290a1b2154283c01b012113de0be8729003213da282c17d0e52005c27bc1a510a912461c9890087ef003c42a42b797ee0e9c5eb417d97d205f439482b702f213dc24883f7171e2fdc47e86570a71124626f83f70922003c16881190d0e04bc56e44f78012005c54342b78e52141427b8507056e2fdc0088ec508ea189c00d8b1a8a0f137c58e8de30c4d1246248845a89ef141439484f702f22fdc15bc8fd056e2c72282c7290a0a05e45fb88fd0f9a00845eb4505802e1ca427bc4df150e13b61c984c388b60d0422c417d803205f45f444999c1638941a0c4750e7105f63948025003e05f424c8a87175e2c745eb83930da20d020bec17909be12240be44ab89be04bc08a80e11b1112665fb801117ad124623a88d2891b1d1c70f4489891a116a242c42717d111c62b18d2e88ab) (ReplayFast.packedGroup 6 0x7343f2825f07220cf447382710bda05f4555801704ea2ce43d380b100322e8a0bec39102fa0df4308842484e3097c19e88e7072209c400b827516761e9c1f9822d0d76052400c8ba484e3097c14f80c284bf097c2f68c931c1e321212fcc951c1e321a0e6c1ff006e0594021860b1a2a31b40e68af31042060400b8ef9166e08b40ed8c8b012635b40d58c8303320e4467f41db878616e46e5880f1905073668a833d18d9059661b855d1a2a30ea01bc19503fe010c2de81cd185a318462b822f0bda318c0b28ae903b6005c13a8ef904ae09745968bbf006e041c1df83c306d2317447f821b088e024a0edc043032a2a7c00480770e6a1d2c70d8c5d0436024c6b68edf03b6316c13e8861067d059603b87350e9605920e6c1ff039a1f9407c8570839b07fc11180f904be0734575425f845e07fc07c85bd0086097c550801704ea3be45978bc100ee1adc7208270839b03e400781cd00e635b463442238b7a30bc1f8833d15c210045478017164a22d430a81ab012630d41fa85b90e8e088c6194401985e0f2600488f2878311747128bb686ff002406141ff877607fc1bf814b07120d143398d6d079222741288033036a1ddc3ff858486ff0dfc1ddc3891a2a1faa1bfc1ff071212ec1a284071ada22741c882fb06ce01f4023800f0aea01da1b3c36718ed0bee1c8822f05f50d9e1c8822f0be2323417dc65d0c1a094400b85aa80fb0bec718807d1e0107fe0ff83458712101c3de428798f2322c64183c307220daa0ffc1ff10660e2425d8287113e22741c88283064301dc1f88f3e850f07fc41984bb0712227c14383bb0fd50a1e1c4836700ee0fc4381873f19ce16840f888f704a107fe0ff81410712227c44e8391008e0f141e38e350e621fac65d86f10ed61594068840104a107fe1c484bb113e07fc141c66f0fd507fe1f88077005e1cfc3a583c506fe0ecc2268aec805f00bc03b41c99b420c820bec00902da3672046c4890cde023205ac00f02a61a641a2403d9066133407280b51a2a034411a81c915ea2bdc52a8aef072605f4354803c83930f1426485d9154902d6641851115e501d64198aeb00ea038c634407590662bac0218e0f039235bc6368ef9165e31c411b80b500ea0f045cc40d18cee0f2205cc0e51066005c05c80d103fe0a0c0c8423d87f22cca0b2c00f078a17a445e403d847a06d422e87f3007903e603b873f0e9623b2071c00f050d011610381eb1d1e0ae4022802d0a7a03e43e0861305160594251802b03163c4c071440980a201b4202c15d11610fd659287d918690fbe1e183c502d50f6e0048146879705a40c742838506076a1e4c84f0e1a1b7402842fb85f638c47808f030b3100ce00480328777155c68a43ab801e210a1d0c58b1126163a1cac28b0c1d073634c8cf51089072642781cd0392043c69b8050870f08440b4806d028b056445840d185161ed40c780d103b505066b78388818f0d640a08145058a031a1c1c90f1a3d07260ff81c9031d0de617187e701ea01421b1c5271d190d362b281b5072a0d8c6da434b805a197c0f7834783fe0c6e171805085f3004c3fd413586b204d2179c009093107360e6842a856f05ec00642b180420032157c50307d109560fc8254850f220403941058a760412132c82f09ce1942077c0ef0765098e0a98d070e2d08ee11b865c8117022c11d40ff85ba02a206ac34701fe00342e48378811710442ef855501d6102425783f501aa219c45b40758b42022c03a423b877a14741c3423188220ef2114c4870c85048e1a381230909060e7408dda82ff3a342088eed0cfd05b667a807281ff010c07f848517cd048e33783dc81ff0f74337834681df3d543a340ed8a3e059a006c50701da003458e80ff17d20fcc077810317da11c42674103872223ba07fc00d084d03be006872881871a5c039c7370e82187a025c14907e608cc22f8e41096e344c22d873d1051011e18d8aec808b098c1dd83bd082205da006c01b034a03b40228a6b001a011c24c8836808f011459885a7008b00340768045008e0fcc025807311e60362039c3751c163894238847508ba0e8c6ac404b81da011c1f9830104a1011e022859501da003402380c300e60e4c0258c6f01de345439686c909fd03be0258c6f0b2a31c41c18d211c4a1cb422e82648187003402380ed06ea030c1c9804b1dfa369422e8e250fa5012e0258d9b0e620fac3d740c3801a01ce0b18aa0808f094444f80ed001a040c290404581da003402383f300e623cc55383c3008a1d14397877b069a11747128aaf004a115c555872501de29d40fd864114a901ce1f98301154e2a8c1e180450e8a1cbc285834c808f003407680c3008e058c6378c6b0706284450680ff0c8a03947128c2f08ba060c3a94047801a01cc061852101fe03b43228ebf024631bc5068a1118d6011c0c18c2e824703b4081c6530ebe0fac1df83931c5a3992061caa102c60942039c00d01da01cc29081630fa501ce039817909322a82039c64501fe09440398103024617c464680c31871048e6498c8b1442287461b818308c1040e63b8c79018630c206cc5cd155501ce15b889e80ab0fec1f98ca28097137c6f98752801b0694006403988620862006c04b001a29f458b80ed0d2e1cdc3a0846517960e4c23085a30a1a1d4c5e18b53179211742a38039179e)) (q (ReplayFast.packedGroup 6 0x2a3c52a8a7515562a9c5528a9f154611a40fc83cf03921b9423a8e0b14f900d602b80cb0aae156400187cf016a0dd4021807509761614023806f006a1faa05ac0b515a22ba40238aef1b6201ca05ac0b5097630b46198179067a05f205ac0fd016a03bc08d40b582f202d207ec3890b0a00d4141405781b2032c2ab85590aa2000c3e78149070a0e7c219882308fe236c0fc803504d606d41e782ad1a06120c113833f01fa175441b87310536174c65d876b069a0fac20a805718ad07fe22e8846819707fc065823700860d1201ac22f006908de1938ae918ae000c5b683c505f20cf462c41ff819612b40a4c0430a4100d60fc826b102a00d43fa40cb829229540a480cb00061f3c0e68aa1078a1bfc37e8aa91c1e2a920e6c17901b1052606580030f9e207a08dc3931102033439b8b6f0b4631ba077c393068103361e286970f461d3439b8475117a0db425b8e0c8197000c06580cd15462bb424b83c5113d033600180cb1546046c7408496819717d41ba87cf0aa6032c52a8a75155a2204231855f0e6e2a941d4837081970e4c34b80cb0f4501961ad830f0d41000e11d80650086000c06685590aae10cc23f84ad10460e442f588db002e20dc2dc860d0fa600e424140cf87aa1292066c23b00ca010c00180cd002e033c01681cd106e1f4c00c84ad01130e1411683f3011220fc08384c7174e052472086bb19de0da46884089806e12dc07784210112104a0e6c00300ca010c2568065019a08ec00c8003019e00b40ff8017107e208c1c288371a2a08b424183fb00ee1adc72084b0819b01940218003095a08ec1388003002e06540e6882311b620dc68a848307f608dc2418823029603342198d6f03e20f3c159847e839b000c0328271109e08ec00b86dd02960d2c12284330906208c46d88370fa60f3c2dc83650aee110c0e6847e84e308ec00b8003070a236c41b800f09b1033e1038613109e033c7264245869613da01cc309007108ee0328043000612b40328003104203620ffc4df006d07360d5855f07c507162f2825d0889046e0048300817302e446a410f8236044c33e848c817f07bc1a381ea811b1d54122406580061482022c35b06b20a3410b86a0806f04bc45c879c805b0a344614003805a05e401680370aa202341c480030572081c0f58045003e0d24087828b0f82062c1998754808b00b401b85570ab216ac0e28037005a023400182071dfe0e2433886d30aae0654022886900ca0f54211861a800700dc016808d0aae02fc011861d002e1ef444e80470fd6000c12840bf8aae15642d580bf0f7a0716037801d028f22742c287eb0476094205fc5ab071222742c283910c1a0a0a046c0370aae156404640b990e63492046c4bb017202343de801d04a102e6004808d0f7a008c2d58147113902361c4889d0cde1fac17d8366805b00dc2ab8559005a02340218c5b18ba318462b83c30bda318c3cc80b8811b023401680370aae1ef444e889f003a008c12885ab001206d405f8047040e07ac11386930e9d02fe1cc83af1d9a0f1a046c02d006e155c2ac808d008630b462d8c5d18c2315c1e185ed18c600ec05cc4b90cde2cb41db8c5e8077010c62e8c5b073e06d401d80b8816b010c5748c2d18ba318462b80b50bda08bc63180b98cde317a046c02d006e155c25d87bd113a0074011825107b616aa03ac7bd113a227c00e83ef0f320942016c0370ab2065403a80b9072207fc15c82071cee07ac113823d02da073401687a7079a005c00c878907e616e413886ba805b081c0f58e8f1dfe0ae4046827d002e184c402802d0c9e071405f845884fb0dd4553802b0786093471a8aa8839b15646358aa1002e184c597802d039905b6004816d0e9d08f610381eb044e39dc05c83910ab205ec44f823d04a2005c00c85ab07e616e435d86fb04e305245cf423d8712129c33783d883ff0e440ff823d07de0cf47278ac9002e125c52a423d81c62baa0ffc89f008e0fbc37e40b98aae1564634860718ea320407283c3178a125c19e8aa5047a2bbc00c83f30fb2081c5ce874703d605246778eb480eb09c40ff80b900ea00dc2ac8287104209f47128e0b04ea005c22e8475154e0f0c0e4428786fe0f3400b87890b72229213ec0b9006e156403a827104fa0e441ba817b10420a1c00b866f1df2332c1bd83c30e7a2cd437d8c8b1a261c143a4822d10261dca143c391154e0f0c71a829884fb30d42dc8b25002e0dfc547427183fe01d401b855704e22f1413a82f307f109c601b8557190a17b464380b91866156464083c300ea125c552823d07e608b433781db009600645ce41ff817201d401b81ff067a0fbc1c888e71c6a19bc57941ff806e155c03a80b9067a2bba05cc7db017201d401b8559072231c40ff801710422a820ffcc6b0cde2cbc0e6c60d18d902e605c803682fb038c57140b98aae31a203ac0370ab201d444f817d072232341e180b882fb02c401b40b986d631ea058c557113901d61c4889f0be200dc2ac8c77006e15642ab889d07220f0c71a866f050d00f61c88e34806f07fc0bc81ff008600dc419803d18ae0cf4574403d806e20cc0ff803d0fca0cf4473403d806e20cc0ff80e50086065468a8d6f01723be403a803d067a2bbc56b8ac90722040c201823500322b5201bc1ff008600dc058841d02e102c60ff803702ca) (ReplayFast.packedGroup 6 0x4fe02b8005040e04b400580fd1dfe047c0428c7a825b021402b800b000a20cc10381eb044e155c0968c60810b17c4002800b00ae081c4198eff032a155c0018e8f03d602140a08065023e089c139813f064a32943958abc8283005c12d82cb0add04fe002800b00ae20cc2ab8085040e07ac1138eff032a019408f8c7904a21ef43328c7480cb0d642628064823f058c0bc829681fb3bfc10384c50622062c0208d08810b00140058057106617bc042826d0a4102162ab817908fe319400980c280af0014005819500ae01bc04285590412008c0f581ed065a096c137818e810b015c02181410016015c021814680af00140a5808501fa015c4158c8c81fb2bd4042c5f100af015c07e81410aae00140058003023e08243f081eb03da05e4113832d010a0bbc262818d0356066437a8db915e903f6002814b01f9021604284f6825b32145558033058103f602b8c6115ea323464280fd0a69015e002814b00ad021626f8e57010a366a02bc0570282047e0058d6f104635bc2ab84dd1c1e3a4c7a98509055e1034229405780ae31d4005817908fd015e02b87bd0e121cdc4408aec81fb127439b4057800a015c2348ae90296211c62e405788d2004c002800b00061fbc1c88da507d6366c1dc83bd027e132c0a5846907d20ffc21c887d11ae047c34d404789aa08c2017c8411db22192005c005005e002c00180470a421ef400e87ca808f00bc00580050a4208f4419402f8016227c001802f001604b457a402f832e011c005c043000a015c0058c57002620cc2ab80c318d1002e0028057015a010c0e4802f000a015c10380ad000605ec00582b9106607ac298822700f61f2c00980190a3205c437d8711173d002e0028057015a03f40098043036a005c005402f800a010c072802f0959072e00b80d8805f004c002805701ca02b407e8207008600bc77c83c90206036447b847e81fb02b4103827903d60934219847f0b7220da02bc043000602d402b8af518de31841e286ff0dfa324c3f08c8480af00140a580fd000602d419d805681fb31ac07e8aea80af1c9c578402f800a039400b81b480173be44684005801600140178179097500be1c2800b800a00bc03e80570ab2002c3f583ab008d002e01780570ab2002a0c0c163107d015e0028179000a00bc03e855904760eac46d402f800a000c017805682cb05e4361402f805e155c002800302ca0f5c44e81810f7a051e037801d0046051c2d5418180260e44741416582f2010c009847f0d2e01cc256402f805e000c002805780ae2df40bc834e80af000c291403b80860d3a017c02f0026015a017c00502f2010c2568005002600bc4218482805f345441187ef0489002e2de83ba800b001461780050976001461c800316ca11a40098043185a00bc59283f31b4a0e446198557001500be0028c3900062d94234800b00062d942ab80171866007c54788491729002e002855d1876010c616822302c90016002889f00160014597800316de004c0218c570d2e13643a087370aae187c634400b802e001444f8043000a000c5508b6f18de315c3d585a2800b001400585590aae00bc00e80170b0a22742d585b90f7900be0058559000a00ea005c0050016000c0c0814f0126086c1618293063214841c4841b0b7619bc3de83bf005e1faa0c0c005000616141eb83c3069e004c6f4403b80061f3c2c283d71c01001600281810075071e6308b6d1bf231720c0c0170ab2010c001818116da01dc62e41818aae1564001817107e623440098b750b722dca0b8cb3516721c9c58540778026146201dc005001601dc01d40f98082018203bc14f0006024c0e582930632073c10d8e2b1ad217140e3403b8086000c01d8c6116da31742f68df902e21cd403b403b802e03e401d8c8b191a3454450403b808600ec12f85b90f1100ee68a8b371df208b40ed4005800a06042ac80030f9e1a142ab8559008609ac63085ed0076318a135c55700860e7c31641818ab206d2002c00b00060654002814f0126086c71582cb058637ec149857d063216d2002c043000600145ba8b6d0a6629d2002c0030f9e010c0c08005039331743938c60800b210c00281c9048b16f468a825e800b112c0028d15039314cc64540059b621cdc00282448303010c5538aab153e0f0c01785ed030106d602180d9086614cc2564035808612b2005c00b036a156401a8c331ada15c201ac00b006a00746168c2f0fae2b82005c1c918de06d401a801d18ae000c5b78aeb0ab2002c6348d6d0fc9002e0058dbb0e1107260e4801d006907260da81c90ab2000c03b80b50d2907260da8559000607245bc8b770bda34545bd41c9836a09ac01a800b0ab2072426c8017166d072668a800b09b20722135cae904d62bbc6b788e684d715641358af307220c82135cd1511cd09163848c988477208c68a8482846f010c0b8855718b506d60da889f036a011c001812d87ae04b20dac003036a2bac5b78c6f01fa31aa0dac33d0369072600b8788836b000c05a8ad115ea1c6457840d38866034c0bec017106d034e1f980d28237148c5be407d901a01f478080931c62008c43c40fd879e1c92065c5ef019503be28e8486800b001444240cb8bda2c1a05ac00f00262b4203ac1f91c2d015e34a8077077500d600180cb0ab2155c02b803500ea010c12840758bb6)))) (q (q (ReplayFast.packedGroup 6 0x79c176409587fa0ce429f8095041e0f82070c27501ba11ac23680f701bf01a426b84871045026601580dd08da04bc04c8e5d01ee03e419a4099823e000c606802b04ea0374235846d025e081c02284b709ae01a4051806300d6026445884bd00a61f9a04cc2d101320e12015c11f04ea0374235846d008604bc01580df020a01a407b80e10422081c10b815911620cc4176415981b6056416a87e681c30374097811f01be041406f846b08da01a407b8275008600ac0c687e71a5a0b1c09782bb032203841a988e48323092408a418d81e6036c458830f02fa060e100831a82fb0c3c3b382ec81bf010c015827508d611b4097817d041e087401b866909ae11440c3806304fe19b406f8159066222c206fc215043a083c1768051116203cc06f87e7058e05fe312882282fb09d43fb8e5d0d120f440c383551c72135c0ad82b4823f003400d811f020e086c1aa8688823f009400d800d04ea0374235846d025e041403480f7040e085c0be835306563494699838f035215b441140f78fee10f472e40dd81ba047c07840dd81ba04bc1038d09015a39742a684c081bb396c28b82c5025e03743fb8e5d02e210f408a831308ad037609780f701ba007c21440dd81ee04bc06e80250851037607b8517008600ac06e845681ef389472d8315006e135c25b81f10a2e04bc00d8017003200fc07b8063077e061c0be83550442000c60683b10e9a1a6425e88b105a2078c1c2417d85da03b20b8c0db025e1fdc0aa807900ce347c1aa871482cf059c00b82f482db04bc03182771cb90536097879d1162147c272854309f613f428b806301b600fc17a411f9cb6145c16281dd1a5a0c3422a4045823e00dc2ab814d008905962f78c1682ab00fc3fb414d826e0d641a88169051a03e40c540f183ba04bc72d851706a20c3418b80f101d90466097832b054e0afc15d87e681930024064411382f23032076c11901da044a060c28b0181026e04d8149890a2f620a3c5490c7e05420a0ced103ae0142083c5591a520534083818e827f1754133412d8246169c5a2412381d220da08fc02d006d03a6074811d80862cb2074c789023a003407481e502f22cdc00d8a6b165e0b4c07e411d96420436001800701a9041e2ac810c81d70b141648190811707043ea8d2903520aa40c8403b8116127c01d81ef1d8603aa045c17f00760744045403b84961554101820d007607b2075c331040607440758639020d004600180108237055416f82e4821b05bc0a68d7c820f0d8c33f41038306388a07ec3f11245026e04d8021056d026e04d80cb982e010c178409b982a302c0738c0d013607cc544409b8f6600540738c0d182a302c06580fd060e30442bf8391077e0f1441a8adf01362c8207ecc0b01ce303460983c3002a233c00b8b2081cf305c2f88c0f01a705e42f78c1a819f36a4107886909421fdc27c40cb82f602de1588796816b21641e781fb0f02167a054c4810651027e62885ef189902260448007029200ca044c003037200ce01980b50066000c5f34057825e12ac26f844e8067022402b8015000e208c2908033013e00e424180a9106e0fec05b883f0c4e1a2c23a845708b6117423584b709aa08ac0bb821301b2028c067801900c607c45d3811d021902de26f812f095608a2054c0071046148401c8483045e005c1b080d8813f001c2908823002a046c04f8837045a02a441f8629117e0aac0d982eb060e11fa054c4df08b21224073845a813f001c00a8001016e072a019c057000e208c044801511b607d404f8033106e0ed46db828f08fe1c04140855f03fa0f3c69784328067001c00b803301b1027e02b800711b6148404481810af2326c1ce8b7c8067001c46d81b1006620c4241408980ae005400387d3013e034c06c8089107e02a40be4089800e148441181df0196236c0978019002e08a441b84b709ae08b4044858906a20b440b388b081a7001c2908823002a12441c988f3060a14cc24183eb0dea1ddc21985651e36094c23f40cb800e07d41e282a1123a3ce423f848301b23c6c06940a987e6041a04fc057000e1f4c2908015013e20dc11683f3000a040c34c847f0efe10cc2aa80a8813f148400b842d01b1015e0018122806706c400180110b7a3c1c01983bf0dd63ce40ec81f700ad019603c809f104e045202bc06502d6345402b40b5800e12b2054c22d0006035400381df032a0a543e9882304760fcc68a83a704ae09745be8c9b051223ea042c0070a4101be001821e80cb032c2784057960217bc57f403b847e082a005c3f3079100161f987410e9a23743cd400380060014005803a800b002c001805716da0014037820703da0654032811f0016000c1a740659066155c10381ed01fa0192037c00b000617ec00280ad0016000c5ba8005040e002c037855703d6089c0018b6f16e22dcc2dc816d072e2c2a037c0050006210476c8293061a02a202bc00b00062de42f880570016000c0b28b7080af015c001800b16f1015e005800300ae2db42f885570ab2002c001806f15a62e042f58b7e80df002c0018b71067a2b4202bc00b00062db4005800316de002c0018ad1016a0f14001800b0bda2dec68a86ff16ed002e0028003032a002c02b82071d1e07ac042806f0046096c165836e810b001402b88330aae02140968019027e318464285371745) (q (ReplayFast.packedGroup 6 0x12142c3803e8063000c018403f800600fa024c0491a72110478482b11c160094249804d1c4a041c23586790929013e0df818e809b348478482bc8093156415840279c4a382c2518559004e086c0a78edf059611cc09a8292808b000c60b800305e1010677b858a806f3c24411402d9a2a1e52015c0891815008e02780230fee03dc015802d006e1f9c02281551162160c055804906a60102024c03700461f9c0aa87f7025e011407b804f005622c42c180ab003e14aa01bc02b009e00dc01180f7005a397427e80690a3e22c40138048805b008c01385430a7a07540268053116216bc01687630d11014e01581d5004e013c024404d8056008c0ea8027009e1154024c7df09d500de015804f0f3a0c3401b402b804600ac024864f08a901260118e5d077e009c158802b09c6043460684b707621d1439780d501e211746cc402b825e04540158045804603dc72e87f71cb61f9c0ea850302aa01a40af815b01560d7c68f402b8f3a0b84013804503ba1e7417382e1025e0454013829100463974281802b06be1a24237853d0ec501160978115004601e43fb403f81122f7a011c04f00460d4401f879d05ce00da020c017003e347a01fc12f0082150c2a284fb09fa145c031803f025e0bd400f8e868083008c016c35306a2009c015829102e9008e027812f004600b4076830f05da14a4016812f004600ac0278027056207c407682d1061e0bb40868049077e303402084b70c8614f429d804507c2085423787a480930114011802b025e00b4076830f009e0bb40318e87007e145c03d846f0a7a193c3214045804600ac01382b1025e00b4076830f009e0bb408682d103e2151429f85490c8612dc2718c0d00820efc03180a300ad01064008c06805b008c00c802d008a0c5c02040458032009c01180d503e200ac097804505020124079851708ba143c23785491d0e0efc6a54049804e0a44022c02d0083036c3f3402d809e04bc4588115061e193c1764023803e04bc0118115009e005c458864f0a55008e00b812f00460194024402382be00ac097802308de059a011c041004e0ac400b802d10ae0c54097804502e60b1c0ee84a90046012603c80628047005c01181f100560efc2d4859104da009c01587bd113a09442e58484808b009c027812f00b901060af802b004e00b418a8017009e04bc01b84e5010638c402e402d803e005c015812f005a01940ba402d825e018c72d802b03aa11bc27d80790229009e027802b025e009c00b802d0f3a04540ae81570a56010410881690f4a0a2c0ea846f00f2140c0314041805a1e740978027022a0574027801702ae14ac170802b1cba37740328051051605d2016c02d09b6014a016c02b005a134c290402d805a39740138049013a0114020802b09ca01a40ea828b00da10140b4402d804e012404e80450082005c01584fd1a560134272802d1dbe1022024c045008204bc0308063043613f41f04045804e005c015812f0a8a152400f8056808301040138021009e04bc08a80450106194a020c02b09c61482013c053025e009c02f8062804f009c00c812f008214ec27e8642808301041088027005605d4145804880bf01041088027025e00fc060804980da12cc4584041804e006409787f71cba03dc0aa86130082028428b818f00da01ec4558d2a804f04bc02f806b0a86152474380270c86138c1f0821b012601243fb4027825e01ac2a48e870a86017c015802700fe0e1c3fb8877031e34ac329826d084501ae02f812f00d601fc1c38e5d01ee01a428184fd0a2e05c408a407f81e60a2c3f3406b805604bc17a88eb0c85017e015812f0a7614f426d811502b6015e23782f4809f015c015812f00be01ac28b8053009e369c72182e90f3a22c4269807f08de018c2a483e080f714ec27d864280d7015c015806b002e055407a80af01fe060c0a6406b80be015c015812f00d6083c03d804f020a190c272831d0a1e0bd203dc06b040200ac02982e906061e7416284d302e901ae02f8057025e1fdc72e80f700ca0f8471c807b07a101962a1850305e9017e032802500bd019600c8057005604bc28b8065041e007c287847d08dd019628b801900ae1fdc72e80f70a060f8471c801f07a1017e02f8057025e03cc03282e905ba01440b68201050a03dc6ee80cf07c213f406d811480cb036c458405f85c6051202bc05f00a71484015c12f0056137c02b811501060ef2015c12f01ba1174236846b0056008400b801f00ca018403181f1077e014c0af818700d61e74168808100ba000c13483730e661c140f18c06810301ac3ce812f01ba11b4235802b00ca018c029815f00d210ec0ae808101060ba4340812b0ba501ae09780dd08da11ac015806500c6014c0af818702ba02040308021003e005c2708451022207bc08c812f00ba05a414587e701d60b342a8817e80bb09641bb4053825e0374236846b005601940318061003e005c4588899022a1b0404381e7065a14aa015c0dd08d611b409782750056014c03180a301bd014e06e802b00320384235809904ea0174029806b04ea025418788ba812b04bc3ce80ed09ae0d441aa8187044101ae01580dd04ea0264070805d00a611b408f8019012a083c1f0853f065e07ba029c46b025e22c408a830f09ae01ac0c3817d04020de405e8052812b0254458830f065a) (ReplayFast.packedGroup 6 0x38ac00180730ad21e5a039c06500be010c0378091086e1f9403983cd092215aa039caab0922324a037c0030f2d019602f8e2b0ab2000c784856500ca01f4606806995123054008826909210196001819b02f2000c6068a89182a1244008405f8562010c03480d500be01940a48bd90d2e3c6c0398bdc80bf0354005804301122f8424280171e36017c0618be280d301a400380b680d3001c1588307002a00440618c1080c30e14044806280b7305c024c5ef004d011e005838480770084091403380360c240b1803908ee1ae402d402f83f20f3c0c2859d071604fa015c04107cd009e0138c0c8033302c54480c9182500460058043005630b2005c0090022001c00c800b08650066021802f18c20024008800710460064183804908fd00be0048011000e208c00c80430bde31940058c91060e0124644400b803214640054019802a0046004800301aa005c00c84190022002c5438add0726033200cc0090006035400b8011090a09340058e39150e069424d8bee80230024001850480170024001806900de002c06a80a70909002e0378009002201a4030800b090600540e980d9002e006441b868b0961002e0378009002201a400a81d301b20064004806f002201a4019801503a60364024847f007610cc03085bd043212dc0b186950d2e040c34886eb0dea1e0439b838b071a1b5c085800b005e236c17b8ec303f60f3c42380b51e96089c2ce85ff035a06bc0ce8d0d053a2e8a005c565043213540048011032a0c2402380a908ee243c31b85610eaa3bb41df82a7077207441ae800a806700cc037c00900de001c3e9406f8012000c5f440698086315c00480110069012630c8008806701bc004402f8012004400182251135002e31e859080130024005802f03de069c2a9402f801601e40408009003601240178025005200cc041810903ce01fc3ea808b0ad21f14034407f801201e4005807e8107002c0248079082e064a040c021001101a634b874100d101ee21f85e680d33be421b83a306f5002e004801b0122002c01480790ab2012401986970e6e1f940e3838910420f32005c009003600a403c855900420124019800b0b561ef444f825107e60324192822a801701e40048033009200842ac80290036002c2ab866f00f61f2c034407b801200cc03c80210ab200a400d800b0012006c02480790f96024419e851902d5002e29087d301b220dc048800b07a61482034caeb18d631a462b8ef9079e1322026cab7156229b45598ab50a2a1f42024c07900122304024801b040e008c0108067026e01a4145804d113501a603c82070012062c747816e80930024010807b00d201241c48081001201e401981b7004a0b8c3398127021d0206004856d00f200a448588c1004a02041028825024a0234062408180f200240c581c10a9d01ee0048025001201e4034890b009201ec1ac8d2911aa0afc0148125071101ee004801b00d201240198d2501720c7c188813b04ca1482034c07900920a2c004804d0a4101260048079118201241ca80790012009400d8049036e021c2ab85510296008402188c100660204034804d06b2070406385ad11aa062c23582bf0352091c0f3807b10a101a604080790012009400d8049036e021c2ab814b00422304019808300d1021e2368de70a0210a2041c381048e1afa040c079001201240db85570aa2052c00d80250042230401980e5026201a41c0824700a205bc0f787d50352045c74d845a80d3010c1d2807b104603bc034846b121e120448c84b4809301e4004802500360d441a98243009201fe0268036809301240f58189017101ee1f280a5074a071203cc2b10011010602085570386158c13d8893028e37fa035c5490c7d01062ab80411dee224c0a84065802e0cda004c7b30086302c03c806b00ca2c847ab83930012130c60b85ef0c9e306a03cc065164201b600b8a8880cb00cc60683f300ca01b419e88d100663034009866b159e2d7c05685b916c101b60358033181a383c2ab866b11a101960198c0d07e601ac0368e0f11a2155c00a806480db00cc6068c1707e60f2403585ef1836234400a8065182216e45448c130ab20342035cc170086026c3ca8033181a0cf460a806b182602b456f406b806630341e1803d1ade3042032c337002e0352023c04702ee123a019c03301cd018e0b28c1a806700cc15840418382158c020406183021482024c049017d017e00a84d080bb000c606405784660fc436a8dcb06d21d6a029c031000e0e12026c8c10235012610281e8807f2e4c0448b94806700cc0bc803e806700cc01b403f888200ce019801b0aae00fc0bc804d08fe0244024404d807e05e401a403f816200cc00d8091007e01261c88102807f00fc019802918c100fe2f8803300523162019c00301cd009e0bc8c1a803b00cc013801d1ade11c43cb4033803a155415880271ada1e5a018c00300662f7a013c10d000e000c00e855501122f7c2c38485119a2f9a00ec0270092001c01f86cf003a00c40448bed17d22a1c5ef8e4310d62b72024c0270092032a01fc027009204340654031804e010c02480030836216a013c049006205e401f8c0b181a01345eb8027067a2b7a026cc110722138400a84c2807f00c40728007007d00c6024804d1816000c00385a50061013602680490f6501360018007021a))) (q (q (ReplayFast.packedGroup 6 0x3c0028025002a006c000802b038206fc33d805107063a62015c00f004a001400a800d0ad2006c00081390072010c07780190352093c12081a10aae19bc1d184e908b202440594001801e001400a800d0f1e19ec00c80ef008600ac0e081bf02de19bc0b487cf07460004397802f06e200cc22e84e908b100be00a8545027a3a24296402b802a003400c800f000a15a40d4824100560c5c14982c70c4a06f40a18d150312019a015c0050ad206a4113800f004a03ec00a800d0cf6062c3e781f102d21a5416787070c7607841cd81bd006601e2011c2a30cc60f7a00cc02102c60054011801d0086006462e8c5700ee2db200cc00f000a00ac0b1801d0cde10cc00c87d28057006c00780050cde036200cc0c9106d0056010800f0c1600142de801d0086003400d8015046e31745748101153d0056006878f003a005457780271901005600d82350185003e0218437104605e401080e900361f941f983c9079900160178035000a05ec1588113000a0054017803d003a05ec1588c1303ee00ec60a4005801e00f400e800b02c200640158035006e03a40bc8004806f00f401a802f003a05e40108c13182a30341e180fd00d90066007803d001635bc0b04005807a002c0b08015005e003c00e8043182a303411980050d3207844078018806b00bc01a801b00c500d601a8015005e003c5548a8905620f9c01081f101221d6c5354035807a0e4c0258483002a00f400782b107ce00840f886d5106d00560178015001e00f400e800b186a30dc603801b05622a3c0dd822700420094592805f01920fec0488393185e33742b98bb6805f002c021808900a5005601e802f090a00d400e8015006e304c02085191819010601a800b02f2018201bc03d005e12140058070805f000c01a800f007a002c6038037005e073c54482690922016a017c0350006305c3ca800f0aae00d401e8003003a002c6038037182e063c0f880430abe0e84090845b0bde306c26e802f0077015c091801700d100d601d803d0562003c00e80350546070c2ab82a507960124020800b07ce07c436a838b04ce05042f18dfe809300f400e8c8b004e2bca020c03d003a002c61a806515c100f6008800f003600f40218c5f05620f9c01081f101221d6c08e40358562070c2ab85630082013c74a82bb04f600d403585e6806b09ec03d858e801f003c0218049009a316c0218c5f003a31742eb8021023a08cc01a817918ae3be4787404d801e0042024c00f007b010c0058c2c805f303402e80070a95003e017800f001630ca007c02f0112003c608401381a6305a007c00f005e00845998c83004a2e740098b7300462f14283877c8027004c1f6839300362a92007c00f005e2bba01bc089182900be1c8802f001600dc0248003182e00840968577009a00f4620404d8722002c0bc8385090608cc3e8403d872215dc02a803d1945012624282b10016016460b4037805e00dc242804d056201240058058809b0e4400583c30aee02ec2bf873509fe0134038c19500b3001c030404d809a005c554404d856e2c8201bc821006d00f611980d6806f00bc01e8391009a15dc01b8b36809b00bc02c803d003a002c021801b00e207345498a6d04660132038cab702f217bc5614059807a000c1c88b210aee034c02e403d8006008460a8049006f0f0c01e402f803a320400e800b186a00bc01b801d1916008459a8233097e338a01bc00300f900be00e82b1006e304a007c059004e00bc007801d19022f1c645807109be006c2768aa680e3003c16b889118d5016602c802700f901660138037803a002c0448c34804f01940fc8037079e00bc00785ef004e065403983730a261ccc35687050ee237dc02c81530df21c5c130842f06160c8c16d871d0e361af4389859300e2025c11c85bf0bb101c62178dc700e21324047407383f20f3c00785ff08ce11a413187170f021e0c357869900b21be417e83230d3e04a2013c065004e00dc2f7808918361e5433783f71829009e03280370bde02240134065805e01cc25b8065001e002c3dd83c1070901ce0ff845880cb002c03284df185d01960058bc109ba238a01bc037001630e201bc3cf005e003c0fc8847006e016435787810e2e13cc38381530df20c8c17f82550cc2165c3d84037801e00dc38b86950f0100de01b8185033e1ee42c9869d079e125c007838d0722019470a8df680cb33e40fc815304c2025c34a8dc70f021efc2ce4037801e191c03a402f80ca01fc0398037001e00741588c9110b2030c3c0802f191101fe0328073001e0074158885901861e0403f878f190101fe00788470a3200bc22e854718d1019603f8073006e02240328c1a80ff01cc044807d803a304a039c07302f2003c03cc01d001630d428c8c2e80e700dc0058c3c80cb0f3c0078de9067a11742a38c0c80bf002c5ca40378c8a002c1c282d90112003c00e85810ab6030c0f881f919022fbc1f38c12803b017c1588559003a00da02fc01d0097002c030401d80ca006c02f80030f2e017c001801d09ba12dc03980651c5615946068c11182a00441f883b30e8e005c65d8ce301d1007602f80651c56000c00e800b182e01e403e8017181a03a43ca85650912301c5da8c150022012c01f407980be000c0398c1115be038c008407380be000c23883070f2d01960bc806500be) (ReplayFast.packedGroup 4 0x1ca2001c0010006002c042800880070004005800900062fac005800900061722005c0010975001e00087b2800b1ef4000c005000e00040868046800b0224000c001003a304c000800b181a16c4002400b8002004a002c00701aa000c000805b001a000400380d500062c8400e8c170bde17b460d800f000a30ac0058b62800b19bc002400f800e03540018001000a010c3378c1c801b001c06a800d000201ba006c0010006007460980030002001460b80071642010c0078c0b007230342dc8c110aae00b2005c7d9198e37e2003c0150022000c005800d000e005c0218be1004e2b6a003c011000e005402340178022002c00e8003002e02245f24017802200740058015000e027a00ac0890023000400e8c13001a003e0008adf004e0042006c001003a002c00b800d001e0064001801f00ba00fc60983c30029006600680010f2e003409983dc802b00040088c19151211ec324400f82f2208c006c001001a0eb402d800d000a00e400b800e801b0034000805d0006005c000801d182609a428c400f811200040058043002200c461c834316c9003600b8001003a069403c808908163032000c0210002068c00d8019001e005400680010cc6008c18b818a8033006c0078015000a00e4012800101de006409c866f09d2188422d4001801a)) (q (ReplayFast.packedGroup 1 0x400d83890ada38ac006400f8052002a006c00d001d0046010800a801f00042c2400d80020244128839301920d5c44f400b8012000402240098002) (ReplayFast.packedGroup 0 0x10112000a000c007056205ec004800b0022003c00280010b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26308 : (runProg 6 (evenMask 217) (s26308,get4 s26308 0) p26308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h25 h34 h50 h57 h67 h89 h98 h117 h122 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s26308 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4868,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1124,(R Z6482 u122 122),Z1124,Z1124⟩,⟨Z2002,(R Z7564 u122 122),Z2002,Z2002⟩,(R u57 Z2953 57)⟩,⟨⟨(R u67 Z343 67),Z5160,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1307,Z6789,Z1307,Z1307⟩,⟨Z2218,(R (R Z7718 u25 25) u89 89),Z2218,Z2218⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z621,Z5551,Z621,Z621⟩,⟨(R u32 Z1530 32),Z7033,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2378 112),Z3517⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z6127 u25 25) u89 89),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1796,Z7267,Z1796,Z1796⟩,Z2670,Z3816⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4996,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1143,(R (R Z6519 u25 25) u89 89),Z1143,Z1143⟩,⟨Z2027,Z7610,Z2027,Z2027⟩,(R u127 Z3044 127)⟩,⟨⟨Z391,Z5229,Z391,Z391⟩,⟨(R Z1383 u25 25),(R (R Z6831 u25 25) u89 89),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2261 48),Z7803,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨Z677,Z5745,Z677,Z677⟩,⟨(R u32 Z1573 32),(R (R Z7096 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2432 112),Z3614⟩,⟨⟨(R u67 Z968 67),Z6198,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1865 u98 98),(R (R Z7349 u25 25) u89 89),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2771,Z3859⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5068,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1181,Z6630,Z1181,Z1181⟩,⟨(R u112 Z2074 112),(R Z7664 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5266,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),Z6867,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2311,Z3412⟩,⟨⟨Z719,Z5982,Z719,Z719⟩,⟨(R u32 Z1628 32),Z7152,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2476 112),Z3651⟩,⟨⟨Z1017,Z6290,Z1017,Z1017⟩,⟨(R u34 Z1929 34),(R (R Z7436 u25 25) u89 89),(R u34 Z1929 34),(R u34 Z1929 34)⟩,(R (R Z2810 u51 51) u53 53),Z4734⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5110,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1209 32),(R Z6728 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u34 Z2144 34),(R (R (R Z7702 u25 25) u89 89) u122 122),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3181⟩,⟨⟨(R u67 Z556 67),Z5353,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1502,(R (R Z6971 u25 25) u89 89),Z1502,Z1502⟩,Z2340,Z3456⟩,⟨⟨Z772,Z6046,Z772,Z772⟩,⟨(R u96 Z1653 96),Z7222,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2604 113),Z3733⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6394,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1971 u98 98),Z7503,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2878,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4904,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1128,(R (R Z6498 u25 25) u89 89),Z1128,Z1128⟩,⟨Z2009,Z7571,Z2009,Z2009⟩,Z2965⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨Z1327,(R (R Z6807 u25 25) u89 89),Z1327,Z1327⟩,⟨Z2229,(R (R Z7722 u25 25) u89 89),Z2229,Z2229⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5564,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z7041,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2388 112),Z3525⟩,⟨⟨Z927,Z6146,Z927,Z927⟩,⟨(R Z1812 u97 97),(R Z7284 u122 122),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2674,Z3823⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5029,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1151,(R (R Z6529 u25 25) u89 89),Z1151,Z1151⟩,⟨(R u48 Z2039 48),Z7618,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3054⟩,⟨⟨Z403,Z5242,Z403,Z403⟩,⟨(R Z1409 u89 89),(R (R Z6835 u25 25) u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2279 112),(R Z7824 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3359⟩,⟨⟨Z694,Z5891,Z694,Z694⟩,⟨(R u32 Z1580 32),Z7112,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2436 112),Z3618⟩,⟨⟨(R Z984 u81 81),Z6214,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1869,(R Z7380 u122 122),Z1869,Z1869⟩,Z2776,Z3863⟩⟩,⟨⟨⟨Z258,Z5077,Z258,Z258⟩,⟨Z1188,(R Z6678 u122 122),Z1188,Z1188⟩,⟨(R u57 Z2086 57),Z7676,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3115⟩,⟨⟨(R Z511 u66 66),Z5277,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1456 96),(R (R Z6890 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2318,Z3430⟩,⟨⟨Z735,Z5994,Z735,Z735⟩,⟨(R u32 Z1633 32),(R Z7167 u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2481 112),Z3665⟩,⟨⟨Z1028,Z6314,Z1028,Z1028⟩,⟨(R u34 Z1936 34),(R (R Z7440 u25 25) u89 89),(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u127 Z2822 127),Z4751⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5133,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1218 32),Z6736,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2156 34),(R (R Z7706 u25 25) u89 89),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z586,Z5374,Z586,Z586⟩,⟨Z1512,(R (R Z6983 u25 25) u89 89),Z1512,Z1512⟩,Z2345,Z3489⟩,⟨⟨Z777,Z6066,Z777,Z777⟩,⟨(R u34 Z1725 34),Z7234,(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R u113 Z2614 113),Z3760⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6418,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1976 u98 98),(R (R Z7514 u25 25) u89 89),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R Z2891 u128 128),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4926,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,(R (R Z6503 u25 25) u89 89),Z1133,Z1133⟩,⟨Z2017,(R (R Z7582 u25 25) u89 89),Z2017,Z2017⟩,(R u57 Z3015 57)⟩,⟨⟨Z372,Z5198,Z372,Z372⟩,⟨(R (R Z1355 u89 89) u122 122),Z6820,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2238,(R (R Z7726 u25 25) u89 89),Z2238,Z2238⟩,Z3323⟩,⟨⟨Z660,Z5666,Z660,Z660⟩,⟨(R u96 Z1548 96),Z7049,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2403 48),Z3534⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6162,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u34 Z1821 34),Z7316,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2679,Z3828⟩⟩,⟨⟨⟨Z158,Z5060,Z158,Z158⟩,⟨Z1162,Z6578,Z1162,Z1162⟩,⟨(R u112 Z2058 112),(R (R Z7636 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3075⟩,⟨⟨Z470,Z5258,Z470,Z470⟩,⟨(R u32 Z1425 32),Z6848,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7849 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3380⟩,⟨⟨Z704,(R Z5943 u122 122),Z704,Z704⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z7121 u25 25) u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u48 Z2461 48),Z3633⟩,⟨⟨Z992,Z6246,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7408 u122 122),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2780,Z3873⟩⟩,⟨⟨⟨Z265,Z5093,Z265,Z265⟩,⟨Z1193,Z6717,Z1193,Z1193⟩,⟨Z2110,Z7681,Z2110,Z2110⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z522,Z5289,Z522,Z522⟩,⟨Z1466,(R (R Z6906 u25 25) u89 89),Z1466,Z1466⟩,Z2329,Z3437⟩,⟨⟨Z739,Z6014,Z739,Z739⟩,⟨(R u96 Z1643 96),(R Z7185 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2506 113),Z3677⟩,⟨⟨Z1035,(R Z6338 u122 122),Z1035,Z1035⟩,⟨Z1948,Z7469,Z1948,Z1948⟩,(R u127 Z2833 127),Z4761⟩⟩,⟨⟨⟨Z310,Z5141,Z310,Z310⟩,⟨(R u96 Z1235 96),Z6742,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2184 u98 98),(R (R Z7710 u25 25) u89 89),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u127 Z3249 127)⟩,⟨⟨Z593,Z5380,Z593,Z593⟩,⟨Z1516,(R (R Z6987 u25 25) u89 89),Z1516,Z1516⟩,(R u48 Z2352 48),Z3500⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6090 u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R Z7241 u25 25) u89 89),(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,Z2628,Z3764⟩,⟨⟨Z1095,Z6446,Z1095,Z1095⟩,⟨Z1989,(R (R Z7518 u25 25) u89 89),Z1989,Z1989⟩,(R u57 (R u49 Z2901 49) 57),Z4818⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4932,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1139,(R (R Z6510 u25 25) u89 89),Z1139,Z1139⟩,⟨Z2022,(R (R Z7586 u25 25) u89 89),Z2022,Z2022⟩,Z3034⟩,⟨⟨Z379,Z5217,Z379,Z379⟩,⟨(R Z1359 u122 122),Z6824,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2247 48),(R (R (R Z7730 u25 25) u89 89) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3328⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5727,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z7075,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2428 112),Z3589⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6178,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1834 34),(R (R Z7345 u25 25) u89 89),(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2749,Z3832⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5064,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1173,Z6606,Z1173,Z1173⟩,⟨(R u112 Z2067 112),(R (R (R Z7640 u25 25) u89 89) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3087⟩,⟨⟨Z478,Z5262,Z478,Z478⟩,⟨(R u32 Z1432 32),(R Z6860 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2300,Z3394⟩,⟨⟨Z715,Z5966,Z715,Z715⟩,⟨(R u96 Z1606 96),(R (R (R Z7125 u25 25) u89 89) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2471 48),Z3642⟩,⟨⟨Z1005,Z6274,Z1005,Z1005⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7427,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R Z2784 u117 117),Z3877⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5103,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1198,Z6724,Z1198,Z1198⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7698 u25 25) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3165⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5304,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1486,Z6939,Z1486,Z1486⟩,Z2335,Z3447⟩,⟨⟨Z762,Z6030,Z762,Z762⟩,⟨(R u96 Z1648 96),Z7208,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2555 113),Z3706⟩,⟨⟨Z1039,Z6366,Z1039,Z1039⟩,⟨Z1959,Z7492,Z1959,Z1959⟩,Z2864,Z4770⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5145,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1242 96),(R Z6761 u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,(R (R Z7714 u25 25) u89 89),Z2204,Z2204⟩,(R u127 Z3253 127)⟩,⟨⟨Z607,Z5466,Z607,Z607⟩,⟨(R u32 Z1520 32),(R (R Z6991 u25 25) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2364 48),Z3510⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6118,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z7245 u25 25) u89 89) u122 122),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z2651 u50 50) u51 51),Z3800⟩,⟨⟨Z1105,Z6466,Z1105,Z1105⟩,⟨Z1995,Z7531,Z1995,Z1995⟩,(R u57 (R Z2916 u25 25) 57),Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,Z6486,Z1125,Z1125⟩,⟨Z2004,(R Z7565 u122 122),Z2004,Z2004⟩,(R u57 Z2956 57)⟩,⟨⟨(R u67 Z344 67),Z5167,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1322,Z6793,Z1322,Z1322⟩,⟨Z2223,(R (R Z7719 u25 25) u89 89),Z2223,Z2223⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z622,Z5559,Z622,Z622⟩,⟨(R u32 Z1531 32),(R Z7034 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2385 112),Z3519⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6134,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1797,Z7272,Z1797,Z1797⟩,Z2671,Z3817⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5007,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1145,(R (R (R Z6522 u25 25) u89 89) u122 122),Z1145,Z1145⟩,⟨Z2028,Z7613,Z2028,Z2028⟩,Z3045⟩,⟨⟨Z392,Z5230,Z392,Z392⟩,⟨Z1395,(R (R Z6832 u25 25) u89 89),Z1395,Z1395⟩,⟨(R u112 Z2269 112),(R Z7812 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3351⟩,⟨⟨Z678,Z5875,Z678,Z678⟩,⟨(R u32 Z1574 32),Z7100,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u127 (R u112 Z2433 112) 127),Z3615⟩,⟨⟨(R u67 Z970 67),Z6202,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1866 u98 98),(R (R (R Z7350 u25 25) u89 89) u122 122),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2773,Z3860⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5069,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1185,Z6638,Z1185,Z1185⟩,⟨(R u112 Z2076 112),(R Z7670 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5269,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),Z6880,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2313,Z3417⟩,⟨⟨Z720,(R (R Z5985 u25 25) u89 89),Z720,Z720⟩,⟨(R u32 Z1629 32),Z7153,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2477 112),Z3658⟩,⟨⟨Z1019,Z6298,Z1019,Z1019⟩,⟨(R u34 Z1930 34),(R (R Z7437 u25 25) u89 89),(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R (R (R Z2813 u51 51) u53 53) u63 63),Z4737⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5116,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z6729,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u34 Z2145 34),(R (R Z7703 u25 25) u89 89),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3182⟩,⟨⟨(R Z561 u73 73),Z5357,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1506,Z6974,Z1506,Z1506⟩,Z2341,Z3460⟩,⟨⟨Z773,Z6050,Z773,Z773⟩,⟨(R u96 Z1655 96),Z7225,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2605 113),Z3756⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6402,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1972 u98 98),Z7506,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2885,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4910,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z6499 u25 25) u89 89),Z1129,Z1129⟩,⟨Z2014,(R (R Z7579 u25 25) u89 89),Z2014,Z2014⟩,Z2999⟩,⟨⟨Z354,Z5184,Z354,Z354⟩,⟨Z1347,Z6810,Z1347,Z1347⟩,⟨Z2230,(R (R Z7723 u25 25) u89 89),Z2230,Z2230⟩,Z3317⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5603,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z7042 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2389 112),Z3528⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6150,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1818,Z7285,Z1818,Z1818⟩,Z2676,Z3824⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5057,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1154,(R (R Z6530 u25 25) u89 89),Z1154,Z1154⟩,⟨(R u48 Z2045 48),Z7625,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3055⟩,⟨⟨Z404,Z5247,Z404,Z404⟩,⟨Z1411,(R (R (R Z6836 u25 25) u89 89) u122 122),Z1411,Z1411⟩,⟨(R u112 Z2280 112),Z7825,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3372⟩,⟨⟨Z695,Z5903,Z695,Z695⟩,⟨(R u96 Z1599 96),(R Z7115 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u127 (R u112 Z2437 112) 127),Z3619⟩,⟨⟨Z989,Z6230,Z989,Z989⟩,⟨(R Z1870 u98 98),Z7381,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2777,Z3864⟩⟩,⟨⟨⟨Z261,Z5078,Z261,Z261⟩,⟨Z1189,Z6686,Z1189,Z1189⟩,⟨(R u57 Z2089 57),Z7678,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3124 57)⟩,⟨⟨Z512,Z5280,Z512,Z512⟩,⟨(R u96 Z1457 96),Z6894,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2326,Z3433⟩,⟨⟨Z736,Z5998,Z736,Z736⟩,⟨(R u32 Z1636 32),Z7168,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2483 112),Z3668⟩,⟨⟨Z1029,Z6318,Z1029,Z1029⟩,⟨(R u34 Z1937 34),(R (R (R Z7441 u25 25) u89 89) u122 122),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2823,Z4754⟩⟩,⟨⟨⟨Z300,Z5138,Z300,Z300⟩,⟨(R u32 Z1221 32),(R (R Z6737 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2166,(R (R Z7707 u25 25) u89 89),Z2166,Z2166⟩,(R Z3208 u128 128)⟩,⟨⟨Z588,Z5375,Z588,Z588⟩,⟨(R Z1513 u89 89),(R (R Z6984 u25 25) u89 89),(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R u48 Z2349 48),Z3495⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6074,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R Z7235 u122 122),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,(R u113 Z2615 113),Z3761⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z6422,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1977,(R (R Z7515 u25 25) u89 89),Z1977,Z1977⟩,(R Z2892 u128 128),Z4805⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4927,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1134,(R (R Z6505 u25 25) u89 89),Z1134,Z1134⟩,⟨Z2018,(R (R Z7583 u25 25) u89 89),Z2018,Z2018⟩,(R u127 Z3030 127)⟩,⟨⟨Z374,Z5203,Z374,Z374⟩,⟨(R (R Z1356 u89 89) u122 122),Z6821,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2239,(R (R (R Z7727 u25 25) u89 89) u122 122),Z2239,Z2239⟩,Z3325⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5695,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),(R Z7050 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2405 48),Z3540⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6166,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u34 Z1822 34),(R (R Z7321 u25 25) u89 89),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2680,Z3829⟩⟩,⟨⟨⟨Z159,Z5061,Z159,Z159⟩,⟨Z1164,Z6586,Z1164,Z1164⟩,⟨(R u112 Z2061 112),(R (R Z7637 u25 25) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3077⟩,⟨⟨Z471,Z5259,Z471,Z471⟩,⟨(R u32 Z1426 32),Z6857,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2287 112),Z3384⟩,⟨⟨Z706,Z5954,Z706,Z706⟩,⟨(R u96 Z1603 96),(R (R Z7122 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2462 48),Z3635⟩,⟨⟨Z993,(R (R Z6250 u25 25) u89 89),Z993,Z993⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7410,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R Z2781 u117 117),Z3874⟩⟩,⟨⟨⟨Z267,Z5095,Z267,Z267⟩,⟨Z1195,Z6719,Z1195,Z1195⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7682 u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3158⟩,⟨⟨Z531,Z5290,Z531,Z531⟩,⟨Z1476,Z6909,Z1476,Z1476⟩,Z2331,Z3439⟩,⟨⟨Z740,(R Z6018 u122 122),Z740,Z740⟩,⟨(R u96 Z1644 96),(R (R Z7191 u25 25) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3679⟩,⟨⟨Z1036,Z6350,Z1036,Z1036⟩,⟨Z1953,(R Z7471 u122 122),Z1953,Z1953⟩,(R Z2836 u117 117),Z4763⟩⟩,⟨⟨⟨Z320,Z5142,Z320,Z320⟩,⟨(R u96 Z1236 96),(R Z6745 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z7711 u25 25) u89 89),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,(R u127 Z3250 127)⟩,⟨⟨Z594,Z5422,Z594,Z594⟩,⟨(R Z1517 u89 89),(R (R Z6988 u25 25) u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R u48 Z2360 48),Z3501⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6102,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R Z7242 u25 25) u89 89),(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,Z2645,Z3793⟩,⟨⟨Z1100,(R (R Z6450 u25 25) u89 89),Z1100,Z1100⟩,⟨Z1990,(R (R (R Z7519 u25 25) u89 89) u122 122),Z1990,Z1990⟩,(R u57 (R u49 Z2904 49) 57),Z4839⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4942,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1140,(R (R Z6514 u25 25) u89 89),Z1140,Z1140⟩,⟨Z2024,(R (R Z7587 u25 25) u89 89),Z2024,Z2024⟩,Z3035⟩,⟨⟨Z380,Z5224,Z380,Z380⟩,⟨Z1360,Z6825,Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R (R (R Z7731 u25 25) u89 89) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5738,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z7082,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2429 112),Z3594⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6182,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1843,(R (R Z7346 u25 25) u89 89),Z1843,Z1843⟩,(R (R Z2756 u50 50) u53 53),Z3839⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5065,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1175,Z6610,Z1175,Z1175⟩,⟨(R u112 Z2070 112),(R (R Z7641 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3088⟩,⟨⟨(R Z484 u9 9),Z5263,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1440 96),Z6863,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2304,Z3395⟩,⟨⟨Z716,Z5970,Z716,Z716⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z7126 u25 25) u89 89),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,(R u112 Z2472 112),Z3644⟩,⟨⟨Z1014,Z6278,Z1014,Z1014⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7431 u122 122),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R Z2785 u117 117),Z3878⟩⟩,⟨⟨⟨Z288,Z5104,Z288,Z288⟩,⟨Z1199,Z6725,Z1199,Z1199⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7699 u25 25) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3166⟩,⟨⟨(R u67 Z543 67),Z5305,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R Z1489 u25 25),Z6947,(R Z1489 u25 25),(R Z1489 u25 25)⟩,Z2337,Z3452⟩,⟨⟨Z763,Z6034,Z763,Z763⟩,⟨(R u96 Z1649 96),Z7213,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2574 u98 98) u122 122),Z3716⟩,⟨⟨Z1040,Z6370,Z1040,Z1040⟩,⟨Z1960,Z7494,Z1960,Z1960⟩,Z2865,Z4773⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5146,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1244 96),(R (R Z6768 u25 25) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,(R (R (R Z7715 u25 25) u89 89) u122 122),Z2209,Z2209⟩,(R u127 Z3255 127)⟩,⟨⟨Z613,Z5513,Z613,Z613⟩,⟨(R u32 Z1521 32),Z7018,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2375 112),Z3512⟩,⟨⟨Z883,Z6122,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7246 u25 25) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2652 u50 50) u51 51),Z3810⟩,⟨⟨Z1114,Z6470,Z1114,Z1114⟩,⟨Z1996,(R Z7536 u122 122),Z1996,Z1996⟩,(R u57 Z2947 57),Z4860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,Z6490,Z1126,Z1126⟩,⟨Z2006,Z7566,Z2006,Z2006⟩,Z2958⟩,⟨⟨Z346,Z5173,Z346,Z346⟩,⟨Z1324,Z6794,Z1324,Z1324⟩,⟨Z2226,(R (R (R Z7720 u25 25) u89 89) u122 122),Z2226,Z2226⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z628,Z5562,Z628,Z628⟩,⟨(R u32 Z1532 32),(R Z7035 u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2386 112),Z3521⟩,⟨⟨Z920,Z6138,Z920,Z920⟩,⟨(R u67 Z1798 67),Z7273,(R u67 Z1798 67),(R u67 Z1798 67)⟩,Z2672,Z3820⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5014,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1147,(R (R (R Z6523 u25 25) u89 89) u122 122),Z1147,Z1147⟩,⟨Z2029,Z7614,Z2029,Z2029⟩,(R Z3049 u121 121)⟩,⟨⟨Z400,Z5236,Z400,Z400⟩,⟨Z1404,(R (R Z6833 u25 25) u89 89),Z1404,Z1404⟩,⟨(R u112 Z2274 112),Z7818,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3352⟩,⟨⟨Z679,Z5879,Z679,Z679⟩,⟨(R u32 Z1575 32),(R (R Z7107 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2434 112),Z3616⟩,⟨⟨(R u67 Z972 67),Z6206,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R Z1867 u98 98),(R (R Z7351 u25 25) u89 89),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2774,Z3861⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5070,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1186,(R Z6662 u122 122),Z1186,Z1186⟩,⟨Z2079,Z7671,Z2079,Z2079⟩,Z3105⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5271,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),(R Z6881 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2314,Z3424⟩,⟨⟨Z721,(R (R Z5986 u25 25) u89 89),Z721,Z721⟩,⟨(R u32 Z1631 32),(R Z7155 u122 122),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2478 112),Z3661⟩,⟨⟨Z1025,Z6302,Z1025,Z1025⟩,⟨(R u34 Z1931 34),(R (R Z7438 u25 25) u89 89),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u127 Z2818 127),Z4743⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5122,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z6730,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u34 Z2150 34),(R (R Z7704 u25 25) u89 89),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3184⟩,⟨⟨Z565,Z5368,Z565,Z565⟩,⟨Z1507,(R Z6979 u122 122),Z1507,Z1507⟩,Z2342,Z3465⟩,⟨⟨Z774,Z6054,Z774,Z774⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7227 u25 25) u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u113 Z2612 113),Z3758⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6406 u25 25) u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1973 u98 98),Z7507,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R Z2888 u128 128),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4916,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1130,(R (R Z6501 u25 25) u89 89),Z1130,Z1130⟩,⟨Z2015,(R (R Z7580 u25 25) u89 89),Z2015,Z2015⟩,(R u57 Z3003 57)⟩,⟨⟨Z359,Z5185,Z359,Z359⟩,⟨Z1350,Z6813,Z1350,Z1350⟩,⟨Z2231,(R (R (R Z7724 u25 25) u89 89) u122 122),Z2231,Z2231⟩,Z3319⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5610,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z7046,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2390 112),Z3531⟩,⟨⟨(R Z931 u81 81),Z6154,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1819 34),(R (R Z7296 u25 25) u89 89),(R u34 Z1819 34),(R u34 Z1819 34)⟩,Z2677,Z3825⟩⟩,⟨⟨⟨Z141,Z5058,Z141,Z141⟩,⟨Z1160,Z6570,Z1160,Z1160⟩,⟨(R u48 Z2048 48),(R (R Z7634 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3056⟩,⟨⟨Z405,Z5248,Z405,Z405⟩,⟨(R u32 Z1419 32),(R (R Z6837 u25 25) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R Z7827 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3375⟩,⟨⟨Z697,Z5907,Z697,Z697⟩,⟨(R u96 Z1600 96),(R (R Z7119 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2456 48),Z3620⟩,⟨⟨Z990,Z6238,Z990,Z990⟩,⟨Z1871,(R Z7395 u122 122),Z1871,Z1871⟩,Z2778,Z3866⟩⟩,⟨⟨⟨Z262,Z5083,Z262,Z262⟩,⟨Z1190,Z6713,Z1190,Z1190⟩,⟨(R u57 Z2095 57),(R Z7679 u122 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3141⟩,⟨⟨Z518,Z5287,Z518,Z518⟩,⟨(R u96 Z1458 96),(R Z6898 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2327,Z3434⟩,⟨⟨Z737,Z6002,Z737,Z737⟩,⟨(R u32 Z1640 32),(R Z7170 u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2485 112),Z3670⟩,⟨⟨Z1030,Z6322,Z1030,Z1030⟩,⟨(R u34 Z1942 34),(R (R Z7442 u25 25) u89 89),(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R u127 Z2830 127),Z4757⟩⟩,⟨⟨⟨Z308,Z5139,Z308,Z308⟩,⟨(R u96 Z1229 96),Z6740,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2169,(R (R Z7708 u25 25) u89 89),Z2169,Z2169⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z590,Z5376,Z590,Z590⟩,⟨(R Z1514 u89 89),(R (R Z6985 u25 25) u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u48 Z2350 48),Z3496⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6078,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z7239 u25 25) u89 89),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u113 Z2616 113),Z3762⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z6434,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1978,(R (R Z7516 u25 25) u89 89),Z1978,Z1978⟩,(R u57 (R u49 Z2895 49) 57),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4929,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1137,(R (R Z6506 u25 25) u89 89),Z1137,Z1137⟩,⟨Z2019,(R (R Z7584 u25 25) u89 89),Z2019,Z2019⟩,(R u127 Z3031 127)⟩,⟨⟨Z377,Z5211,Z377,Z377⟩,⟨(R (R Z1357 u89 89) u122 122),Z6822,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2240,(R (R Z7728 u25 25) u89 89),Z2240,Z2240⟩,Z3326⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5712,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R (R Z7057 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2408 48),Z3542⟩,⟨⟨Z936,Z6170,Z936,Z936⟩,⟨Z1828,(R (R Z7332 u25 25) u89 89),Z1828,Z1828⟩,Z2734,Z3830⟩⟩,⟨⟨⟨Z160,Z5062,Z160,Z160⟩,⟨Z1165,(R Z6590 u122 122),Z1165,Z1165⟩,⟨(R u112 Z2064 112),(R (R Z7638 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3078⟩,⟨⟨Z472,Z5260,Z472,Z472⟩,⟨(R u32 Z1430 32),Z6858,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2292,Z3385⟩,⟨⟨Z707,Z5958,Z707,Z707⟩,⟨(R u96 Z1604 96),(R (R Z7123 u25 25) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2466 48),Z3639⟩,⟨⟨Z999,Z6262,Z999,Z999⟩,⟨Z1899,(R (R Z7412 u25 25) u89 89),Z1899,Z1899⟩,(R Z2782 u117 117),Z3875⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5097,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1196,(R (R Z6720 u25 25) u89 89),Z1196,Z1196⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7685 u122 122),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3163⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5298,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1480,(R (R Z6921 u25 25) u89 89),Z1480,Z1480⟩,Z2332,Z3445⟩,⟨⟨Z749,Z6022,Z749,Z749⟩,⟨(R u96 Z1645 96),Z7202,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2549 113),Z3680⟩,⟨⟨Z1037,Z6354,Z1037,Z1037⟩,⟨Z1954,Z7472,Z1954,Z1954⟩,Z2840,Z4768⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5143,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),(R (R Z6753 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R (R Z7712 u25 25) u89 89),Z2189,Z2189⟩,(R u127 Z3251 127)⟩,⟨⟨Z605,Z5455,Z605,Z605⟩,⟨(R Z1518 u89 89),(R (R (R Z6989 u25 25) u89 89) u122 122),(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R u48 Z2362 48),Z3505⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6110,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,(R (R Z7243 u25 25) u89 89),Z1765,Z1765⟩,Z2646,Z3794⟩,⟨⟨Z1101,Z6458,Z1101,Z1101⟩,⟨Z1992,(R (R Z7520 u25 25) u89 89),Z1992,Z1992⟩,(R u57 (R u49 Z2907 49) 57),Z4843⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4971,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1141,(R (R Z6517 u25 25) u89 89),Z1141,Z1141⟩,⟨Z2025,Z7603,Z2025,Z2025⟩,(R u127 Z3042 127)⟩,⟨⟨Z382,Z5225,Z382,Z382⟩,⟨Z1377,(R Z6826 u122 122),Z1377,Z1377⟩,⟨(R u48 Z2255 48),(R (R Z7732 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3335⟩,⟨⟨Z671,Z5743,Z671,Z671⟩,⟨(R u96 Z1560 96),(R (R Z7084 u25 25) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u127 (R u112 Z2430 112) 127),Z3595⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6186,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R (R Z7347 u25 25) u89 89),Z1850,Z1850⟩,(R (R Z2757 u50 50) u53 53),Z3854⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5066,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1177,Z6614,Z1177,Z1177⟩,⟨(R u112 Z2071 112),(R (R Z7642 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3098⟩,⟨⟨Z501,Z5264,Z501,Z501⟩,⟨(R u96 Z1444 96),Z6864,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2305,Z3397⟩,⟨⟨Z717,Z5974,Z717,Z717⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z7127 u25 25) u89 89),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R u112 Z2473 112),Z3645⟩,⟨⟨Z1015,(R Z6282 u122 122),Z1015,Z1015⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7433,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2787,Z3879⟩⟩,⟨⟨⟨Z289,Z5106,Z289,Z289⟩,⟨Z1200,Z6726,Z1200,Z1200⟩,⟨Z2136,(R (R Z7700 u25 25) u89 89),Z2136,Z2136⟩,Z3167⟩,⟨⟨(R u67 Z547 67),Z5317,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1500,(R (R Z6948 u25 25) u89 89),Z1500,Z1500⟩,Z2338,Z3454⟩,⟨⟨Z764,Z6038,Z764,Z764⟩,⟨(R u96 Z1650 96),Z7220,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2602 113),Z3719⟩,⟨⟨Z1041,Z6386,Z1041,Z1041⟩,⟨Z1966,Z7495,Z1966,Z1966⟩,Z2866,Z4774⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5150,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1245 96),(R (R Z6782 u25 25) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2212,(R (R Z7716 u25 25) u89 89),Z2212,Z2212⟩,(R u127 Z3256 127)⟩,⟨⟨Z616,Z5537,Z616,Z616⟩,⟨(R u32 Z1522 32),(R Z7019 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2376 112),Z3514⟩,⟨⟨Z894,(R (R Z6125 u25 25) u89 89),Z894,Z894⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7247 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2661,Z3811⟩,⟨⟨Z1119,Z6474,Z1119,Z1119⟩,⟨Z1997,Z7540,Z1997,Z1997⟩,(R u57 Z2950 57),Z4861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z6497 u25 25) u89 89),Z1127,Z1127⟩,⟨Z2007,(R (R Z7567 u25 25) u89 89),Z2007,Z2007⟩,Z2959⟩,⟨⟨(R Z350 u69 69),Z5178,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1325,(R (R Z6795 u25 25) u89 89),Z1325,Z1325⟩,⟨Z2227,(R (R Z7721 u25 25) u89 89),Z2227,Z2227⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z634,Z5563,Z634,Z634⟩,⟨(R u32 Z1533 32),Z7036,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2387 112),Z3524⟩,⟨⟨Z922,Z6142,Z922,Z922⟩,⟨Z1808,(R Z7280 u122 122),Z1808,Z1808⟩,Z2673,Z3821⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5015,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1148,(R (R Z6526 u25 25) u89 89),Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R Z7615 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3052⟩,⟨⟨Z401,Z5239,Z401,Z401⟩,⟨(R Z1407 u89 89),(R (R Z6834 u25 25) u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2275 112),Z7821,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3357⟩,⟨⟨Z680,Z5883,Z680,Z680⟩,⟨(R u32 Z1578 32),Z7111,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u127 (R u112 Z2435 112) 127),Z3617⟩,⟨⟨(R u67 Z981 67),Z6210,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R Z1868 u98 98),(R (R Z7352 u25 25) u89 89),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2775,Z3862⟩⟩,⟨⟨⟨Z247,Z5071,Z247,Z247⟩,⟨Z1187,Z6670,Z1187,Z1187⟩,⟨Z2083,(R Z7675 u122 122),Z2083,Z2083⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5272,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z6889,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2315,Z3427⟩,⟨⟨Z723,(R (R Z5987 u25 25) u89 89),Z723,Z723⟩,⟨(R u32 Z1632 32),Z7156,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2480 112),Z3663⟩,⟨⟨Z1027,(R (R Z6306 u25 25) u89 89),Z1027,Z1027⟩,⟨Z1934,(R (R Z7439 u25 25) u89 89),Z1934,Z1934⟩,(R u127 Z2821 127),Z4744⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5127,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1216 32),Z6733,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u34 Z2153 34),(R (R Z7705 u25 25) u89 89),(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3192⟩,⟨⟨Z567,Z5373,Z567,Z567⟩,⟨Z1508,Z6980,Z1508,Z1508⟩,Z2343,Z3488⟩,⟨⟨Z775,(R (R Z6058 u25 25) u89 89),Z775,Z775⟩,⟨(R u34 Z1723 34),Z7232,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u113 Z2613 113),Z3759⟩,⟨⟨Z1070,Z6414,Z1070,Z1070⟩,⟨(R Z1975 u98 98),(R (R Z7513 u25 25) u89 89),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R Z2890 u128 128),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4923,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1131,(R (R Z6502 u25 25) u89 89),Z1131,Z1131⟩,⟨Z2016,(R (R Z7581 u25 25) u89 89),Z2016,Z2016⟩,Z3009⟩,⟨⟨Z365,Z5197,Z365,Z365⟩,⟨(R Z1354 u89 89),(R (R Z6818 u25 25) u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2237,(R (R Z7725 u25 25) u89 89),Z2237,Z2237⟩,Z3321⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5658,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z7047,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2402 48),Z3533⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6158 u122 122),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u34 Z1820 34),(R (R Z7309 u25 25) u89 89),(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2678,Z3827⟩⟩,⟨⟨⟨Z152,Z5059,Z152,Z152⟩,⟨Z1161,Z6574,Z1161,Z1161⟩,⟨(R u48 Z2050 48),(R (R Z7635 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3061⟩,⟨⟨Z459,Z5253,Z459,Z459⟩,⟨(R u32 Z1424 32),(R (R Z6838 u25 25) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),Z7828,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3378⟩,⟨⟨Z702,Z5923,Z702,Z702⟩,⟨(R u96 Z1601 96),(R (R Z7120 u25 25) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2458 48),Z3632⟩,⟨⟨Z991,Z6242,Z991,Z991⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7400 u25 25) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2779,Z3868⟩⟩,⟨⟨⟨Z263,Z5091,Z263,Z263⟩,⟨Z1192,Z6714,Z1192,Z1192⟩,⟨(R (R Z2105 u9 9) u33 33),Z7680,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u127 Z3147 127)⟩,⟨⟨Z519,Z5288,Z519,Z519⟩,⟨Z1463,Z6904,Z1463,Z1463⟩,Z2328,Z3436⟩,⟨⟨Z738,Z6006,Z738,Z738⟩,⟨(R u32 Z1642 32),Z7181,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R u112 Z2487 112) u128 128),Z3675⟩,⟨⟨Z1031,Z6326,Z1031,Z1031⟩,⟨(R u34 Z1943 34),(R (R Z7443 u25 25) u89 89),(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u127 Z2831 127),Z4760⟩⟩,⟨⟨⟨Z309,Z5140,Z309,Z309⟩,⟨(R u96 Z1232 96),Z6741,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R (R Z7709 u25 25) u89 89) u122 122),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,(R u127 Z3248 127)⟩,⟨⟨Z591,Z5378,Z591,Z591⟩,⟨(R Z1515 u89 89),(R (R Z6986 u25 25) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2351 48),Z3498⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6086,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R Z7240 u25 25) u89 89),(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,(R u113 Z2617 113),Z3763⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z6442,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1988,(R (R Z7517 u25 25) u89 89),Z1988,Z1988⟩,(R u57 (R u49 Z2898 49) 57),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4930,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1138,(R (R Z6507 u25 25) u89 89),Z1138,Z1138⟩,⟨Z2020,(R (R (R Z7585 u25 25) u89 89) u122 122),Z2020,Z2020⟩,(R u127 Z3032 127)⟩,⟨⟨Z378,Z5213,Z378,Z378⟩,⟨(R (R Z1358 u89 89) u122 122),Z6823,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2241,(R (R Z7729 u25 25) u89 89),Z2241,Z2241⟩,Z3327⟩,⟨⟨(R Z668 u69 69),Z5720,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7071 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2410 48),Z3572⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6174,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u34 Z1832 34),(R (R Z7344 u25 25) u89 89),(R u34 Z1832 34),(R u34 Z1832 34)⟩,Z2748,Z3831⟩⟩,⟨⟨⟨Z161,Z5063,Z161,Z161⟩,⟨Z1167,Z6602,Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R (R Z7639 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3086⟩,⟨⟨Z475,Z5261,Z475,Z475⟩,⟨(R u32 Z1431 32),Z6859,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2295,Z3388⟩,⟨⟨Z714,Z5962,Z714,Z714⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z7124 u25 25) u89 89),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u48 Z2468 48),Z3641⟩,⟨⟨Z1002,Z6270,Z1002,Z1002⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7423 u25 25) u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R Z2783 u117 117),Z3876⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5100,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1197,Z6722,Z1197,Z1197⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7697 u25 25) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3164⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5303,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1482,(R (R Z6935 u25 25) u89 89),Z1482,Z1482⟩,Z2334,Z3446⟩,⟨⟨Z761,Z6026,Z761,Z761⟩,⟨(R u96 Z1646 96),(R (R Z7204 u25 25) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2552 113),Z3684⟩,⟨⟨Z1038,(R (R Z6358 u25 25) u89 89),Z1038,Z1038⟩,⟨Z1958,(R (R Z7490 u25 25) u89 89),Z1958,Z1958⟩,Z2841,Z4769⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5144,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z6757,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,(R (R Z7713 u25 25) u89 89),Z2203,Z2203⟩,(R u127 Z3252 127)⟩,⟨⟨Z606,Z5459,Z606,Z606⟩,⟨Z1519,(R (R Z6990 u25 25) u89 89),Z1519,Z1519⟩,(R u48 Z2363 48),Z3506⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6114,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,(R (R Z7244 u25 25) u89 89),Z1770,Z1770⟩,Z2648,Z3799⟩,⟨⟨Z1102,Z6462,Z1102,Z1102⟩,⟨Z1993,(R (R Z7521 u25 25) u89 89),Z1993,Z1993⟩,(R u57 (R u49 Z2910 49) 57),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4992,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1142,(R (R Z6518 u25 25) u89 89),Z1142,Z1142⟩,⟨Z2026,Z7606,Z2026,Z2026⟩,(R u127 Z3043 127)⟩,⟨⟨Z383,Z5227,Z383,Z383⟩,⟨Z1380,(R (R Z6830 u25 25) u89 89),Z1380,Z1380⟩,⟨(R u48 Z2260 48),(R Z7788 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3337⟩,⟨⟨Z676,Z5744,Z676,Z676⟩,⟨(R u96 Z1561 96),Z7088,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2431 112),Z3613⟩,⟨⟨Z967,(R (R Z6190 u25 25) u89 89),Z967,Z967⟩,⟨Z1852,(R (R Z7348 u25 25) u89 89),Z1852,Z1852⟩,(R (R Z2759 u50 50) u53 53),Z3858⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5067,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1178,(R Z6618 u122 122),Z1178,Z1178⟩,⟨(R u112 Z2073 112),(R Z7657 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z504,Z5265,Z504,Z504⟩,⟨(R u96 Z1445 96),(R Z6866 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2310,Z3399⟩,⟨⟨Z718,Z5978,Z718,Z718⟩,⟨(R u32 Z1627 32),(R Z7142 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2474 112),Z3649⟩,⟨⟨Z1016,Z6286,Z1016,Z1016⟩,⟨Z1924,(R (R Z7435 u25 25) u89 89),Z1924,Z1924⟩,Z2797,Z3881⟩⟩,⟨⟨⟨Z293,Z5107,Z293,Z293⟩,⟨(R u32 Z1206 32),Z6727,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u34 Z2141 34),(R (R Z7701 u25 25) u89 89),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3176⟩,⟨⟨(R u67 Z555 67),Z5332,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1501,(R (R Z6960 u25 25) u89 89),Z1501,Z1501⟩,Z2339,Z3455⟩,⟨⟨Z765,Z6042,Z765,Z765⟩,⟨(R u96 Z1652 96),Z7221,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2603 113),Z3724⟩,⟨⟨Z1042,(R Z6390 u122 122),Z1042,Z1042⟩,⟨Z1970,(R (R Z7501 u25 25) u89 89),Z1970,Z1970⟩,Z2867,Z4775⟩⟩,⟨⟨⟨Z334,Z5152,Z334,Z334⟩,⟨(R u96 Z1247 96),Z6786,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2217,(R (R Z7717 u25 25) u89 89),Z2217,Z2217⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z618,Z5543,Z618,Z618⟩,⟨(R u32 Z1523 32),(R Z7031 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2377 112),Z3515⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6126 u25 25) u89 89),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7266,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2664,Z3813⟩,⟨⟨Z1122,Z6478,Z1122,Z1122⟩,⟨Z1999,Z7541,Z1999,Z1999⟩,(R u57 Z2952 57),Z4862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26308 ok26308)
