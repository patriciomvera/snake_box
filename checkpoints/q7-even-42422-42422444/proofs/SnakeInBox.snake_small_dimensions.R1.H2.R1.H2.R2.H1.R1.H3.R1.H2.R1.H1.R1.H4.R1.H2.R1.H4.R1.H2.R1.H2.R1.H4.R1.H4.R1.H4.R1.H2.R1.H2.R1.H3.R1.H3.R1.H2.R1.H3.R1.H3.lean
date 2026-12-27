import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s15333 : Store4 := (node (node (node (node (node (lf 1122313) (lf 4228309039) (lf 66528440393833) (lf 141304022384714)) (node (lf 14563877001) (lf 5302214727) (lf 3457297) (lf 1107962482066604044)) (node (lf 97318121824393) (lf 50033349713947) (lf 3211631) (lf 9224480007033692536858)) (node (lf 7718002739) (lf 136355079848104) (lf 9298086856935755857978) (lf 137447141425202))) (node (node (lf 112161729937549) (lf 2105535) (lf 68727731871803) (lf 738665109035188232)) (node (lf 14832345243) (lf 16174948557) (lf 3506485) (lf 1062927584633176078)) (node (lf 8560118009301034107016) (lf 16980353243) (lf 113259361976336) (lf 1125990074983989284)) (node (lf 11437512784544570728498) (lf 7584178223) (lf 9372062995410194464846) (lf 127550328815684))) (node (node (lf 9346855575561) (lf 1646665) (lf 9445872513900345000124) (lf 1062924286098489352)) (node (lf 270353) (lf 48933972369477) (lf 3162443) (lf 1125977980356149262)) (node (lf 15906218125) (lf 14967038159) (lf 113261777895476) (lf 1062940778772906022)) (node (lf 12416639129) (lf 7852679219) (lf 141297579540506) (lf 127550328815690))) (node (node (lf 14228357272) (lf 1486246157188956235) (lf 3318163) (lf 76970780409868)) (node (lf 161631833489447) (lf 8120901717) (lf 3473761) (lf 1098962979258777626)) (node (lf 3288702993) (lf 1810593) (lf 6420151563962208682000) (lf 5503500338)) (node (lf 16845856923) (lf 69827109511255) (lf 17247584306) (lf 16845856923)))) (node (node (node (lf 92369178460297) (lf 17114325179) (lf 136905775554777) (lf 1157562559697469558)) (node (lf 102815008792731) (lf 14899871951) (lf 3490077) (lf 693632412906897422)) (node (lf 128104447402121) (lf 138003676356763) (lf 3211639) (lf 90164651507748)) (node (lf 64324987412517) (lf 1007723) (lf 9371909862027747311674) (lf 1126027458379579442))) (node (node (lf 43433863553039) (lf 1515697) (lf 140204578660539) (lf 74771488718856)) (node (lf 1302559) (lf 16174948497) (lf 3178821) (lf 78070023749646)) (node (lf 1523884) (lf 14832803997) (lf 94568469331996) (lf 1107975676206137380)) (node (lf 12819292327) (lf 1648386739964330030) (lf 88519813251080) (lf 137447141425220))) (node (node (lf 97316511015049) (lf 40136939708425) (lf 8523833463) (lf 1098953083654389768)) (node (lf 1319057) (lf 16443449557) (lf 3277139) (lf 738675006787321882)) (node (lf 8707709976289488437388) (lf 14966972575) (lf 139650191573046) (lf 1098969576328806438)) (node (lf 16711622837) (lf 8255332435) (lf 1157562553523453978) (lf 137447141425226))) (node (node (lf 14429708441) (lf 51132458688581) (lf 3547567) (lf 1098955282677383180)) (node (lf 11678318759) (lf 14564384969) (lf 3195235) (lf 84667898839066)) (node (lf 16174686383) (lf 2105553) (lf 8855193839290336739344) (lf 135247849635890)) (node (lf 8389107757) (lf 69826975260727) (lf 141304022384690) (lf 8389107757)))) (node (node (node (lf 1155085) (lf 12819226783) (lf 136905641238713) (lf 630578719320277000)) (node (lf 119857371906203) (lf 14899863694) (lf 3227941) (lf 738668409717555214)) (node (lf 128105521160357) (lf 137453853434010) (lf 3506553) (lf 1062939679261081636)) (node (lf 16443187381) (lf 62129722466349) (lf 8855401038958056620110) (lf 1126034055449444402))) (node (node (lf 1216014783430770703) (lf 46734412161093) (lf 139654822838458) (lf 1098953083654127624)) (node (lf 105014032031887) (lf 63228026200147) (lf 3342661) (lf 1107963581578133518)) (node (lf 11879686309) (lf 6376087639) (lf 119857237147676) (lf 91264431570982)) (node (lf 1107989974287311014) (lf 132507057856689) (lf 88520081686540) (lf 135247849668678))) (node (node (lf 7674638256168252850316) (lf 128107132035209) (lf 1153061709118423230) (lf 639588118403596300)) (node (lf 160532187643941) (lf 12618104422856315822162) (lf 3490133) (lf 8560036932408750424090)) (node (lf 4228243471) (lf 1827037) (lf 119860592590926) (lf 4966613042)) (node (lf 9150418326558640242840) (lf 64329148440629) (lf 141298384846886) (lf 1099005860212703314))) (node (node (lf 14362787992) (lf 59928551661581) (lf 3178765) (lf 76971317428236)) (node (lf 26940786663461) (lf 16711885013) (lf 3342691) (lf 84667898871834)) (node (lf 11879653521) (lf 23757471850) (lf 7600770210677578252312) (lf 129749620441138)) (node (lf 12685107357) (lf 140204444672215) (lf 17247584326) (lf 12685107357)))) (node (node (node (lf 1207006484530069517) (lf 96718788214909369626001440) (lf 9445854496202495295672) (lf 639585919380340744)) (node (lf 1286173) (lf 5436448841) (lf 3211559) (lf 78070023602190)) (node (lf 8560118009301034123428) (lf 6241820749) (lf 3416479) (lf 90165456961572)) (node (lf 1098981675520925860) (lf 138554573168812) (lf 8855419053356566134862) (lf 129749620408388))) (node (node (lf 113260302041231) (lf 47834058006599) (lf 139105067245805) (lf 74772294172680)) (node (lf 8191210140627843104910) (lf 7718232147) (lf 3260743) (lf 1044913185855520782)) (node (lf 11611185293) (lf 14967070935) (lf 138549740404776) (lf 1125991174495420454)) (node (lf 3825639449) (lf 1153054011328954544) (lf 84665751052314) (lf 134148203888710))) (node (node (lf 679963) (lf 127557309112456) (lf 2105599) (lf 747674507313201164)) (node (lf 12080971941) (lf 5973401685) (lf 3539287) (lf 84667361804314)) (node (lf 11745419407) (lf 1826977) (lf 136354072559706) (lf 134148203774002)) (node (lf 138001394393243) (lf 138555110105268) (lf 1157562554328760358) (lf 1126029657402867794))) (node (node (lf 10330573028833030774792) (lf 129756332400780) (lf 3211535) (lf 1125976880844455948)) (node (lf 57727112224777) (lf 1794139) (lf 3309929) (lf 1107970178647998490)) (node (lf 63225610018867) (lf 136905372803273) (lf 7896134300734210031662) (lf 127550328815666)) (node (lf 16980091061) (lf 139654621749430) (lf 17247649862) (lf 16980091061))))) (node (node (node (node (lf 40134926016521) (lf 12819325111) (lf 113643749955258445950812216) (lf 127554154201170)) (node (lf 12416393353) (lf 43435743043599) (lf 3490073) (lf 1125976880844521484)) (node (lf 128104984289447) (lf 67626072694811) (lf 3244399) (lf 747687701452734500)) (node (lf 1482805) (lf 893035) (lf 9371873833230728282170) (lf 1062977062656868402))) (node (node (lf 112161730035853) (lf 1548473) (lf 69827243696219) (lf 738665111182671880)) (node (lf 12684861581) (lf 14027432081) (lf 3522871) (lf 1098956382189010958)) (node (lf 12550791341) (lf 14832853149) (lf 117657408552976) (lf 1044925280483426340)) (node (lf 12416639143) (lf 8523751503) (lf 9298140915524447191126) (lf 129749620506692))) (node (node (lf 82209907429036952849055752) (lf 44535120453701) (lf 9445872513899808129212) (lf 1125974681821200392)) (node (lf 1319071) (lf 51132995625029) (lf 3195211) (lf 9076842997451894620174)) (node (lf 130304007577765) (lf 17114587351) (lf 119858847760436) (lf 1125991174495617062)) (node (lf 16711622839) (lf 8255365235) (lf 84667898535962) (lf 129749620506698))) (node (node (lf 14228553880) (lf 1486246157188972619) (lf 3350935) (lf 76971317280780)) (node (lf 161631833538599) (lf 5973385241) (lf 3514795) (lf 1107970178647736346)) (node (lf 11879702701) (lf 1777873) (lf 7600743184681767469072) (lf 127550328717362)) (node (lf 1126004373065261210) (lf 69827109511223) (lf 5503336481) (lf 1126004373065261210)))) (node (node (node (lf 109961364504713) (lf 12819292335) (lf 136905775456473) (lf 5239505895649074839560)) (node (lf 120409073885339) (lf 122059751022734) (lf 3473695) (lf 693632413443768334)) (node (lf 97318121808009) (lf 137453853442267) (lf 3252619) (lf 90164919943204)) (node (lf 11363716799950966136882) (lf 876619) (lf 8855419042361449857082) (lf 1108015258624950322))) (node (node (lf 43433863667727) (lf 2105529) (lf 139654890217690) (lf 74771757154312)) (node (lf 10551960982613844549658) (lf 8855378520966094717072) (lf 3195205) (lf 78070829056014)) (node (lf 1523886) (lf 16980353229) (lf 109961632350236) (lf 1125990074984054820)) (node (lf 135802505322663) (lf 1974385) (lf 74772293885960) (lf 5503533126))) (node (node (lf 97316510998665) (lf 57729259986953) (lf 140204578889951) (lf 1107960283043348488)) (node (lf 1351717) (lf 134155184308437) (lf 3293523) (lf 747682203894595610)) (node (lf 1433647) (lf 17114587295) (lf 113262180548666) (lf 1107976775717765158)) (node (lf 12416524441) (lf 8255332403) (lf 91270270042150) (lf 1108015258624950346))) (node (node (lf 12215107736) (lf 59928551710789) (lf 3178761) (lf 1107962482066341900)) (node (lf 12215189671) (lf 16711885015) (lf 3228003) (lf 1044919782925189146)) (node (lf 11879686313) (lf 1712289) (lf 8043708236831480463376) (lf 137447141326898)) (node (lf 8389107741) (lf 65428660084791) (lf 5503483937) (lf 8389107741)))) (node (node (node (lf 24740957921293) (lf 17114325167) (lf 136905641107641) (lf 630578720125583368)) (node (lf 981886983952629915) (lf 5436465229) (lf 3309861) (lf 747675606824828942)) (node (lf 128104447385737) (lf 1810525) (lf 3187075) (lf 1098968476816916516)) (node (lf 12685058213) (lf 13429788193594314408012) (lf 9150548944137946316878) (lf 1126035154961088562))) (node (node (lf 96217938927759) (lf 178125984563269) (lf 2072701) (lf 1107960283043086344)) (node (lf 122606218076303) (lf 6107603027) (lf 3162439) (lf 78070829105166)) (node (lf 11879686285) (lf 6376087631) (lf 138548935098396) (lf 91264968441894)) (node (lf 3825655861) (lf 1153054011597586640) (lf 88520215904270) (lf 137447141359686))) (node (node (lf 7674638256168252850312) (lf 128107668906121) (lf 1153061708849987774) (lf 693631311784656908)) (node (lf 160532187676709) (lf 16577667287) (lf 3539285) (lf 8707610884998695272474)) (node (lf 11879702695) (lf 1827033) (lf 138552290541646) (lf 5503483954)) (node (lf 67623924949019) (lf 66528305913909) (lf 91270270304294) (lf 1126027458379579474))) (node (node (lf 14362787998) (lf 130306155323533) (lf 3293453) (lf 76971317444620)) (node (lf 22542605918217) (lf 14564368537) (lf 3178857) (lf 1044919782925287450)) (node (lf 16174686377) (lf 66528037642281) (lf 7600842268271616311320) (lf 134148203823154)) (node (lf 16980091067) (lf 140204444672183) (lf 5503500321) (lf 16980091067)))) (node (node (node (lf 1207006484530167821) (lf 1564861) (lf 2056315) (lf 693629112761401352)) (node (lf 10478164998020239958042) (lf 16174948559) (lf 3227943) (lf 78070292037646)) (node (lf 8560081976655523119240) (lf 8389369885) (lf 3441021) (lf 90164920107044)) (node (lf 1499191) (lf 131957301805228) (lf 9150566958536455831630) (lf 135247849635908))) (node (node (lf 113261375783055) (lf 179225630408775) (lf 139105067245789) (lf 74772294189064)) (node (lf 270367) (lf 7718264915) (lf 3293511) (lf 1062927584633438222)) (node (lf 15906218149) (lf 14967070927) (lf 117659287601196) (lf 91264968589350)) (node (lf 8120639513) (lf 7986913395) (lf 88521021210650) (lf 135247849734214))) (node (node (lf 679987) (lf 127557845983368) (lf 2105597) (lf 747674509460684812)) (node (lf 12081004709) (lf 5973401673) (lf 3318163) (lf 84667898675226)) (node (lf 12819226767) (lf 1810649) (lf 139654083887216) (lf 135247849619506)) (node (lf 12819325083) (lf 136355885252788) (lf 10805100594) (lf 1108019656671526994))) (node (node (lf 1253513) (lf 129757137707148) (lf 3244303) (lf 1044912086343893004)) (node (lf 101716168335525) (lf 67626206978123) (lf 3178861) (lf 1125984577425915930)) (node (lf 3959857203) (lf 136355549880520) (lf 7896134305132256542774) (lf 129749620506674)) (node (lf 12684992669) (lf 1144050661371592886) (lf 141304022384710) (lf 12684992669))))) (node (node (node (node (lf 1188989886728962057) (lf 12819325103) (lf 113643749955257345633878072) (lf 141304022384722)) (node (lf 1269787) (lf 5302214671) (lf 3522841) (lf 693632411296284686)) (node (lf 101716168335497) (lf 67626072629275) (lf 3285391) (lf 747687703600218148)) (node (lf 31339638579237) (lf 8255283307) (lf 8043744288718243676218) (lf 1099005860212703282))) (node (node (lf 25840603766799) (lf 1548465) (lf 69827243499579) (lf 747672310437429256)) (node (lf 14832345229) (lf 16174948553) (lf 3350935) (lf 1107963581577969678)) (node (lf 12483674284) (lf 14832804045) (lf 138548129792016) (lf 1062939679261343780)) (node (lf 135802102669479) (lf 8523751471) (lf 9371927891819419615318) (lf 134148203888708))) (node (node (lf 79724190736521) (lf 48933166964805) (lf 9445872510601273245884) (lf 1044909887320637448)) (node (lf 1319069) (lf 64327135158341) (lf 3244363) (lf 9224416950041839468558)) (node (lf 130304812884133) (lf 14967038111) (lf 112162400469046) (lf 1044926379995054118)) (node (lf 12416622761) (lf 7986896979) (lf 84671053053978) (lf 134148203888714))) (node (node (lf 14228553884) (lf 1679437) (lf 3482023) (lf 1044912086343630860)) (node (lf 100617059377319) (lf 8120901657) (lf 3539297) (lf 1125984577425653786)) (node (lf 11879702697) (lf 2105561) (lf 7600761199080276983824) (lf 129749620408370)) (node (lf 4094074925) (lf 66528440148023) (lf 8657715250) (lf 4094074925)))) (node (node (node (lf 109962438246537) (lf 12819292319) (lf 136905775456441) (lf 5682227753418909384712)) (node (lf 120409073901723) (lf 13960339598) (lf 3178789) (lf 738668407570071566)) (node (lf 128104984289445) (lf 122060556427418) (lf 3277175) (lf 90165456814116)) (node (lf 12416622757) (lf 8255266891) (lf 9371927876426256826426) (lf 1126029657402867762))) (node (node (lf 1216014782356914191) (lf 2105521) (lf 139654890217658) (lf 74772294025224)) (node (lf 10671579279) (lf 50033618231379) (lf 3227973) (lf 78070829072398)) (node (lf 1417261) (lf 14832738461) (lf 116558702215196) (lf 91264028917798)) (node (lf 16577454263) (lf 7584194665) (lf 88519813513224) (lf 127550328750150))) (node (node (lf 114908697043081) (lf 57729259970569) (lf 140204578889919) (lf 1125974681821265928)) (node (lf 29140078370853) (lf 1761367) (lf 3391829) (lf 747682205236772890)) (node (lf 3288719375) (lf 9371950412022486253726) (lf 138551887888456) (lf 1125991174495682598)) (node (lf 16711622825) (lf 7718199347) (lf 141298384650278) (lf 1126029657402867786))) (node (node (lf 14362591384) (lf 42336231399437) (lf 3211529) (lf 1125976880844259340)) (node (lf 12215238823) (lf 14564384921) (lf 3260771) (lf 1062934181703106586)) (node (lf 11879686289) (lf 9445732885817342951584) (lf 9150512881256066826256) (lf 5503533106)) (node (lf 12685107381) (lf 69826975031351) (lf 10805198916) (lf 12685107381)))) (node (node (node (lf 1206988891270283277) (lf 17114325151) (lf 9445854497302812229816) (lf 639585917232857096)) (node (lf 119859250954395) (lf 5436465225) (lf 3326245) (lf 747675608972312590)) (node (lf 128104984289417) (lf 6241869909) (lf 3219847) (lf 1107975676205875236)) (node (lf 16443220149) (lf 13429734148749316948012) (lf 9298122896727891165262) (lf 4966629444))) (node (node (lf 113811198828687) (lf 178126521434181) (lf 114852675792889672658288700) (lf 1125974681821003784)) (node (lf 12819095695) (lf 7718215763) (lf 3211591) (lf 1044913185855455246)) (node (lf 15906250925) (lf 6376054863) (lf 109962437656616) (lf 1044926379994791974)) (node (lf 3825655833) (lf 1153054011597586608) (lf 141296774234126) (lf 127550328815686))) (node (node (lf 7674638256168252833928) (lf 127557846040777) (lf 1056893) (lf 693631313932140556)) (node (lf 99517413531813) (lf 16577716439) (lf 3424599) (lf 84666959151130)) (node (lf 11879702671) (lf 1827025) (lf 139651802185806) (lf 127550328700978)) (node (lf 12685107355) (lf 139104664330421) (lf 141298384912422) (lf 1099008059235991634))) (node (node (lf 1253401) (lf 130306960629901) (lf 3326221) (lf 1107962482066505740)) (node (lf 57727112241189) (lf 16711885001) (lf 3211625) (lf 1062934181703204890)) (node (lf 16174686353) (lf 1621357445551554600) (lf 9150512888952648220702) (lf 135247849668658)) (node (lf 12685058221) (lf 136905775308983) (lf 10805198918) (lf 12685058221)))) (node (node (node (lf 94568470151309) (lf 1564857) (lf 69827377979483) (lf 693629114103578632)) (node (lf 10478164998020239958028) (lf 14027448465) (lf 3309863) (lf 78070828908558)) (node (lf 8560118005452542083208) (lf 14832853205) (lf 3506557) (lf 90165456977956)) (node (lf 34638307680295) (lf 138554371571884) (lf 9298140911126400680014) (lf 5503533124))) (node (node (lf 113261375897743) (lf 179226167279687) (lf 139105067245757) (lf 1125974681821167624)) (node (lf 270365) (lf 12470512453668972429395) (lf 3342663) (lf 1098956382189273102)) (node (lf 12684992653) (lf 17114587355) (lf 119858310889516) (lf 91264968605734)) (node (lf 12416639157) (lf 8255348851) (lf 84671052791834) (lf 137447141425222))) (node (node (lf 12147990681) (lf 12175328519692063703115) (lf 2105593) (lf 76970377756684)) (node (lf 1368103) (lf 5973401625) (lf 3408225) (lf 1044919782925025306)) (node (lf 855780697969049742) (lf 1810641) (lf 139654889193596) (lf 137447141310514)) (node (lf 16845889723) (lf 138554908508340) (lf 17247551538) (lf 1126034055449444434))) (node (node (lf 1515673) (lf 1695823) (lf 3293455) (lf 1062926485121810444)) (node (lf 92919941079177) (lf 67626341195851) (lf 3195245) (lf 8707908122574102265882)) (node (lf 7717953587) (lf 136355549880488) (lf 9150512902146787754038) (lf 134148203888690)) (node (lf 16980091053) (lf 136356019486902) (lf 17247649866) (lf 16980091053))))) (node (node (node (node (lf 110512261177481) (lf 12819325087) (lf 136905775554793) (lf 1157562558757945448)) (node (lf 50029859676187) (lf 5302181903) (lf 3473693) (lf 693632412638461966)) (node (lf 128105521160359) (lf 138003542139035) (lf 3482023) (lf 90164517290020)) (node (lf 33538661834789) (lf 7315742795) (lf 9298122885732774887482) (lf 1108013059601662002))) (node (node (lf 43432789811215) (lf 2105533) (lf 114248139087094465260372026) (lf 74771354501128)) (node (lf 8117414157133615939724) (lf 14027399313) (lf 3522881) (lf 1125977980355887118)) (node (lf 1425580) (lf 16980353237) (lf 119856968712216) (lf 1098968476817178660)) (node (lf 16577405111) (lf 1648379043382935598) (lf 9298239996915272777818) (lf 135247849734212))) (node (node (lf 97316511015053) (lf 57729259987013) (lf 2089087) (lf 1062924286098554888)) (node (lf 1319065) (lf 12544308438262711230546) (lf 3293515) (lf 738675004639838234)) (node (lf 130304812884109) (lf 17114587343) (lf 113261912113206) (lf 1062940778772971558)) (node (lf 12416622745) (lf 7986896947) (lf 141297579606042) (lf 135247849734218))) (node (node (lf 12282224793) (lf 44535388921925) (lf 3514795) (lf 1062926485121548300)) (node (lf 100067236446375) (lf 14564384981) (lf 3162467) (lf 84667898822682)) (node (lf 11879702673) (lf 1777825) (lf 7600770206279531741200) (lf 134148203790386)) (node (lf 4094009373) (lf 69826975260759) (lf 17247649842) (lf 4094009373)))) (node (node (node (lf 109962438312073) (lf 17114325175) (lf 136905775325369) (lf 630578717978099720)) (node (lf 102265185861787) (lf 122059751022734) (lf 3195173) (lf 738668409180684302)) (node (lf 101716168319113) (lf 137453719216282) (lf 3449251) (lf 1044925280483164196)) (node (lf 134702591025317) (lf 1941613) (lf 8043744299713359953998) (lf 1108019656671526962))) (node (node (lf 1216014783430656015) (lf 9445588753034933305504) (lf 138555311210682) (lf 1044909887320375304)) (node (lf 12819095707) (lf 5839167571) (lf 3293509) (lf 1044913185855422478)) (node (lf 59926403915789) (lf 16980353181) (lf 117658213859356) (lf 91264163135526)) (node (lf 16577388711) (lf 132507057856721) (lf 74775448403976) (lf 129749620441158))) (node (node (lf 6493974569610265067656) (lf 99135754527527676485877768) (lf 1153061709118619838) (lf 639588116256112652)) (node (lf 160531650773029) (lf 65426781003847) (lf 3424597) (lf 747682206042079258)) (node (lf 3154436111) (lf 106390194915959185433296928) (lf 131955086458956) (lf 4698177586)) (node (lf 16711622809) (lf 2007157) (lf 141298384814118) (lf 1062977062656868434))) (node (node (lf 117659959279768) (lf 59928551710733) (lf 3293449) (lf 76970512121868)) (node (lf 1384489) (lf 14564368585) (lf 3309923) (lf 1098962979258941466)) (node (lf 16174686381) (lf 942187) (lf 6420178589958019465240) (lf 127550328750130)) (node (lf 12685107373) (lf 13798732086116386258998) (lf 8657715268) (lf 12685107373)))) (node (node (node (lf 1207006483456327693) (lf 9371806279240076607646) (lf 9445854497302006923448) (lf 639585918440816648)) (node (lf 119859250970779) (lf 5436465169) (lf 3162407) (lf 78069889384462)) (node (lf 128105521160329) (lf 6241869901) (lf 3309947) (lf 1125990074983792676)) (node (lf 16443154597) (lf 13429788191944845393964) (lf 9371909873022863589454) (lf 5503500356))) (node (node (lf 95668115996815) (lf 178126521466949) (lf 114852675792886373586534460) (lf 74771757301768)) (node (lf 14966579343) (lf 6107619411) (lf 3227975) (lf 1125977980356083726)) (node (lf 12684992677) (lf 6376054815) (lf 119858042454056) (lf 1098969576328544294)) (node (lf 8120639543) (lf 1153054011597390000) (lf 1157562552718147598) (lf 129749620506694))) (node (node (lf 417819) (lf 118761216090248) (lf 1056889) (lf 738667310205927436)) (node (lf 11544101029) (lf 135254830153943) (lf 3490135) (lf 84667093368858)) (node (lf 12819226791) (lf 2105567) (lf 138552827412566) (lf 129749620391986)) (node (lf 16845873339) (lf 138555110105300) (lf 1157560355305472038) (lf 1108015258624950354))) (node (node (lf 1261056277933719577) (lf 129757137731789) (lf 3162383) (lf 76971317477388)) (node (lf 57727112241161) (lf 16711884953) (lf 3228009) (lf 1098962979259039770)) (node (lf 3691421747) (lf 1621361843598065704) (lf 7896134297435675148328) (lf 137447141359666)) (node (lf 12685058205) (lf 139654621749462) (lf 8657715270) (lf 12685058205)))) (node (node (node (lf 112160656195725) (lf 1564849) (lf 69827377979451) (lf 693629114908885000)) (node (lf 10537361549) (lf 14027432137) (lf 3326247) (lf 1044913185855258638)) (node (lf 8560118009301034123400) (lf 14832853197) (lf 102264245534736) (lf 90165457010724)) (node (lf 65424633258023) (lf 7584178255) (lf 9371927887421373104206) (lf 137447141359684))) (node (node (lf 1187857) (lf 179226167328839) (lf 9445872513900345131196) (lf 74772294221832)) (node (lf 270361) (lf 1744981) (lf 3457353) (lf 1107963581578231822)) (node (lf 15906349229) (lf 14967070879) (lf 138550008840236) (lf 91264968638502)) (node (lf 12416639145) (lf 7852679251) (lf 141297579343898) (lf 1126029657402867782))) (node (node (lf 12080873624) (lf 1486246156383649867) (lf 2105585) (lf 76970511974412)) (node (lf 161631296618535) (lf 5973385289) (lf 3440993) (lf 1062934181702942746)) (node (lf 3288719405) (lf 2105565) (lf 5829855753602429288464) (lf 4966629426)) (node (lf 138001528610971) (lf 2023543) (lf 10805133362) (lf 1126035154961088594))) (node (node (lf 12416393353) (lf 52232104534087) (lf 3326223) (lf 1098955282677645324)) (node (lf 128104447402149) (lf 67626072694859) (lf 3244397) (lf 9224434971037418749978)) (node (lf 7717969971) (lf 131957033337000) (lf 8043708259921224646714) (lf 135247849734194)) (node (lf 16980091037) (lf 139654554370230) (lf 141303753916490) (lf 16980091037))))))
set_option maxRecDepth 524288 in
private def p15333 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd7e1e483cb0efd0d5e1c682cf05fe1fea148c3c5078e0f0c3c0428f86e21f94281428d85220d54146422b84d608ca072c38b04bd001e1ab800708b611641af80e507c20c32113c23b044312d424740e5800e116c22c842a800f177422e822b08b20f8c0728007044e17642db85750441089e003828e8443053c40b400786d20d5c14480e5044e088400385d90c0215bc40b814b025616740f1400786d20d5c14480e508be11741b2822704420e8c0f180ad00720dec1be800704ad08ae1158815051f15d41af835706160da4147855484570da41ab822704420a2411584810aba078a115c221045606c41b2835705ae1fac2df44a3891a033a116c4e706e103962ee80e508ba116411683e3835e0fe21b9c1af08d108b611685cc81cb08b425183e306d20d5c144845b08b2131c2ba80e506e60f860f0842c86e7128c1b48357051208b41f184c70aea039422d845906be0c3421540e586ca0d5c16b845f08ba1824303858b07c2164c2bc859106e603942bb44c786d20d5c144845b08b20d7c2ae830d08560da41ab82890c0215bc1ab835f061a0d9416b86010c0a162c40385c887c70da41ab828906ca08ac11085d70ba20a040d882d707c30f8422e845907c5109e2138517098d15fe0a081288aeb163c14085b489470d941ab82d7083608b41b4835f05120c2c25185750b060b3c2bf85fc8b070d7c1ab841b061617fc2bfc2810aa915f63fb82628aeb0da41ab82890836089c11085890b06163c14081e30b6a15760ac859c89470d7c1ab841b06160d9416b85950ba20a042c4446982b203b220fc1e10255101641a823a874b20cc119422d880a0da41ab828901ba0d7c20f84690c0a0c2c30085e9079a0e2c11686070b920c042b783a4845b08b411084a2874b117c22e84590b3e166c2cc8373074a1262234c45b08b210b220fc4050b7e078440a44058afa17721d1c35f06ae106c1858369051210142c782810bc216d42c0835f06ae106c185845908d2170420f81d3074510162ae84050ae915f61af835708360c2c1b482890aaa0a042fe805b0bc1155622d84590aa2154c20e85548aeb116c22c857e8947025c251812a8adb0b1411a4549815200c223fc4a508fd11f641280e287cb136c23e40258aea00942b643e188ba11641f083e50a910f861f083ed0af914361c582628a0b141428643e387c6165a2c5c5fb0b1618222cac5d70b9e0b3c2ea458f850a0a1c2f8458b859e18122b9c0d3091b0dc42b9848c88d311a441885c688d30c0c17f85c0883f117c22d84690b4e107c2c5458988b611642ca8597083a163a2c3c80501c5160e22d84590b0610142c4841d0b0d15ee2bd84b69087142c28148078602163a3f4c7e3095517e625482368b0b0e3418282628b07116c22c85830b0917762ee805b0bf1173640385cc8b470e243f4457b8a16140c1d4457988be11642d1857887c715ec1f18592908312ec11f47eb815a01ca274c4e90fd513b62768370902b17a402d86048fcf205407045a5829616722d1c597074a16422cec0ad0079140628a85008b1b206c07145838b46107c2d244f1833e0f1c40a80e2884b13c41b8442189d20dc2202c425084210122c0c0ad012d15fe2ae859f083e16722aec45b08b215fc2c1841d0b01156e123823287470e8c2c6451d86e21f9c11d451182da0142268c33d08a5096e1a182d684b309641b1825a89130a7c18f836c87ab0a9c02841e787aa0c9c220409d817a079c009809c890700a4070448182b204aa21bc07b0011101622d84590ab90c6e18d8481091210da0ddc0bf03760b9403b84830809026e18d81eb086e026c244c51d09c61222251c0ad02b9119e23384d088d3117c22c855a880711a425140798376100c03c84838a22138c241448183d60272232c4650901142628a8508907f01ec038483d8466200e40180d090771f9c1b84839832e036a403c05b0ba9141e1b8880704bd12fe28384be906f08f441ac23510671fbc2594831860a17f2417c23709621254069481990420382401c493095f136c257448588d21212254c371095215ce28984e68a9311642a4456f850217ea24fc26d100511ae289846a8053127c40c823c804f00a4013856e8ae315c401285728a330eb41d344e588d21392266c519099920b617a8416905707d40b5822e81f7063407d80d890530a0c3cb451789b6145a24cc3710932037a413c7e309852096018847b8936142c23d4823880e0ff227dc51309f52016402823a8977136c25d4821901a125a40fc07b00c120763fb823a88c7118c24f481b893e08fc40cc463097911e628a84788fc30a0c3f0481788be11741bd837d048203bc11d80df100b12ec26d849c8fc30e1c2f3c80506e1131628584c4892b118c24a45bf8fc2179c02c85be8997136c26544c98a0a132240ac3710933126428a84e88fc3016c3f0481381ea0342408c14f01c5203e123823a901709bc405480d8a261232238c51308e1202e1c3880988c20982403c7e509891686022803a87cb0f942d0480589de1ffc131480384c220063f882328fff136c2634461898e0dc423084ee8ffb0a043fdc2630ff308fc3fbc4b509851fd613587f384c208dc3f8c4c10fdf144c25447ed84d608da3f5c3bb06e11fa61b8823f0fcf13a425ac515096913ae27583708fcb142c27547e38a2a12623f0c0570b8d) (q (ReplayFast.packedGroup 6 0x976135825c9193020c007468580b61a12349c6930d29231e03a8004918b052c39b48c3849220da460c0f30aea037c441c12d110522fe07a818901a11fa63f4823491670e1c13585f8914f091c254486d8252217642b81e2906301643424803849203cc401469380b61a4a416c13d10d917c61c188a68a2f0e0c2f84449870620c21eac3870a2d074e1e381d283d703f41ea40bf840a20b205ec1eb017901e605f8078868f055c074411d9166217204dc4550135046e08e822902350a6e1a3829a86a307f419383e086230f0c224430f86220d44187449b9086126a45ec1af01d91abe35782810d690a3e1c4828e889311241f7446588ca010a45dc11301ad1616203837a898f101c1be448586d60d8413b442788b2131c1684077890a01da0e9c38b03a60c142c28449084d22e60b1814888770c7c21d48b7848e155245ac15901d122ce0b68054916310e421748af88be123a456c2bf00c922ae0ad8155045d11de1c1822c802b01040178477002922a621c842f085a084c22848a789d6210c28c48a58186031c0d7806a914709040778380900303cc40085749143101c1ec489f880e0e0244ec1c101d5226e0e281bd01d52266004800f054e111200cc26d0031225e007800905d20a9c1b6480f850e203a2ebc38b0bad22560b2816906f90a6e14d8288828b0ba416b4143828a050c11741e783f2079a449c1a901d92096075820b037a001a1eac3d5038e03621eac00907aa20921b4c36908860d441908441086122264448891850a0a1c3af488f869602e2446c29d00a9222e094812b026e04c40ab822e91131a64140869a910f04e4093812910ae20b2244c339091122161368232910304ec1ce45fb868a17ea416c139105a21ec44080da9107052c093488183da2202288c26d0a2208da440c165045d21fe06d81c501ad11de238847690fb043c06c487b827220b40e280da84f703f406b81f501b109e613d835d04f121e6124823281cf04140734877825607bc0934875821203a2439c2a902ea014439b83b689130ba42444871850a098a437c13f10db075c094486b8256049c434c16b03de08ba433c0c9018e03f400448658192030c431c159006d0cae1cc839b03f20cac1d14861848e0dd427cc23b097613e242fc2a10771217602a885b82ce049a42cc0a300bd215e093820502512156011801f02da014a2e7c107034a03aa003c0070b9d122600384888183001c060436d800e0db2117c007045d0ece1dc83b302d2214e09a812690a3001c09380e901da04d40df822e87db0fb41d44803900608d2427c3ad072920c64188420909b0114005448783c204a2232c465090d212e17f880890930f0c1b8484789f61302422c3870a0d21061368506851f02ec1e1828e906b12bc11a4833813e008a2cac595072d20c622f85888c0f0a0c303482d8272035a415c501074d209607e800e9043067c2c6448b88ca122a40ec0f501bd205e07e80d6902b0eec1b8480781ea201606788019042037a3fdc1e10afd1476123851c8ff30e241b847f7897608ea3f2c14f01bd1f7e1df82c505791cde0a08126895312a411a465d8fc60382304c2810716181e40e825e8c0b03f407443a5848e0e92300c83304750e961d2823a882f070c20b45ff814e07dc03145fd82d20eda2fdc211017117c61d68595072917a6120837e8bc300f401c816700a91776167823e8bb3015c3a945d78502097a2eac6850ba3016434e45cf83ea058c1174597886210b41908596880310041bb45cd84de09ac32e45c982de0eda176c06b05da0b5a2e3c07b00c5170602b869c8b7f0a0c12f45b7859e08f22dac0ff01d108ae126822a831f063c06c45a78132006a2cfc05b0e6d166e15f87ec8b3310bc216820f08a1165e0fc84428b2b13ec1164593854a0bbc12a42b389d60dc426284af0565011e023801c8b230dc414188408b1f041c0d180ea8b170a042834589875a0dd22c1c0590af3016c36b4019846600642bbc475096115d607980ce8ae320ec2b7c281047d155641d823c8a2f09ac2834515895208aa289c07b001d14463f8825e856708dc15982608a1f016c3a7450b85061fe412f4503815a00da27fc301101113d6151805289e70bdc03144ef8326036a273c04100311396124823c89c7016c38444e181f2033a26fc0ef01d110ee21d842e89bb09ac26dc80104bd135e256846d072d135602c86ca872710cc1d5839289a3027c04a44cf84de097a22bc18301a50c6e141823e817b02f418d407988ae01e204dc0bd0135009e01385708377115c0dd40c1838a20aa021c0c1008501de05f8076886b115421a44a589c6135a23ac4a508e911ce26d847288df136c23744c78a1e1352253c50f099d11b628584fe88bf145427a445d8a2a11b222dc51309e50dc62778370869f13841a7445989be0d3a229c4dd069d02ee2248389075102ae05d80aa88a3116426841e788b6079a227c45d10591116064851087ab03241ea405581920152027c0c9009d014e064805280a3032402840a7818a029a1dcc45f07710ede22f83b6876b117c1da43b388be0eca221c45b0889106622e841888831164229441788ba105a20ac45d082902e606180b8887f116422843e388b2113a1f0c45b08850e8e22d844086d3116c21f421984320d3c27284a686cb02b401c435f85220d7c3c983cd0fbd) (ReplayFast.packedGroup 6 0x73c20a4435886a129c28d46d983da081411745a98792212a27bc3c90b5111b602d80590db10e561d683830b120e5423684f6912f016c02c86e091170f1441d85b680ab0a7402a4125844a086c0ae8124806b02d40568035025621dc0f1486b850e053c23d485b815a01aa428c627048e18a240dc24b049a1d3a380c071068b0d1416b460581a205f4210420d841a02e2301c0590d8d17d613583bf0bf1178603e822e8bbf1d5c13687708bb702b4047445986620ab416c84a708b1172e056806c8b77075448545b380f601b2082c101020a08ba2d8c7010792246a2d6c223038a029a2d4c2ff0bcd15ae373856780b61b522b2c81b01bd007e00f891c88b7007c22d4511803e255227fc01f11c10b8600f82e081f7007c07d40ff803e03fa267c01f0c09122600f88da890b007c4454143803e050a241c01f112d11ce00f88aa888b007c244436d803e21aa05fc01f017d0dae00f8850800f007c00340c1803e03021b3c01f06d908be00f822e86c301ec46640b3816617821acc36f0a210146028844510b50a2e1c584fe84c311cc27340c985fe0982063c13b01ad03161c384ce818703cc0684087857e1012014c02901c5007e2d680c9018a021c2d888eb003e050424240878b5a021c4ad85ba810f021c1ac8361010a0c32043c0c7018616b404385cb00d606bc1b340878b5a17d42dd85df06b2030c1b580c70bb6180c2d9828b0506021c02085a900d601b40cd82cd0905021e06480c3018a15942b380870ad5180e1ac836b0512254a2fac0c3018a02422f6c287047511ee017847b01bd16b62d683668ba703cc06f45ad8186031c035806d07ea0b340cd88a500b6174c2fa85ed0b590d9e1b383590186031c16b806c8beb030c063806b00da066c0d782cd0ba617d4241c0c9018e002400580ef0482120a2f6c5f500020d9c1b582570bda092424180ef01ee0e04301495b86b2030c06283610122023c0f0830a92a7032406180389267073408fc16b023d2186075816501d901560b8805488b70b9c193836c841b083403841f983f20e8a197c32f08850f4e21f83f685530aa44a943a182720492085c1310216035a1bbc20d12650b860fd822f02d605b400441b781ea091c1d288610476101425984bd096a0c64406845b08c603441bb80e101be07940db82e107a605dc0c584a108ce0b1c1d082b5084123860de88e092b310e4458842d067a0c74186489980f622624abc1af01d5029e02f80630652029a4aac31d067a0db2485c90b011d254e0ba805092a304c40a9812688270bac204841289e713cc1ed494f84da0982209c41305ee01c4036820d0361070e0de81c307b1253601f8016929706241e0838b0ae52526047833f012921a60b18868928f065c06c4455813e13d20f5c22903d502f622a80bc8fbb0f343ee4945808a00324a1c14b005d21a604b821102b9219e04f808e885710e42154865827620e22e4c2a50b91205e08480ea874f0e0c3d74347874e0d1a1cec439073917a621c814107390d1e25a87e3047617a406f427b90ca056424088b5024e0774083886881fb09ec43380fd102e04c41a3471b87161c6a4a0c13b090d23a60c188e883a3045c0e8493f848e03d4241493d85ce0ff21a3c347045d24ee1c08173076d220e1c586b6906b091c41a88829273101c1eb488389261274441493788c6220a390c3890e4104fe09f81d5025124d6077889e8bd303bc2f44933837e06c2498c21508810e9e1d583a6925f10e41ee40fb89de03ec117492d833e20423e6c0ef01c10b961c583890f9901e6172807892570f1c1e6874a8e031c041e2891a8a0b04b40a5880685870d0c21f4275830609d2160c2c305820862188c505062113be09b84ee8b6b219c2da4929880e0f6a493c1391071249609c80da894b12942504923880e0fda490c3c70e51247e20380db104b0f6c1a8c35107b1181611788ab03b604922dac27b0c0a03f440b80eb01b2058c105889b045d03fe2da80ff01b2209406b491d9136001a443c887027223aa48dc6f907861bea48cc77f07761df23fac3870fe9245e0968486922b0f143ba491383461a2228cc3830a31236e0a988da910703d444148db82ae236a488c3c90ed5243e022801e921b070c20c457d850615f418d44a7894e0b1a239c4730925241e483822c921707ec094490984e2156a483c7ef0ab5197632e84aa8fbb0f041e587dc920b0f0439946018492180213ac43304e9240e3a983cb0f5124063bc83cb0fa5220e0678883103923fe022801c91fb0f341df87848c03180443c48fb879a0f143ad48f9849208ea47bc69d11eb0f2c36048f3877e0f34351436986d216621c8c247101a1fbc22d80cf0ab60e441ba48f1826604a2477c09f00c121561ae832510a913d600e84f5004507de0cc81f700c123b61c5857091d70314064801c91d303bc0684491845205721cbc38b0502179a13ac0d3072e11b4248427384e6013401040a584ea029401148e7814604f400e48e586c609dc42a48e382ae03b2470c203045d137e24a814b09be034228ac3870492145246fc38304d6162a46ec3051011236e11781a50d13041407546878d120a0434348d9850210120e9c28103a5235e1c1837080a7059c02948d5842610fa469c0a5059523461c58370919f0c0413048cd8212003a465c24904690bce16582f300bd))) (q (q (ReplayFast.packedGroup 6 0x1bcc07a84d7033e1b6a2b1c6e70d92158c2a2c5310dd21bd436d838704d6067c1e383630a8a1f9c1b887ef04f203bc07987ff0466187c2df8241128a1a2a2b1c6c90db6067c2b186f70312254c40c861f01de0bdc129807b0e0201aa2b1c013057e0f1c2988561071617e22b0c26504da17a432a455f80b61b722abc3870fcd154e02d86e28a9b016c365453f80b61b7a29dc19f0fcd14e607987e68a6701ac2fd8070897301c407788c686230c4425c453188da1bc2297c0ef12ad137e14384de8803100445780d08a5b12d43f1823d11460382295c2bf048212a226fc389051e137c21242f7801e0bdc1c04529831a21f2292c56f050215ea291c0e90bfa131a288c1af102d0ec621c84070b0a0a844508381076213fc0f681c507f2113411744f3848e21c2270c28507a9135e07082470fd104060258101001113563578287050a1eb222cc2811081114626a873287ef0fdc48683fe80a70a8c029444b8d760eb435c4441853e095221dc8b9025510d64bc85d68857028c42e432f879a0cba214c05b0eb5106e3fc822e882f016c36344118ea6016436a44098416080c09543f3808221aa13ac92904ea24e21f8c43d07b10f5e167831a85cb0e0c17243c382aa056c00386d9025105be0b78126873b0f0c1c68424872701ec053438f870e1fb413584d686f70a0c1ab437980b619ea1b1c3c704590d56124856c8687124c24e88c0867f04f409243058646212a181c1cb11390c061808781060a1db2180c30106061dda197c3bf07921e420ffc1ff065d0cf60a785f0863f125449b431584d61fb411982bf04820e4a189c2ef0a210c36095882d08e50bd60d7807285d7101c2638381054a095a156c21f12110a864ac801285370b24279429787161ff203bc2e300ed09761c685a884b7206c42840b386aa02ca05ec355017908861c3825c84270f34270420f869624c207dc95101f508161fe834307f107a60a98852820f041c208837c82eb059c42b815c82e70844105806a820724ec1bd40bd86c606b416b409d833e24fa04dc221019d02361848366810b084c102842c8077166410181b080570c5422c4013887224bc1eb81c9002607d409a822f03ba10b40958213000d004e21c83d7073a0e641508103011a0d2c10a8013085e10ec1b3840908a1004e081839d011a08541a5843907320a6c1eb82a1017a24bc0e4838f079e106c0f68429045e0ec40b9816902ea00ac498803b081202e41b3808501120c4c009809b0a6214b429485330a560ab416f81e90869026e04d854d0aa614fc29c8525052e000c04e40138a76155c29180130a5d023621c842d08560c7c19f808d0619040e21c83d7073a0e6415080bd125e0a8421c8073020610b420b84fe8207072410783f306f2040c22040bd85d602f421583f104b502f618f833906cd00ae17a8254804f009c2b1855f00561582009c0130179040e21c835502060cf421684ff026a0e6420bc3b10765040e0e48353085622c4107844b09fe105c0d883b102060dfa2d1c2870b450e4e49c83930b0906ae1c1884e834b06ac0d2822e817f15fc05f873689a7088c09e88e0837311c43f7801b046e0264456407783720b1c03b84d292ff016c31c497d82e60462106c20d00d925ee383805b0e3125e626184b50add24ce1e4822c87bb10cc1ee4457832e20e44a3893307b508261fe83f904120b0a0b0c09f00bd02760b0809c87bb115c1ee497785a60b541b34975859a20fa4b9c0ad12e301ec03545778aee08da27bc38d09ed25be1c6828309ed25b619482ca92131b64108808e90e30e1c48445b7848e16da3fcc10d01ad122e1c5887081570f0c3fc40438086122c05544ff83da13fa49ec1650452087c1b64327880e24a419383d885e30bc449e496b850608ea12fc285071609b412f48dd871a23724b4c4ef01b2036c0b5822e8fb705c402740c78276031c094812701b621fc0b286d889c30f1c1e087da844f092c11384e08a0b121c282841e92cf05fc0be881892bf108411687e3101a257c070496584da136a149c05700b60a4c3734845850221122f6c383084212d42f64605891e1812149c05b00ae1bc4374805b00ae091c14986f9078e1fda149c38b07be091c02d805712ca1bd42e285c312360994134826d0caa259c14983cb07821bec2f486f68527091c11a8421116e12d416c829292cf12ac25a82810475259602b805b04d6246c374496392161ba23e6c19b0f99015601b80550079258644981a9042201aa149c23d047608cc19a8293084d257e0bb80d092bb01ec4aa495b84e217e24a9c0f312a525560078009054e09520fbc1f700c5254e0cf88199032034248ec283074912b612484ac91c304a409381db03aa238248dc28107490dd607c8374907b0924079883c92170e1c1358906921309ac30348eb850a1ab2468c6770f8624243f784768fef0a043fb88d088bf091c22f448d8ab608cc22fc24d0c750dd6068837509191126125844886eb03e412580d1091e12d422f823b073e0dd2470c153045d17fe1e0848c80c317fc03048db88e2139a414c8290d5522ae04f801c895b08cc232c4ad098a175a04ec09d00261192179c2f300c922961e483cd0dc9212e19e830a86930d241a0806c8c630dbc285451b877e0f3431844a783de113e0ee822e882b078c102873686f30de422742f785ee) (ReplayFast.packedGroup 6 0xfa43bd826b0c02175c285862d09860b342d984790a910fa61c5814f0506037415e84c30bae097c1328663028205d401043df8ef2091c3a943d7870e10921ddc14f050612d43f1850106360fb4408437f870e0dfa1d8c3bf0cd10e4602b876c871f01642ec438180be25b4031436d84be209c3f2436b84be0e2c2304363846e1fc412f434780b2099a19ec6010c410c56437822f08e6214a181c12b0252058c0ae821b08750bf61e086bc85430efc3ac429381de0904007427f850e0cf20bac175024d09ee1e283cd0ed1099e02b87608497092c3fb40bb829e02ea122c3eb07d21492090c303024108ae02d8292836f22d42348159034606a41b6410582ae041201dc1b70ace14c401d81b7048a016c08a86e4807709140db85310076016c36f826b086a0ae446f403b8076099c1b982f712ae06bc11588bc84cf06dc122803b0a62099c2cc855284cf14c42a9838b078a0dc425d827f07ae1a12122c579036d08ae4308533060601ec09041b7836e1b9c01d82a104f608ac37d830f07be0dcc374868b0a620a0c1c685c50b860a342d185510842141c17d82fd096a099c213824512d509ee298827b0d161ba417b86f5070e09ac2df84c10fde21e4288861e85ef21bc0f485cf045e069447142a5896a23e20dbc1b7054109fe0ac889310ee0daa0dbc03b0a6206dc37c86e70b621ba437d838d109212bc3ff827f0dea09ac43c85bf054a187a13fc6fb04fe1ba2160c28111f10a960848875116a052c343828e84ff0e3442484bb05020a3c42088f9029621d439b860c84d30a0c47c41b78d9206dc37c86e70dee1ba4298803b0db6062413d868b05060eec1c5828d1082150432a889b105a06620dbc5310df21b9c37481b70dea0a0436d83c707a906de2988013057e0e2c17b85610bf1057e44a8852822b0a0427b403b822a00ec2a6411580761b3a03cc28109f2162201dc1b70ace06dc08a88a5007614c420b81490abe0e34499880d102603d406781e508421f8c02d881d0fce097427b85bd0b721b5c100815f0366099c13f82c1114d00ee0db8567022a06dc187803b0a62105c4528079029214c417f838d112e08e42bc4079914a052417f838d080e0f3c1ef8933084220343f1805b0ab2230403c852700f6186a11cc371095e132c2b685e704721f7a0dbc6e7022a14c40db82690de61bd4115896284d314c408a81b706c600ec36486f504d61ba436d822b06e208b4257880d09f621e411983150c3e090437b81890be106de08a803b07be14c413485c30b8a1bec379838d0dd208ac0db409b81ea026a134c6e904560e420dbc907114e22dc28e826704d20b6413f84268137091c140823b036e026a149c2930de508ae37d83cb0db504561c085670702105c2988115054a157c29f826b04560f3448d86d684570e1c48588b3045a0afc40687ef102608ac0c185c70c3908d615a8234854b04541c084170a620a942af83b1068e0b140e186ee868f0e2c453838e854b004c15f855f106a15e208ac03b0702105c2988115054a0d1c29842a5880e0a9429f43b1877e0f343704347912e0e7429f41158a620d1c1c5886f0a620dc42108425076212bc3f184951182225c162805b0ada17e430d824104da144c3298117022a050442b822e868f0efc1e686d7068e1b821d8c0130a560ec21f7c977107d0ede2238524873b0e1c16285f487030e04150438f8dde1b5c2ff857a870314c41c086e70dee1ba41ce86f70dea09ac1c3838f0db50e7636d83c107230e2c140842110820af44628654871f0f042c54381807614c420386e70d921ba41a386f5054b09d40968127029622541ab87e301be03bc2638381054a0eda1abc387095613f418a427584d60e1c13a82bf071e20bc219818311410d1e00983b1057e090446c42bd8a020d1a04ec28106ad00ee01d85670dce00ee04e8553007602742d88531029215e4118c38d09da132417f82cf11160af4118825c8293016c372409d8df21b3c01d85310292066c36485b10df60e3429c861f06e21ffc11687ef084214241ce84630dd20384077809d0dea09ac2df82330d1609044a286551082202409782390b2a10741f7437f84d616fa1b1c38d070e1bfa0e1c2470fed052601d85310d9216c437d838d073a118c2a286e90db6067c04ec0e302960a0439b88410ca900ee2b581c30aa6070c0a484d70a62153420b803b0336157c07a80e1093a125c25d880d0b6e15ea01dc3c5033600ec04e86d10da6242c366409d878a157c07a85570dda0b3c04e41c38df21b3c26b81490d92070c20042a18de60a4c36d41c38a621b3c01d86f30dea03d41c386e90db60e441b1403b8872070c01d41498292158c2a9416f848216a20a4c6f90dce1b3c26b85310d920a840cd86e90dea0e1c13586db078e0d8c3f3842106e21fbc07780f30fc61ffc119861f01c616fc120814b0d160dfc4a2812710ee05bc0a442f7878e1b6a150c19b0a621ba415086f70db606244a988190c3e03bc1c58281102a12ec11d824105ed0a8621c82a10406070c0d844d789ae154c37c44d789ae1534367409d8dfa027436f45f181a216a6077851289af158c26b45998ae20e1c29f4571859e0f142b845638a6215e416783c511d9135e37385630d92151426b84018dd21bcc37b86db01ea091c0c484008af71bac37788bf0dad135e00982bf0dd2)) (q (ReplayFast.packedGroup 6 0xac3bc809b0ea50556040844082371d84019c05b0065024603d811b127a024208dc07b12ba144c1ad82e905de01862e58060812304642d681bf12e500ce0488007006600ac3b780590076078420f8487015a023c0a5815b02aa04b40fd822f10020e2c2b8862f0f0e01fc0d3806a818312ac11a8420812314141a34033800e00ac06e874f0ec603d404880330236096412d85348067000401940918ebe09b4048836f084d02463af826d07160a2c404803b01070be40f0858080670d1c314865f00f602b404f8435109a172c22280908057020c060800704ce00cc0158487025a107c0a581fd1002252c32441fd80b600aa060c00704ce00cc0158487025a107c0a582430106016c40086390716191c13a84f10c95020e0038267083e121c019802b025a052c40084428067107c0ad81e1090e00cc041831508e603042dd81fd011b083c216402b84ce121c096841f0296001c0158083011a200420b862d0a360e2c08bc281056d023600382670056020c243812d083e052c2344083890e107c0f0803308e60f0c0fe81fb085e0c1c1794033822e020c0b7800904a60944019808f012e0284046416f822e2322015c267090e04b420f814b000e00ac20b880102de18b2121c41f02b610e418a8433032222820b7c46910020e2c1408571057a18cc24780cf01a603bc0c1829a80570f3c243812d083e052c18983dd018205bc3b685e50bc61d4c3bd877f07160a0407882bd048a12ac261858d0b0e1fb41108243005505be0a5816f02960e2c14080f10ae20af43ad878b0956130c3f682b1044105be3b8838302dd03060ad840708fa045c06083f108e505be3ba83c502dd0f763a787610ebe1d941c5826b04ea09ec23b88b30b2a203415f83dc81e30e2c14080f089070f1c3dd447d913e1724263447b87061f2a189c1e10872004c458847b085a0944189447b883e056c18a8433022e227a234c8010c51118605685cb0b7601fc239444792ce257a0bbc24901e609b441e823302ee1972221c05b0c7d10d604f890e856f10842f384b5056e08fa213c2b3056a0aec3f943038fc620344604267868e00ec2ec8267068e00ec1c8830300ae18b41a184bb05810c0e01d8007068e099c1c880570606198c1dbc26d0bae182421a84c304820b343f183b6883b084c48c426780760d1c13342eb8bbe199a14dc29b05d50dae1c18640868f016401d4337848224d2186c2cd04820eda181c07b008a002449e8117105a113c186417d8ff61aea078c2bd0841004621c88a0800f00440038347007605f420f8487029604b440386b8800f03c40088303000e0c6e02d86aa800f0d1c01d817d000e107c24387fb029604b435d880104d6186404f881f00f60afc0b08183105d001e20f8487029604b440080070c310676166843482fb016c18140f180220c0c042c05b0d6500461a3803b010a0c0c00880f103c2107c3fd805b0f46052c268886705f202a43cb88290fc205fc23e40f183c2107c243882d11e204b40a584d110ce0c1c108822f00fa05844778801037a064431b82cb05ce20fa008c34700760214181801101e2016c0f087fb0a0a20b447887cf09a2219c17c80af0fea08bc15f807d11dd03c602d80438a0a1f02008c08506060d1c01d836b03c2107c24387fb105a23c40a5812d00b6004406980cf0aea060c0be817701de010c141858707aa090428986468087058403d863a8023052c008848f092612d423c87e3083a0a0c40080df01c625ac18d802f006203c40ce8243066e010a20ec4af10ce0844117807d0f6e166c4774379815e219a1b5c34700760214181805b03c2107c243882d11e21344433814b025a0c1c1848211045e200403e863f02c2045c0de848300e102161818347007602142828379090e04b420f814b1002016c0038612810b0c0c1a3803b00b6107420f84870a0a02143d0812d029609b4213864500f622640b980ef018206e424b80de810b0d1c01d8487083e052c04280070c7203cc020882908f502161a3803b083e121c0b1812d0606109c2218283000e02141b58648810b021432383d504ea0f1c3254443800e18ea213c0f304c1001e03d889902e6045c170800700bd0dae1e0836a883b107c0a5848700b604b4400863f113203bc40243b78a261f3441f426184da0984067408581ba02140ae430386060edc1a3803b083a141434f441d876e0d1c01d841d0a0a1de220ec41d088603d41c5814f09322074213849c888710741db8347007603742438135083e10ec0ae838b050a0be404288fd0bcd05be445816f09310ede1db8303868e00ec06e81e1083e121c181816302ba0844433442785761ffc24543b7883a0d1c01d83b70d3222241c580dd0d2e107c3fd843b0296193c17c82bd0986253a1f4c38b0ae21a921dbc427076e0fa43a9443b83c2107c4348486876f0a0c1c5814f057a130c24581e105f20adc1db8430884f109c3b0443383c222a420f442781ba1d3c20f84870ff6058c32f815d06d60f7c042c4390109107634d83470076107c2438163025a052c0f080dd02ba22241058211011e027c04c8661002a25c43154417900218aa072c28501c90eee1c583bb09d10c86216832108850fb61e283bf0f1d0f7e1df8766868f01642e08059068e0e4402b83ed0ef20f7c07a896b080312f423187e487db1d4c141814f0716) (ReplayFast.packedGroup 6 0x16c09080e50f3a1f1431f8189078205b612485ed0f860dd409f816d0f8111a641d843483531f640d487d288c3016c30c42918476101425a82bf0842004c14844498506092426e44458ee61db41aa8750824300ec090820f0ba1048610780e5024201643b687530c5a0924141838b10e210144b2877b057e198c009836285ef18ac21a87508243083c02c87530eda039431682490efa10d41c58871097620541b8877b0efe074c17b8120886b0a1c47c42fd879a0bf2217c64904921e9220ac3cd078e1afa126c24d0e11024e04c809281cb105407287610d321dac3af889109ed105620a805b0d5910ae45e81af0a65105602b805b00761eac20a8797007e099c339441580b61eac07287bd071a0f2c3cb88eb108219cc1b183d50f6d0da6269848884cf134c13342ad83d20ab21b1c1e9028215fc22a842b09e90ab648982ac84c3090446640e581ca1d843a786990ebe0da4130862900b21b5c20f889106c620b43fd84890eca09ec1ea4363883e055c0a584870cbe023412f83630912130c15f801f027e140449487650a321d8a130c70900b21b5c243812d050a197c046852f04c10da63af8767058a105431480590dae107c24381e102ae054c1b1865f105a0504244822f06d21a2220ac2c50ebe016436b8487025a0a1432f826d0aee139a1f6c6a10ff6193a126c05b0e390396072824c832b065442c424d87da016c1264285905a107c243809f02ae054c00f85e100bd09363cb86ad0ce620b431d87ab082a1ee41c58285085e136c12687b500ae110c01d8153083d10be132826b0bd21eda20ac3cf00ae00ec20f848703c2027c0ab801f00ca13421f6c05b0ce60ef6416826780f6244c13340e580ae016c37487970d5a121c3d5812d04da039401f84c111b618ea158c27b090500fe03d826d07160a1412f89650982090423887ef001608dc01f82bf0562005a1b1c26d06c50e9e136891a86e70924442436b802a1c221a0c38b0f890cf61c583830f850cee1c5847a863b0e2c1d3431187160daa184c0590c3506ae0d588470bad0bce33888df0cf90bb63eb88df0f4d0b0e1c58117052f0ae415d8296854b015c180414980b20522145c38b07121f22144c3a50ef1095e00a871c80cb019418e82f281670cec05942538f520b043264239808a0022110c82b084108261e6891083a71f743c083bd0ef90426084889f04a2148a0d1c51d08420a94322414f8f421e8c224863881e322ac20a404984da182200ac97b0092068c3868691050e0a3438f838b01e2015c01d81e1083e121c0a5812d02c6053c0ae82110416023c43389710132195c00a8622829f25ec0e9814f035e05fc2a341d392f610d428e825303521c8a0a7c3d50a3a1c9417b872281e31c7c1c582870e1a10bc1ea851d0e4a1c8c02b803b027e05b4382814f01e106a609f816c83470124176805b0d1a1c2c1c582b705720aec2be416d83d2110a0afc2c512b501260af897b0e1a012438f816d06e61c14015820f015a107c24381a30b7611cc14581a7058601ac0e5847c834702b40f0841f0b76160423982f9034e0884161872482db1c34107870d036e1c14394871f0502107c0a583ed104101260af871f0e1a10bc024820f12f61cac1c48281015a16ec1b884bb0ade23e416686230fd611840d381ad006e049c0b6822e8093057c38f82810e561c3439481d300760124382819f07da0c442b74049815a1c7c4bd855d10c60a74144834106761fac2c081a90346075411781e900921c94311826b0c01057e4bd805b02be1c2c14082090c0602b420f85bb08e6069c161806b0e2201fc135833c84131c2c1408715059e016401d81e1083e12042c0814b0e060c2412b858c82bf1c2c1c58281088a1c5c1e482ff04721c4c02c851d00761c3c20382210e22057c10442218502235c3ff8220858721bc20f80ad08e601f40354209827e0b0c095820903b6069c11742c382b611cc0d387eb05860fe221dc2f90875111638b8715013a1c2a221c58f055904860d788bd12ae2184090853285db0a04143868e83a71cac39481d30e3d095e0cd82ec817724b424d80ba8207095c081443d835e12e44ab42ed815a0bb43f54439907623e221ac3cd124110be1e583cd0e5502ee14380ba86cb00fc1b244278796193220ec5a7011d105e1c582b384da0aca204c92d104e03921f6c2cd03810f761e583cd0f510e4602d86e6868f11cc095431584da0972046c1e1083e121c21988b90b7610f4046431380b61b3a183c05b0e750af613885168563026440f42ad845e0a6e0ab8892805700ac003872285170f043ee8749000e1c9a13ac92b0e65099e4b08101045d00ce019841c84b723ec3d383c70ea5094e34884e10e4907062e587eb038210240d84245800e1c1a121c38b0e8108d61c5872084630e2c1c487428457015c298411f81b2047c06d4177831a036208dc38d1105032e1c3838d0f19026e1e28230812308741564043839616b2019c3cd07d9001e06580068057001c386871d0e32091c14087f7074a10141e0826b057e1c9c0098724800f00cc01580430f82010c04d80330056001c06e822b0236078405688670f4219ec04881770c8908ae021803300561ed208dc20f0135010e08d80330056010c1c8803a841f015c01d411b813603d408d41fd80ae08aa08dc38b088d026e08d80330eda)))) (q (q (ReplayFast.packedGroup 6 0x38c4a380ef017a04340cf805b067a1f9a086c05b05da1f1a071c1d301c60782081c6a90f2a1e643cd866f04de1022071c10109de0604117806503a6040c08680e300b60cf2071c19f00b613ac21284c508c6015c071814b083e1bd4298837f0d1504364438103067613ac262805b0d7e1f1c12f86808207040c02d87a50d560eec3ce410380b61e9a032c1dd089a10c42cb842d03fe019205ec947021a044c0cb81011252101c16483f1045e113449183f9017a040a0f4c1e907be1d820f4c3cd07821ee20f0c0dd110e015c02d87ab0ce61edc374843b1015074e2778101030211cc11781dd0255069617e81a4836f1dcc1df876c835f226406b41a991fa1de20d2c8f30d39068e0a1841a830f016c090417d82fa0e1c1c687be830304c43fc40e984320f34074417f8786049a0bec7af070a1eca0bdc3c9079a1e320bbc22f02bf02d44b8415780b6016436f411b84de237208bc75f04fe1dba08ac13103b608ba088c3bf02bd04261c58458820f0f740e9410583d6000a080c11102ed03e60db800281db005412640eb870a256a052c0a504e60fba072c1d5067d030614185e6803f007c361404f878a0b3c07c85a30c85007e00f86b4800703940018014807f0f341e5868280630f341e0867e800700c4072803f0d3a000c35381150d35000e018803f0d3a0404075800301ca1a6c444804f0d3e14441f4404f8716091c48d896504d60fb201fc10101d600c400180e5007e013c068805b0d821acc14088410ca2030443a814b051e0da435f40c18d72246c48582650d7603040a08272807f040407580310006039402d86b3020a0bf401f80ec820b107c0ab814b090e058c096838b0502210421282210ca212541d587fb105a034c225822f0312041c35e41018062083c2ea40d182360342076c6bb04d6237c48d841502121ae2075c03106361a5a01fc13f03d203ac1af8433006500c607681050062039400188890076104402c876d071600fc03d8663085604043bf811700660a440ca824708861de208bc0590eda0e5c1de830081db00c40768002820b000c0188057007603b609f82ac81d70694075810501d903161e683c10f49023614180c48063045c1b7808d01ca000c0bd87530ef61db414184f304d61de431885bf10ea0b34261814b08f214041d4803107ce02a417a877e82f703940bd83bf06de039415d82b9056a15f441b81510ee6091c084876e82f70a5c3a84117811a039408b87530ef6237c3b64117811a03940018121111205ec28e81170ee21dbc03d82610bd905ee0a68750811b05ec00183cb078e0f34072805702fe060401d828d02fa061c141808d034606143ec84f302121f4a0d1c1e10a950236109808d06bd061e3e381af050e151a0bec3cd0f3a20a412d81af0a8d05ee00180e500b6015c01d833d09d613140bd833d084212d40be828312d60f5428e824106c21f3a0bec7c3101e17b403d82610f8105ee3d1879d050e031413382f282db0e2c0b641218716061a074c3cb0f9103060a083b30735021e1e684268007000c043869d0182000c1c580e5111205f2060c0030d36021e0728121000605ec04380e90506068c12480c1071625941c58249050623e42028439096e0ad426288430cc61e041318423118a0ea2060c24905060e2c4b2824911f212d406087fb0cc5068e14181a882fb0a5c15b40e9858618b2043c17b0006039431581a30ea209240be8087044e0864074422786be11a20d1c0e50ea209240be816d010f004c448808682fb224447c84b30fde11120bdc0e50006068c1c5828302fa089c0bd877a844f0a0c22481a982f61d4a0d1c00301ca068c0d482198eda0f243bb41d38eba0f243a941a985ca0dc425d82f68347000c090862b01ca22443a887710c0209c41428660830f0e0c3b84185865e074a0bec62d02f70a5c0a6416d87121dda0a9c62d079218d20a8c9150ed905361c582b681f30e2c042c283056d007e362809d0d71000e042801f0006048407280f908c2013c0a640f981f205341b783cd082a1aac1248487025a0a0447c8965044e12d432886b906ae05f20a6c38b06e212ec160831a81f3186430b83cd05020e2c42082850c1503461c486b6810b007c042404f879a23d200fc00302420394027838b003e0a0c02d80d1029a016c0a88449086a12d42108605079603e40d441519206164412581af059a208c3d0414d8c7219341e585a3035e068c166882281a30a0c1af83710b22141c2f384bb062e0cc44b5825305b60a6406888f90bd617bc3d3828f029a137a068c2830c7216bc2d5864b01a20a3c0a6c185030e05440a68218803f013c07282830242121c20f81e102ae0a342a5801f02f61502046c2850119013e090805b01ca05b4027805b0c7e1f243ce83cb08d1013e20f863f02a60a141468677009e0a1c020852082db05b4145c05b051505b61b7805b083e078431f81530f3a0a140b68677009e05ec020851e81d309241b884bb08de08f4166843c80070394001808505fa016c30c86ab04921fda001c12101ca016c1ba83410782062400180d185060e2c22c8507045a0dc4132880d0976034c21a812d1066184a001c3c103120a0c31c838b045a10941b8880d08fe12ec068896b01de000c4a180e8868303941ba805b024210bc3d2864905060d044b284490cfe1f54142836286eb) (q (ReplayFast.packedGroup 6 0x4e4455845502e2035a00fc011003e08241e4835f065e0f344328197124e20e44a3817b123e19b409680ef04e202f43c4401f910e13bc013801f008611cc042811703b9021600f8011004e0196277803d808621b4098803c8087063402180d8807b11cc11780b50079009e00f802700ab04e404f804709de21ec2674027803e13bc013804f8a52040a013c01f002200662778019015a00f4081812310fd009609b81d50249007e277801f004e00944928392804b007c01280110216065c09d832b11760442012c0270b060094008805b01961dc41c28776804f015400880b3009e24940638026809f007c0ee804f03b6027c04883a0809f004405980c700aa009e21084b500b622240e1814e803f004400f809901b604ec2c180a1004b016c0428830803f00440638099124a036406d80ef025a007c0be809712d20404032401f813201540278925018e09e41e780d90fb6036c0b580ef00220374172828d018a087408081cd03960f8c0ae8259076a018c02f812b05560b24194808b01120d9c1a682cd116e007c26a80270aca06ec012404f8132249402740c5802202cc0624099818e00440cb8099110e016c3b3865f0eca1dac16280ea8133221c0cb804f818e0154008805b016602640e1877508d2013a02ac05501aa04760ee815b022f04ac101817681ab015427781dd01aa249403d81ad014e02bc03540d581aa015208ac32b02230ee442f835d03f2220206ac1dd00f606b40358173040e0e840d780d5024d038e29481dd09de01860718211041625c202ac0610222249406c84ef022a010c4b484730256081c02a411589de036449281e1020504460c68061032611cc0088111110e04ac0f18207007b00f401b829d023904460c68193020711cc071c12b022a049a037c131045d018603080110165018606e801100de036c09d803300c20374008806f01b604ec01980d9018a08740e681cb037e018c1c0835305ce10fc1fd40c581b203bc0088969012f076c24c87e70296066c0578097011e0c1410b406f80de004402d816c8167031c172406f832e01bc030c58300c20216042846c80df064c0c6801100de08bc0d6805c80df031c09880d701de05c4455805b01c5017605781db012e023c191805d06160ce403740a182920e140ab406580b60192030c371095e016c03040838ec20f2c3de407980f6017c17081ad02bd00ce0cb89471072247c01940618c2a1a8c1aa86988067047c22b81cd06a100c61d183988033160405685db01420c2c19c85b30165004600c803100f203140198865110e09e403c80611072251c0b5803100221d8c1da874f0cbe1d941368082818b09ec3b04079803200c415888870066219413c8019079a01e40308839128e05ac0188011076a1edc3da826b01070eb42a7407980621e5a030c0310ebe00c400c83cd0f5500ce01881e9003100c64438019006600c403088651072251c09680ef0106031408186650cce091c03c4103850209b414b8288818b1dbc3b880c50cc1020e3aa87510eae17340d54061806200cc00c8061036e06a412380490762198a018c033003200c44328839025a020c4a380ef107204b41e681030502044433d867d048e09ac1ca411181ba0d6415f81fe82071f0c3e08677018b09c405ec2470729020e1e687a10ce21e743d1826f035500c61e083cd06de018401887c50fa209b41238607093e07f404181a48067006408080bd09de074c0198865128e00440778113018a054414b866306da1a72062c36f078e0f343eb87c7082a112432540338066060411780c7020502f612d80610023065c00880bc80c3031415087528033006403087530eda221c331826d0eda1d8407bc38b0b15026607b86a080cb197c3b282bd0ec5006608b806100ca031c44381d30132044441c8197025a006432f876504da0e1c0dc822c8033048433385df0f060e94123815704fa0d9400c4121870e09ac485822d03721992088c09902221d941ce87668223044433385df0f060e2c4834111870e242c3c281110cc902663af876f0ee219841388121120d019608b8061018e221c0328947013203bc443811301c7222407183d50d420db433340e38ebe1a6c33083f30c55019644380650133026407187650f061a8433385df1239038e1c3821301c61a62109c0850566197a0e1c1211112070a032c4ef110e04040c0822f00ca04844448421096a053c0e1c3d505d6141a0a7c75f0bba1dd208bc0610ea201843a780c7110e1d5c2e688450ead03de351839d0d35038e485869e81331dc408b869a80c3016c03087ab01c60264443867281331ed43cb8099018e1eda04cc26d070e0f5c116895b08ea1fbc15f8885091a207c120807b01322534005406180c203dc0e1805b01c6237c06387ce81ef031c443806101ee016c46840f780b6038c3e0406180b6038c10980c70f421e8c1c3814f01de03dc31c807b03d6144c4ae80090d560bbc1ad82e9008a01820a7c7a3070e1f9c0cd88ed12ea053a109c05b0f39083e253834683ff065c2e3845683c3072c0d381e083d710843f1837109761644186896a83c3216c02141dd89de042c294822e82070774226810282ef13bc085852902ed0436200880e82070c8421840e3818e13bc443810101c620e44a380bd0262129c0778347021a040c18e853b0d6219d41b687b0821b) (ReplayFast.packedGroup 6 0xd401b404f800e025a01cc0390019008602280bd004100c605b80308073011405e807b004308e4426802105d20d1416b8031869200e2006c0bd01da010c006835f00f600c402b805b007623bc15f805f009e1aac45980830d75013e000835f00f6017c02d804f03d61e5a027c00100f6013a02fc00100b61e74027c4a90526111a018c00100f6010c1af803100c6013c3af876d0eee222c23689330482058440688e9001d013e02f800109d607ac26287610ed6013c2c1826504d620cc0a0876480c700043b481eb0ee9017e3a7875d06f61d4a018c69b0d321a7434b86a701361a92010c83f06ee16ca006c0bd001a086c10e821f035a00840cc883f12e20b4c10a83f9080e04644ae4021801a06b401080bd001a087410f805f0232018c01883da80c702f4006821d043e04640d682f112b9017e00681ad0436010c02f8407114224a419380a107fa081422d83af07c1017e00681ad004301ec031805f05e2234a006c02100ce01a403380210086003411781f500d5003600681a700fe01c41668127038a003c120812d00d901be000855480db060c02180ed01a60004247880d096a08b411e803280d701ec1118195014607dc011832505960d4c20582d307a501a603d8859045e069c06a81d080cf010c0338069017a01ec0b088ef115620cc0f3804d064a09dc0528399034e25f42c9800e80d3008405e806900d6069c03d8119041a0d4c4aa406b80e6223c1ff4069804201aa033c02100de019c034806b85aa0b4c05c807b017a255403581a7023101a603d820d00da0d4c1a583f680cf01bc0968021008602f4040822f023207ec0f7808f12920254185835b08322554033806907f902060218185034e01fc06a83fd05a625540778001094603b2037c02100de08bc0d3807f01aa0ff4102806b05a602e406c895480df008402180bd044607d40a38119104a00c6209895c8043012c010816b086d00860068126803b00043f3400d808601bc112804b02c605940b48009001a008400e808108820cb414f84c7006209da037c06f01b6052c02180ed017a08bc072813d067e00ec18781ed01be035c06640df80860a92037c0db008602f40c2806f02ca037c203811880df010c0c280db017a01bc209840712b901be05e806f01be012c0b18009001a055401040df845e0cfc0f981ed07b101be44a815c806700cc03740db817a124206cc1c502c1035e0778001093103560e681cf081e10344aa40d188e6017609e805d025103362a18537019a14f2065c26b0e8d03260e381c50471031611f830d047502f62da80f8815b00041b840a780021082021c011000e03b2017c73f0022001c38f4001815a029c003838b02da00041154027848a1d72000c043005e04d40568027014e03cc0968575091e1f8c06f814b0002050406280070fca0342053c0a701d902b605380bc805f121c093812903b600bc11480a701f205741c4838b015a029c07c8027046a08c41a184bb00fa1e7c03682cd09ca1eca017c12903b6049c0a58487014e03e4021813f08e608bc076816502d2059c0218027046203441a1838b005e020c064402f804e03cc1f28041005e0e7c2b440c9871219e2062c59d111a140a053c0c70087061c19e4027804e010a050c407125222842c2820507fa094422d404382da0a2c013c0a70142029c4a8802701921212013c0a7004e0314188813b017e121c02140c983ae113a062c0fd110e0412013c0a7018a25440ac8481024e04ec013831101ce13fc43e40c5814e028600880c70141029e05380bd871603e404540a7800e029a05ac72f0167016c39e40a7802a1c6a050c383048502660a188ba8117022c39f409780b6095a048c00700c1023602d87388117016c398408988a2015c18940858e7e1cf43a3873b0e8a13cc34a40838afe05040ba88e701e101e61e683cb0e9901be104876080cb0f243c440618022005202ec1f111fd01561e68900809f0e34064403d859a14b2019c3cd010500960128131127a035a012c025004f04dc107402582fe036a00fc10f031d0066089847d117500464438019002213bc29484730066042c03d8177014e13fc09540118022007c0838019004a1ea4355879d0f2e0e340f54025803e016c00c80e3082100664438025002201940088019004b007c0088107004a1aac33887970022007c3d480c70f460e141b887ff011a1e72012c011003e016c3a8875d0d2e25bc3a7401f910e009c008810b003e04ec43288bb022a036a00fc025004e007c294801106be06140cb8839128e247c07789010106043403c88f6804b009c08e801f004e0094008804f035e044c0fe402789de009c00880250079009e06e8011004e0d7c0428184804f031c013404f8f021dec331876d02361b6a013c025003e0044013804f00ae1e041c2877a809f1bec1c286f4804f007c012804f06e2015c3ff80270d15013e3b0877b0c5a14543b640278caa1bd4374808d0a6100960138025006713bc027402581ba0094013852900c20772013c03300aa009a019c0dd0022031c02e835f0066061202ec01100320044059805d01b203bc063801f0022025c4b4810100fa018c15f84a908be1f0432287b50a2a1f3a02ec4ef003e00440c6842506e2118c25780890fca2044077819b01ae017403740898ca2186435683730d6502164328032804f))) (q (q (ReplayFast.packedGroup 6 0x172c0cd83f500790056161801a801b000c008836a80130014001801101da000c0048007001a00c405687ff0022008400c801f002a017c00b401f8076193446e863e803300240108003000e0034132801f0282016c00c401f8046009409440198c8e09ac31f400d801a0026001800700120d7c0c2803f01d209b400d891b0092011c19b80728013016c00486130c7e042400d40098036000c008807300ae03bc01d851300f60904004806f054e0b342e58050802b015c00f400f801a198a002c01b0006004400a800f004e092400180f3005623e401a8601096612f418c846b101a118c00280c3019e038417181b507a207940bc80188057000c00780270066092401682330632029c24780c307a203cc03b800508de11ac24e84b30ba6038411e820103660fac0bc82d9066a00aa019c249000603cc25a845d0fc608f400280e1059a01d40cd8070805b03cc12484ab096212bc25a845d0fc61254056823d000a038406180cf07a20b6419a81b507d605e40f282d1094a062a007c0270492000c00788c3100603cc03f88cb080a12ac19a845d0fc600142e980e105ba06d410083eb02f200ae16881a108061362013c249004e01fc0138249057220da013c2b504920abc037401f804214c200dc00301ba007c0158027005a000c00f801a805b002c006863a803f009c02c805b003d009e01380330082197c019800300221c240198003000e010c01c84c50ebe00b43b540438006001c1044041804e1d84019c00301ba016c01585f70be619cc00d80070f7a00e4056804b098a12bc24a87ab04da2214034806b009e0b7c199829505f6114c1a784cd097e0b1c0c488130186093a016c2ff00d5009e28787968027004c008862d0ec21c343b6800d000e198c3a9835f0211004e0098751002600b40088033013a009a01bc0110c42001c31a40338e9e004e019801100b2004a019c02d006618ac01b8611008209b412e863c806f00443108007008500ce01683c5006600dc16788ec80870f1404d84170cd900de01b80418022001c38440378ed60c5432f40338ebe0f14167805d01ba02b403184bb048208fc13e80590a621dbc03d859d02de05cc0d8885a805b18cc3ad800d002200b41e48793000e1c52016c775082e19aa012c1f110d9007e01086d68033062c16384670941003e03080028017000c0228303014d000e0058003053603ea005c0f90007010c05a808b0e76000c063800f013e1ccc01b801f0e76003c05a808b00161a4c042806d003213144958038801702d4045802500f203da001c037016a022c020808900660084136807b000606742e5400384da1a4c0018283074a01b401680670e8a1ffc05582410e961614154800a8083022405a86250492022c0248032806f010439d8041006e02d40458055011204240194043816a0b0c0454041806e0efc05a808b029a022c14080b48027008401d40038006010c045800300861a4c076873d0506019c120826d00da13043f78237008620341d2804d00d20abc3a282750026033c06980ef07a2227c01b4013825e004c3a340338042196a018c08702a500be07c81c0805b02343a6402b8e3a004439e401b802200cc003871c802f004401d40138112005c02d801b00ca010c39680210cb2005c045826d0106004c15f804300421964396808b04da00ac00b8297009d00ae021807d0169005e4a0804301f2005c07c80430e65006e03e802b016a004400384e3003500ae048807d00561cb439a808b074e008432c402b80fa024400b401b802200ac017401780420254018808b012e1a4c00b80a9011e0a0c183826d00da0e942618479005a016c02087450c4a02bc0808098802f022c04b8693012a00c400d808f00b60a0c39d826d00da0e94260874508e2040400b80530125006e04580970d26023c14182f90a1a130c25a805b0e7608fc13482cd0b66189200bc01b002e04b402088bb0c49025e04a80310116016c39d808f04da175c26084710fde156c3a28097013f12b431240978a5222ec04c8053025a02c420e40318062025602d865a8063022c02d80ed006200dc04a873a80630f040c48030812b004c15f808f04da119411b4031922e00c2047c0b300fb121c09d80f880cb03fc07c4055877e2412029c1d903be068a007c08b04da003c05f865a808f240402a806480430084029804701f603e2029c021001a027c477816100a604cc09e8141045e06f40c8885b10aa2394165405382c223bc00688ab1066023c19282770e6e014c1e181bd10b5011e010809f00fa02540ea822f026622ac0238174812b01f4010809f0bb60cfc478822e811f22ac1518832810700dc16283bf009d000600080c0810300040f5407f800212a2039c001088d01b600085be80d700044a7406980022102033c00112c9018e000888a80bf0004467405d800222da027c0010bf10136000850a809700042124045800208b201cc00109d500de2cf8748806b000421c4031800215ca007c0cb0e7d0036443800d017a00c410e8229011201fc0b088ef019207140e4815d0012003c026887305de0df412a4031817a00340448031004208bc0258133115500c605e805d01c900860ed8378801b003401b8021000e0daa010c03501a200c403f8020806f003401c804f0063011401a80d1034e01fc06a803111aa0fe201ac0450b42) (ReplayFast.packedGroup 3 0x29c0058697002e189a004c00500060044004897a801b0014001801112f50026004800d000600140038751003600143ae809d0ea500360048005001a0e44001819f000a096c00e800f0006006c0cf801101de00bc03d8513059a051412083490b4a00a2007c003000a003c079897e801f000c0cf800504b60072006c01b0012000c002800700b61ea405d86aa8013001421487a6800b00140018009001a00dc316862b062a183c0108308801b000c00d800d0eda0edc007400d8006006c0068007002a03a4056804b0976118c00988890189004e001800d000e005407480a70096006c009831f0ede11b400bc07b10b6)) (q (ReplayFast.packedGroup 1 0x1cc07a80f30f4218e404080170d55000602d800500060034003810700020c7c0254001801a001436a8003000e1d7408380090eaa1d4400d82ff0002) (ReplayFast.packedGroup 0 0x5071e00040028003001a001c0838753014e006c3ce86e70012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15333 : (runProg 6 (evenMask 217) (s15333,get4 s15333 0) p15333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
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
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h69 h74 h75 h85 h89 h97 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have u81 := (R u113 (R u97 Z2520 97) 113)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s15333 := ⟨⟨⟨⟨⟨Z141,(R u32 Z1577 32),Z3054,(R Z6628 u101 101)⟩,⟨(R u75 Z600 75),(R u55 Z1989 55),Z3395,(R Z7020 u105 105)⟩,⟨Z1021,Z2313,Z3820,Z7488⟩,⟨(R u9 Z1273 9),(R (R Z2678 u114 114) u115 115),Z5730,(R (R Z7717 u89 89) u105 105)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 Z1647 96),Z3115,(R Z6795 u89 89)⟩,⟨(R u74 Z704 74),(R u112 Z2070 112),Z3569,(R Z7123 u89 89)⟩,⟨Z1041,(R u112 Z2377 112),(R u97 Z4020 97),(R Z7545 u101 101)⟩,⟨(R Z1383 u11 11),(R u55 Z2791 55),Z5836,(R (R Z7748 u98 98) u105 105)⟩⟩,⟨⟨Z354,Z1818,Z3207,(R Z6858 u101 101)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2138,Z3661,(R Z7157 u105 105)⟩,⟨(R u85 Z1131 85),(R u112 Z2432 112),(R u97 Z4440 97),(R Z7607 u101 101)⟩,⟨(R u96 Z1445 96),(R u49 Z2902 49),(R Z6320 u101 101),(R (R Z7797 u101 101) u105 105)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z1896 u5 5) u33 33),Z3326,(R (R Z6984 u89 89) u101 101)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2254 48),Z3761,(R Z7441 u89 89)⟩,⟨(R u32 Z1215 32),(R u112 Z2480 112),Z4737,(R (R (R Z7698 u89 89) u99 99) u105 105)⟩,⟨(R u85 Z1512 85),Z3005,(R (R Z6504 u89 89) u101 101),(R u85 Z1512 85)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u96 Z1602 96),Z3081,Z6712⟩,⟨Z647,(R (R (R Z2024 u99 99) u101 101) u119 119),Z3456,(R Z7074 u101 101)⟩,⟨Z1025,Z2337,Z3852,(R (R Z7513 u89 89) u99 99)⟩,⟨Z1316,(R u55 (R u49 Z2692 49) 55),Z5742,(R Z7722 u89 89)⟩⟩,⟨⟨Z310,(R u96 Z1652 96),Z3147,(R (R Z6830 u89 89) u99 99)⟩,⟨Z724,(R u112 Z2076 112),Z3632,(R (R Z7128 u98 98) u99 99)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2387 112),(R u97 Z4132 97),(R Z7550 u105 105)⟩,⟨(R u75 Z1403 75),(R u55 (R Z2813 u51 51) 55),(R Z5986 u89 89),(R (R Z7753 u98 98) u105 105)⟩⟩,⟨⟨Z385,Z1822,(R u55 Z3222 55),(R Z6866 u105 105)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u74 Z2178 74),Z3703,(R Z7404 u105 105)⟩,⟨Z1147,(R u112 Z2436 112),(R u97 Z4512 97),(R Z7615 u105 105)⟩,⟨(R u96 Z1452 96),(R u49 Z2910 49),Z6348,(R (R Z7802 u101 101) u105 105)⟩⟩,⟨⟨(R u75 Z545 75),Z1929,Z3339,(R Z6989 u89 89)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2273 112),Z3767,(R (R Z7454 u99 99) u105 105)⟩,⟨(R u96 Z1236 96),(R u112 Z2484 112),Z4795,(R (R Z7703 u89 89) u99 99)⟩,⟨(R u32 Z1534 32),Z3012,(R Z6532 u89 89),(R u32 Z1534 32)⟩⟩⟩,⟨⟨⟨Z247,(R u96 Z1606 96),Z3093,(R Z6722 u99 99)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R (R Z2029 u99 99) u101 101) u119 119),Z3491,(R Z7088 u105 105)⟩,⟨Z1030,(R (R Z2347 u101 101) u105 105),Z3863,(R Z7517 u89 89)⟩,⟨(R u74 Z1349 74),Z2750,Z5824,(R Z7731 u89 89)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1723,(R (R Z3157 u117 117) u121 121),(R Z6836 u89 89)⟩,⟨Z764,Z2089,Z3641,(R Z7143 u99 99)⟩,⟨(R u85 Z1122 85),(R u48 Z2402 48),(R u97 Z4172 97),(R (R Z7580 u89 89) u101 101)⟩,⟨(R Z1408 u89 89),Z2879,(R Z6058 u89 89),(R (R Z7774 u99 99) u101 101)⟩⟩,⟨⟨Z403,Z1863,(R Z3261 u119 119),(R Z6894 u105 105)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z2212 u11 11),Z3713,Z7417⟩,⟨(R u55 Z1168 55),(R u112 Z2472 112),(R u97 Z4632 97),(R (R (R Z7689 u89 89) u98 98) u101 101)⟩,⟨Z1463,Z2956,(R Z6420 u101 101),(R Z7820 u105 105)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z1943,Z3372,(R (R Z6994 u98 98) u105 105)⟩,⟨Z990,(R u112 Z2280 112),Z3774,(R (R Z7461 u101 101) u105 105)⟩,⟨(R u96 Z1244 96),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4929,(R (R Z7707 u89 89) u101 101)⟩,⟨(R u96 Z1548 96),Z3031,(R (R Z6572 u99 99) u101 101),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R u32 Z1642 32),Z3104,(R Z6741 u105 105)⟩,⟨Z671,(R u48 Z2041 48),Z3500,(R (R Z7119 u89 89) u99 99)⟩,⟨Z1037,(R u48 Z2359 48),Z3875,(R (R Z7524 u98 98) u105 105)⟩,⟨(R Z1355 u89 89),(R (R Z2782 u114 114) u117 117),Z5828,(R (R Z7736 u98 98) u99 99)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1770,Z3189,(R (R Z6841 u98 98) u105 105)⟩,⟨Z774,(R u9 Z2099 9),Z3647,(R Z7152 u105 105)⟩,⟨(R u85 Z1127 85),(R u112 Z2428 112),(R u97 Z4308 97),(R Z7587 u89 89)⟩,⟨(R u32 Z1425 32),(R Z2891 u119 119),(R Z6305 u89 89),(R (R Z7779 u99 99) u105 105)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z1867 u98 98) u99 99),(R u112 (R u96 Z3300 96) 112),(R Z6960 u89 89)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2243 48),Z3724,(R (R Z7436 u89 89) u101 101)⟩,⟨(R u85 Z1186 85),(R u112 Z2476 112),(R u97 Z4700 97),(R (R Z7694 u89 89) u98 98)⟩,⟨Z1502,(R (R Z2994 u114 114) u121 121),Z6448,(R Z7826 u105 105)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z1973 u98 98) u101 101),Z3384,(R Z7015 u101 101)⟩,⟨Z1005,Z2295,Z3799,(R Z7472 u105 105)⟩,⟨Z1258,Z2671,Z5560,(R (R Z7712 u89 89) u105 105)⟩,⟨(R u96 Z1558 96),(R (R Z3047 u115 115) u121 121),(R (R Z6576 u99 99) u105 105),(R u96 Z1558 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,(R u96 Z1599 96),Z3075,(R Z6630 u105 105)⟩,⟨(R u74 Z605 74),Z1990,Z3437,(R Z7021 u105 105)⟩,⟨Z1022,Z2314,Z3821,(R Z7490 u89 89)⟩,⟨Z1307,(R u55 (R u49 Z2682 49) 55),Z5731,(R Z7718 u89 89)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1648 96),Z3117,(R Z6799 u105 105)⟩,⟨(R u74 Z714 74),(R u112 Z2071 112),Z3579,(R Z7125 u89 89)⟩,⟨(R u85 Z1070 85),(R u112 Z2378 112),(R u97 Z4028 97),(R Z7546 u105 105)⟩,⟨(R u75 Z1394 75),(R u55 Z2795 55),Z5855,(R (R Z7749 u98 98) u105 105)⟩⟩,⟨⟨Z379,Z1819,Z3208,(R Z6862 u101 101)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2141,Z3663,Z7161⟩,⟨Z1134,(R u112 Z2433 112),(R u97 Z4452 97),(R Z7611 u101 101)⟩,⟨(R u96 Z1446 96),(R u49 Z2904 49),(R Z6321 u105 105),(R (R Z7798 u101 101) u105 105)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z1897 u5 5) u33 33),Z3328,(R (R Z6985 u89 89) u105 105)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2255 48),Z3763,(R Z7442 u89 89)⟩,⟨(R u96 Z1229 96),(R u112 Z2481 112),Z4743,(R (R Z7699 u89 89) u99 99)⟩,⟨(R Z1515 u89 89),Z3006,(R (R Z6505 u89 89) u105 105),(R Z1515 u89 89)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1603 96),Z3086,Z6713⟩,⟨Z654,(R (R Z2025 u99 99) u101 101),Z3464,(R Z7075 u105 105)⟩,⟨Z1027,(R (R Z2342 u101 101) u105 105),Z3854,(R (R Z7514 u89 89) u101 101)⟩,⟨(R Z1330 u10 10),(R u55 (R u49 Z2693 49) 55),Z5743,(R Z7725 u89 89)⟩⟩,⟨⟨Z320,(R u96 Z1654 96),(R (R Z3152 u117 117) u121 121),(R (R Z6831 u89 89) u101 101)⟩,⟨(R Z747 u11 11),Z2079,Z3633,(R (R Z7130 u98 98) u105 105)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2388 112),(R u97 Z4152 97),(R Z7551 u105 105)⟩,⟨Z1404,Z2840,(R Z6001 u105 105),(R (R (R Z7769 u99 99) u101 101) u105 105)⟩⟩,⟨⟨Z391,Z1828,Z3249,(R Z6867 u105 105)⟩,⟨Z883,(R (R Z2183 u98 98) u105 105),Z3704,(R Z7412 u89 89)⟩,⟨Z1148,(R u112 Z2437 112),(R u97 Z4524 97),(R Z7616 u105 105)⟩,⟨(R u96 Z1456 96),(R u49 Z2911 49),(R Z6406 u89 89),(R Z7810 u101 101)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z1930,Z3351,(R Z6990 u89 89)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2274 112),Z3769,(R Z7455 u99 99)⟩,⟨(R u96 Z1238 96),(R u112 Z2485 112),Z4878,(R (R Z7704 u89 89) u99 99)⟩,⟨(R u32 Z1535 32),Z3015,(R (R Z6541 u98 98) u105 105),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨Z261,(R u96 Z1607 96),Z3094,(R Z6724 u105 105)⟩,⟨(R Z667 u73 73),(R u48 Z2032 48),Z3495,(R Z7096 u89 89)⟩,⟨Z1031,Z2348,Z3866,(R Z7519 u89 89)⟩,⟨(R u74 Z1350 74),(R Z2755 u50 50),Z5825,(R Z7732 u89 89)⟩⟩,⟨⟨Z334,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3158,(R Z6837 u89 89)⟩,⟨Z765,(R u9 Z2090 9),Z3642,(R (R Z7145 u101 101) u105 105)⟩,⟨(R u85 Z1124 85),(R u48 Z2403 48),(R u97 Z4184 97),(R (R Z7581 u89 89) u105 105)⟩,⟨(R u32 Z1414 32),(R Z2887 u119 119),(R Z6126 u89 89),(R (R Z7775 u99 99) u101 101)⟩⟩,⟨⟨Z404,Z1864,(R Z3262 u119 119),(R Z6935 u89 89)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u75 Z2225 75),Z3715,Z7418⟩,⟨(R u85 Z1175 85),(R u112 Z2473 112),(R u97 Z4644 97),(R (R (R Z7690 u89 89) u98 98) u105 105)⟩,⟨Z1485,Z2962,(R Z6422 u105 105),(R Z7822 u105 105)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z1966,Z3378,(R (R Z7002 u99 99) u105 105)⟩,⟨Z992,(R u112 Z2281 112),Z3793,(R Z7468 u105 105)⟩,⟨(R u96 Z1245 96),Z2646,Z4971,(R (R Z7709 u89 89) u101 101)⟩,⟨(R u96 Z1549 96),Z3032,(R (R Z6573 u99 99) u105 105),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R u96 Z1643 96),Z3105,(R Z6782 u89 89)⟩,⟨(R Z694 u10 10),(R u112 Z2064 112),Z3501,(R (R Z7120 u89 89) u101 101)⟩,⟨Z1038,(R u48 Z2364 48),Z3876,(R (R Z7531 u99 99) u101 101)⟩,⟨Z1360,(R (R Z2783 u114 114) u117 117),Z5829,(R (R Z7739 u98 98) u99 99)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3190,(R (R Z6849 u99 99) u105 105)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u9 Z2102 9),Z3649,(R Z7153 u105 105)⟩,⟨(R u85 Z1128 85),(R u112 Z2429 112),(R u97 Z4348 97),(R (R Z7590 u98 98) u105 105)⟩,⟨(R u32 Z1432 32),(R u49 Z2895 49),(R Z6306 u89 89),(R (R Z7780 u99 99) u105 105)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R (R Z1868 u98 98) u99 99),(R u112 (R u96 Z3306 96) 112),(R Z6964 u105 105)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2247 48),Z3756,(R (R Z7437 u89 89) u105 105)⟩,⟨(R u85 Z1188 85),(R u112 Z2477 112),(R u97 Z4720 97),(R (R Z7695 u89 89) u98 98)⟩,⟨(R u85 Z1506 85),(R (R Z2996 u114 114) u121 121),(R (R Z6498 u89 89) u99 99),(R Z7830 u105 105)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R (R Z1975 u98 98) u101 101),Z3385,(R Z7016 u105 105)⟩,⟨Z1017,Z2303,Z3810,(R Z7473 u105 105)⟩,⟨(R u9 Z1260 9),(R (R Z2675 u114 114) u115 115),Z5681,(R (R Z7713 u89 89) u105 105)⟩,⟨(R u96 Z1559 96),(R Z3048 u121 121),(R Z6600 u99 99),(R u96 Z1559 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u96 Z1600 96),Z3078,(R Z6652 u105 105)⟩,⟨Z618,(R u55 Z1993 55),Z3439,(R Z7071 u89 89)⟩,⟨Z1023,Z2315,Z3823,(R Z7494 u105 105)⟩,⟨Z1309,(R u49 Z2686 49),Z5738,(R Z7720 u89 89)⟩⟩,⟨⟨Z308,(R u96 Z1649 96),Z3121,(R Z6811 u105 105)⟩,⟨(R u74 Z715 74),(R u112 Z2073 112),Z3613,(R Z7126 u89 89)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u112 Z2385 112),(R u97 Z4044 97),(R Z7547 u105 105)⟩,⟨Z1395,(R u55 Z2796 55),Z5856,(R (R Z7751 u98 98) u105 105)⟩⟩,⟨⟨Z380,Z1820,Z3210,(R Z6863 u105 105)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2144,Z3665,Z7162⟩,⟨Z1139,(R u112 Z2434 112),(R u97 Z4480 97),(R Z7612 u105 105)⟩,⟨(R u96 Z1450 96),(R u49 Z2907 49),(R Z6323 u105 105),(R (R Z7800 u101 101) u105 105)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z1924,Z3335,(R Z6986 u89 89)⟩,⟨Z967,(R u48 Z2261 48),Z3764,(R Z7443 u89 89)⟩,⟨(R u96 Z1232 96),(R u112 Z2482 112),Z4760,(R (R Z7700 u89 89) u99 99)⟩,⟨(R u32 Z1530 32),Z3009,(R (R Z6507 u89 89) u105 105),(R u32 Z1530 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1604 96),Z3087,Z6716⟩,⟨Z660,(R (R (R Z2026 u99 99) u101 101) u119 119),Z3488,(R Z7084 u89 89)⟩,⟨Z1028,(R (R Z2343 u101 101) u105 105),Z3855,(R (R Z7515 u89 89) u105 105)⟩,⟨(R u74 Z1347 74),(R u49 Z2698 49),Z5746,(R Z7726 u89 89)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R u96 Z1656 96),(R (R Z3153 u117 117) u121 121),(R (R Z6832 u89 89) u105 105)⟩,⟨(R u75 Z761 75),Z2084,Z3635,(R (R Z7138 u99 99) u105 105)⟩,⟨Z1095,(R u112 Z2389 112),(R u97 Z4164 97),(R (R Z7578 u89 89) u98 98)⟩,⟨(R u75 Z1405 75),(R u55 Z2841 55),(R Z6002 u105 105),(R (R Z7770 u99 99) u101 101)⟩⟩,⟨⟨Z392,Z1834,Z3250,(R Z6868 u105 105)⟩,⟨Z894,Z2189,Z3708,(R Z7414 u99 99)⟩,⟨(R u55 Z1158 55),Z2453,(R u97 Z4584 97),(R Z7617 u105 105)⟩,⟨(R u96 Z1457 96),(R u49 Z2913 49),(R Z6408 u89 89),(R Z7811 u101 101)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z1931,Z3352,(R Z6991 u89 89)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2275 112),Z3771,(R Z7456 u99 99)⟩,⟨(R u96 Z1241 96),(R u112 Z2487 112),Z4880,(R (R (R Z7705 u89 89) u101 101) u105 105)⟩,⟨(R u96 Z1546 96),Z3018,(R (R Z6542 u98 98) u105 105),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R u96 Z1608 96),Z3101,(R Z6737 u89 89)⟩,⟨(R (R Z669 u69 69) u73 73),(R u48 Z2035 48),Z3496,(R Z7100 u105 105)⟩,⟨Z1034,(R u48 Z2349 48),Z3868,(R Z7520 u89 89)⟩,⟨(R u74 Z1352 74),(R Z2757 u50 50),Z5826,(R (R (R Z7733 u98 98) u99 99) u101 101)⟩⟩,⟨⟨Z346,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3181,(R Z6838 u89 89)⟩,⟨(R u75 Z767 75),(R u9 Z2093 9),Z3644,(R Z7146 u101 101)⟩,⟨(R u85 Z1125 85),(R u48 Z2406 48),(R u97 Z4276 97),(R Z7582 u89 89)⟩,⟨(R u32 Z1419 32),(R Z2888 u119 119),(R Z6140 u101 101),(R (R Z7776 u99 99) u105 105)⟩⟩,⟨⟨Z405,(R (R Z1865 u98 98) u99 99),(R u48 (R u32 Z3280 32) 48),(R Z6939 u105 105)⟩,⟨Z920,(R u75 Z2234 75),Z3719,(R (R Z7434 u89 89) u98 98)⟩,⟨(R u85 Z1177 85),(R u112 Z2474 112),(R u97 Z4648 97),(R (R Z7691 u89 89) u98 98)⟩,⟨(R u85 Z1500 85),Z2991,(R Z6424 u105 105),(R Z7824 u105 105)⟩⟩,⟨⟨Z565,Z1970,Z3380,(R Z7007 u99 99)⟩,⟨Z993,(R u112 Z2285 112),Z3794,(R Z7469 u105 105)⟩,⟨(R u96 Z1247 96),(R (R Z2651 u50 50) u51 51),Z5289,(R (R Z7710 u89 89) u101 101)⟩,⟨(R u96 Z1556 96),Z3035,(R (R Z6574 u99 99) u105 105),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u96 Z1644 96),Z3108,(R Z6784 u99 99)⟩,⟨(R Z697 u10 10),(R u112 Z2065 112),Z3505,(R (R Z7121 u89 89) u105 105)⟩,⟨Z1039,(R u112 Z2375 112),Z3878,(R (R Z7532 u99 99) u105 105)⟩,⟨Z1371,(R (R Z2785 u114 114) u117 117),Z5830,(R (R (R Z7741 u98 98) u101 101) u105 105)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3191,(R Z6855 u99 99)⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2104 u33 33),Z3651,(R Z7155 u105 105)⟩,⟨(R u85 Z1129 85),(R u112 Z2430 112),(R u97 Z4352 97),(R (R Z7598 u99 99) u105 105)⟩,⟨(R u96 Z1440 96),(R u49 Z2898 49),(R Z6307 u89 89),(R (R Z7781 u99 99) u105 105)⟩⟩,⟨⟨(R u74 Z497 74),(R Z1892 u33 33),(R u112 (R u96 Z3309 96) 112),(R (R Z6982 u89 89) u98 98)⟩,⟨Z936,(R u48 Z2249 48),Z3759,(R Z7438 u89 89)⟩,⟨(R Z1199 u119 119),(R u112 Z2478 112),(R u97 Z4732 97),(R (R Z7696 u89 89) u98 98)⟩,⟨(R u85 Z1507 85),(R (R Z2997 u114 114) u121 121),(R (R Z6500 u89 89) u99 99),(R Z7831 u105 105)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z1977,Z3388,(R Z7017 u105 105)⟩,⟨Z1018,Z2309,Z3811,Z7474⟩,⟨(R u9 Z1264 9),(R (R Z2676 u114 114) u115 115),Z5684,(R (R Z7715 u89 89) u105 105)⟩,⟨(R u96 Z1560 96),(R (R Z3049 u115 115) u121 121),(R (R Z6604 u101 101) u105 105),(R u96 Z1560 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,(R u96 Z1601 96),Z3080,Z6672⟩,⟨Z622,(R u55 Z1996 55),Z3455,(R Z7073 u99 99)⟩,⟨Z1024,Z2331,Z3830,(R (R Z7512 u89 89) u98 98)⟩,⟨Z1312,(R u49 Z2687 49),Z5741,(R Z7721 u89 89)⟩⟩,⟨⟨Z309,(R u96 Z1651 96),Z3131,(R (R Z6829 u89 89) u98 98)⟩,⟨Z721,(R u112 Z2074 112),Z3619,(R Z7127 u89 89)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2386 112),(R u97 Z4104 97),(R Z7549 u105 105)⟩,⟨(R u75 Z1396 75),(R u55 (R Z2810 u51 51) 55),Z5864,(R (R Z7752 u98 98) u105 105)⟩⟩,⟨⟨Z382,Z1821,Z3211,(R Z6864 u105 105)⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z2159 u10 10),Z3668,(R Z7400 u89 89)⟩,⟨Z1141,(R u112 Z2435 112),(R u97 Z4484 97),(R Z7613 u105 105)⟩,⟨(R u96 Z1451 96),(R u49 Z2908 49),(R Z6324 u105 105),(R (R Z7801 u101 101) u105 105)⟩⟩,⟨⟨(R u75 Z544 75),Z1925,Z3337,(R Z6987 u89 89)⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2269 112),Z3765,(R (R Z7446 u98 98) u105 105)⟩,⟨(R u96 Z1235 96),(R u112 Z2483 112),Z4776,(R (R Z7702 u89 89) u99 99)⟩,⟨(R u32 Z1533 32),Z3011,(R (R Z6508 u89 89) u105 105),(R u32 Z1533 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1605 96),Z3088,(R Z6720 u89 89)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z2028 u99 99) u119 119),Z3489,(R Z7087 u101 101)⟩,⟨Z1029,(R (R Z2346 u101 101) u105 105),Z3861,(R Z7516 u89 89)⟩,⟨Z1348,Z2734,Z5823,(R Z7730 u89 89)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R u96 Z1658 96),(R (R Z3156 u117 117) u121 121),(R Z6833 u89 89)⟩,⟨(R u75 Z762 75),(R u9 Z2087 9),Z3639,(R Z7139 u99 99)⟩,⟨Z1114,(R u112 Z2390 112),(R u97 Z4168 97),(R (R Z7579 u89 89) u99 99)⟩,⟨(R u75 Z1406 75),Z2878,(R Z6003 u105 105),(R (R Z7771 u99 99) u101 101)⟩⟩,⟨⟨Z400,Z1843,(R Z3259 u119 119),(R Z6890 u89 89)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2203,Z3710,(R Z7416 u105 105)⟩,⟨(R u55 Z1167 55),(R u48 Z2471 48),(R u97 Z4608 97),(R (R (R Z7688 u89 89) u98 98) u99 99)⟩,⟨(R u96 Z1458 96),Z2946,(R Z6416 u99 99),(R Z7818 u105 105)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z1934,Z3357,(R (R Z6992 u98 98) u99 99)⟩,⟨Z989,(R u112 Z2279 112),Z3773,(R Z7458 u99 99)⟩,⟨(R u96 Z1242 96),(R u49 Z2499 49),Z4923,(R (R Z7706 u89 89) u101 101)⟩,⟨(R u96 Z1547 96),(R Z3025 u51 51),(R (R Z6543 u98 98) u105 105),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z1624,Z3103,(R Z6738 u98 98)⟩,⟨(R (R Z670 u69 69) u73 73),(R u48 Z2039 48),Z3498,(R (R Z7118 u89 89) u98 98)⟩,⟨Z1035,(R u48 Z2350 48),Z3871,(R Z7521 u89 89)⟩,⟨(R u74 Z1353 74),(R Z2759 u50 50),Z5827,(R (R (R Z7734 u98 98) u99 99) u105 105)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z1737 u2 2) u33 33) u50 50),Z3184,(R (R Z6840 u98 98) u101 101)⟩,⟨(R u75 Z768 75),(R u9 Z2096 9),Z3645,(R Z7151 u101 101)⟩,⟨(R u85 Z1126 85),(R u48 Z2408 48),(R u97 Z4296 97),(R Z7585 u89 89)⟩,⟨(R u32 Z1420 32),(R Z2890 u119 119),Z6168,(R (R Z7777 u99 99) u105 105)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z1866 u98 98) u99 99),(R u48 (R u32 Z3283 32) 48),(R Z6952 u105 105)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z2236 u99 99) u105 105),Z3722,(R (R Z7435 u89 89) u99 99)⟩,⟨(R u85 Z1185 85),(R u112 Z2475 112),(R u97 Z4688 97),(R (R Z7692 u89 89) u98 98)⟩,⟨(R u85 Z1501 85),(R (R Z2993 u114 114) u121 121),Z6444,(R Z7825 u105 105)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z1971 u98 98) u101 101),Z3382,(R (R Z7009 u101 101) u105 105)⟩,⟨Z999,(R u112 Z2287 112),Z3795,(R Z7471 u105 105)⟩,⟨(R u9 Z1257 9),(R (R Z2652 u50 50) u51 51),Z5391,(R (R Z7711 u89 89) u101 101)⟩,⟨(R u96 Z1557 96),(R (R Z3046 u115 115) u121 121),(R (R Z6575 u99 99) u105 105),(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R u96 Z1645 96),Z3109,(R Z6786 u105 105)⟩,⟨(R u74 Z702 74),(R u112 Z2067 112),Z3506,(R Z7122 u89 89)⟩,⟨Z1040,(R u112 Z2376 112),(R u97 Z4008 97),(R (R Z7539 u101 101) u105 105)⟩,⟨Z1375,(R u55 Z2790 55),Z5831,(R (R Z7747 u98 98) u101 101)⟩⟩,⟨⟨Z353,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3206,(R (R Z6856 u101 101) u105 105)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2136,Z3656,(R Z7156 u105 105)⟩,⟨(R u85 Z1130 85),(R u112 Z2431 112),(R u97 Z4364 97),(R (R Z7605 u101 101) u105 105)⟩,⟨(R u96 Z1444 96),(R u49 Z2901 49),(R Z6308 u89 89),(R Z7790 u99 99)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z1894 u5 5) u33 33),(R u112 (R u96 Z3310 96) 112),(R (R Z6983 u89 89) u99 99)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2253 48),Z3760,(R Z7439 u89 89)⟩,⟨(R u32 Z1203 32),(R u112 Z2479 112),Z4734,(R (R (R Z7697 u89 89) u99 99) u101 101)⟩,⟨Z1508,Z2999,(R (R Z6502 u89 89) u101 101),(R Z7832 u105 105)⟩⟩,⟨⟨(R u75 Z599 75),Z1988,Z3390,(R Z7019 u105 105)⟩,⟨Z1019,Z2312,Z3813,Z7482⟩,⟨(R u9 Z1270 9),(R (R Z2677 u114 114) u115 115),Z5727,(R (R Z7716 u89 89) u105 105)⟩,⟨(R u96 Z1561 96),(R (R Z3051 u115 115) u121 121),(R Z6624 u101 101),(R u96 Z1561 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15333 ok15333)
