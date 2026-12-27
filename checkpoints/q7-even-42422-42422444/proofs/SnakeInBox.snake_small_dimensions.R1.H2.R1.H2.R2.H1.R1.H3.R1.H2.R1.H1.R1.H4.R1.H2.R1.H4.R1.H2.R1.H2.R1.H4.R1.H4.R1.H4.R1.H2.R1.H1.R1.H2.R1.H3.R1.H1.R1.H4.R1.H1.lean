import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s37548 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3539273) (lf 1171593) (lf 1171593)) (node (lf 103915460059277) (lf 8043708253324154880046) (lf 103915460059277) (lf 103915460059277)) (node (lf 972891882211803272) (lf 909820594022334506) (lf 972891882211803272) (lf 972891882211803272)) (lf 2105553)) (node (node (lf 44531361898509) (lf 6420241635954756255760) (lf 44531361898509) (lf 44531361898509)) (node (lf 133053390700723) (lf 9371927886321861476428) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436465229) (lf 1126029660020228204) (lf 5436465229) (lf 5436465229)) (lf 9298226494919463764140)) (node (node (lf 101715094446217) (lf 1134993975837704220) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 141298385387532) (lf 12416622761) (lf 12416622761)) (node (lf 9002984002601856041108) (lf 107762072190996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144050661371822294)) (node (node (lf 2953117733) (lf 7379535385880762466334) (lf 2953117733) (lf 2953117733)) (node (lf 4228309039) (lf 141303754178582) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 13557350474) (lf 138003407790235) (lf 138003407790235)) (lf 140204310257855))) (node (node (node (lf 10268844169) (lf 3473761) (lf 10268844169) (lf 10268844169)) (node (lf 26941189349391) (lf 9298077846437966217268) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 1157554858552557618) (lf 1679437) (lf 1679437)) (lf 15369543845)) (node (node (lf 7674638256168252850316) (lf 9372026932528314974224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 9372062998708729348180) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432081) (lf 134149546344456) (lf 14027432081) (lf 14027432081)) (lf 16577896691)) (node (node (lf 49481915809819) (lf 837769590141796380) (lf 49481915809819) (lf 49481915809819)) (node (lf 67623924949035) (lf 1157562552583929868) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568621101206) (lf 134150485868566) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 136905641107641)) (node (node (lf 1384489) (lf 8043735266125826129950) (lf 1384489) (lf 1384489)) (node (lf 516153) (lf 945844442769276954) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 134151828045866) (lf 14832853205) (lf 14832853205)) (lf 3547567))) (node (node (node (lf 24191134990349) (lf 3506553) (lf 24191134990349) (lf 24191134990349)) (node (lf 3288719401) (lf 9371909859828724056118) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871749) (lf 13557309514) (lf 130305886871749) (lf 130305886871749)) (lf 15906726059)) (node (node (lf 14228553877) (lf 6862963498122637312024) (lf 14228553877) (lf 14228553877)) (node (lf 31339772796951) (lf 111061479989322) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 129751768203276) (lf 1744981) (lf 1744981)) (lf 68177774944340)) (node (node (lf 17044242358287) (lf 981897974504865820) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001528610987) (lf 945844441963970574) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 129752707727386) (lf 16711885001) (lf 16711885001)) (lf 140204578660539)) (node (node (lf 6789194545579406164104) (lf 7527055302971760164908) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1548449) (lf 17248321572) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 115461874925636) (lf 14967070927) (lf 14967070927)) (lf 3473693))) (node (node (node (lf 42882966880271) (lf 6420151563962208682000) (lf 42882966880271) (lf 42882966880271)) (node (lf 11879653521) (lf 9150566947541339553850) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 945866983227408458) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127639757)) (node (node (lf 118209782161559) (lf 9372062965723380514840) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 1098966828892192776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330785989) (lf 111060204470286) (lf 121510330785989) (lf 121510330785989)) (lf 134705544077493)) (node (node (lf 7010483411371519295630) (lf 8043555122140730982430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094074925) (lf 945844442366623764) (lf 4094074925) (lf 4094074925)) (node (lf 104575551798932480008470554) (lf 16510124068) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 114852675792889672658288700)) (node (node (lf 24741897609229) (lf 9298086849239174463532) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907840344261) (lf 1360001) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056857) (lf 137454792163436) (lf 1056857) (lf 1056857)) (lf 3359031)))) (node (node (node (node (lf 1368207) (lf 3539277) (lf 1368207) (lf 1368207)) (node (lf 130304007577741) (lf 9298113871936450363438) (lf 130304007577741) (lf 130304007577741)) (node (lf 5235114059) (lf 1098971778372239402) (lf 5235114059) (lf 5235114059)) (lf 1990885)) (node (node (lf 44533509398537) (lf 7527055287578597376016) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 8855419053356566134862) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 137455463571578) (lf 5436448841) (lf 5436448841)) (lf 925743)) (node (node (lf 7969714099905612644488) (lf 810742494416699420) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622809) (lf 882794047046451212) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 134150351650836) (lf 48934106587159) (lf 48934106587159)) (lf 1144050111280234678)) (node (node (lf 125905692598437) (lf 7896044219945569435678) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 91270270894106) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 2015398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056895))) (node (node (node (lf 13490135177) (lf 3375473) (lf 13490135177) (lf 13490135177)) (node (lf 97318524510375) (lf 9298113875234985246772) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 1157562555134066738) (lf 42336231399437) (lf 42336231399437)) (lf 16712081609)) (node (node (lf 29139004497941) (lf 774702701744455704) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 9298239996915272777818) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 81373255860236) (lf 1728595) (lf 1728595)) (lf 16846348531)) (node (node (lf 119859250970779) (lf 918836583665713180) (lf 119859250970779) (lf 119859250970779)) (node (lf 94905178124558541550665754) (lf 738678859104550926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 1107975678621679642) (lf 8120901717) (lf 8120901717)) (lf 69827377979451)) (node (node (lf 97318121824421) (lf 9150566932148176764958) (lf 97318121824421) (lf 97318121824421)) (node (lf 466993) (lf 1098966830100152346) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 7748515314347014651954) (lf 16980353237) (lf 16980353237)) (lf 3440913))) (node (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 9372080996614564446262) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871693) (lf 15839010924) (lf 130305886871693) (lf 130305886871693)) (lf 1126029664986939562)) (node (node (lf 47830836387863) (lf 7822230218754297856024) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 1157502079175065608) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 81373390077966) (lf 46734814781461) (lf 46734814781461)) (lf 136905641320661)) (node (node (lf 52228882915343) (lf 1144031961552699420) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001260109979) (lf 1157559254183215118) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 1108019659087446042) (lf 1794139) (lf 1794139)) (lf 9372081034555501134010)) (node (node (lf 3087368235) (lf 7822230229749414133804) (lf 3087368235) (lf 3087368235)) (node (lf 2105529) (lf 1157554857613033508) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 137452107808836) (lf 17114587351) (lf 17114587351)) (lf 3408159))) (node (node (node (lf 11745239183) (lf 711647907975233552) (lf 11745239183) (lf 11745239183)) (node (lf 32439284441139) (lf 9298239979323086733370) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 1157559258209747018) (lf 52232104534031) (lf 52232104534031)) (lf 132507057823917)) (node (node (lf 14429905047) (lf 783713199668314140) (lf 14429905047) (lf 14429905047)) (node (lf 3825655833) (lf 1125988426656464904) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 16509943822) (lf 117112149942421) (lf 117112149942421)) (lf 9150688575524852891828)) (node (node (lf 8191210140627843072142) (lf 7600842271570151194654) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389107757) (lf 135250735955988) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 11409866794) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245757)) (node (node (lf 59926672416805) (lf 8855419034664868462636) (lf 59926672416805) (lf 59926672416805)) (node (lf 125358017413317) (lf 141303083221100) (lf 125358017413317) (lf 125358017413317)) (lf 1827037) (lf 3375425)))) (node (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884109) (lf 9298239972726016966702) (lf 130304812884109) (lf 130304812884109)) (node (lf 129206509478091) (lf 1157562554597195818) (lf 129206509478091) (lf 129206509478091)) (lf 2007269)) (node (node (lf 82209907429036952849055752) (lf 9371765723749927010320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93091568025198314593337364) (lf 9298239990318203011150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 82472499068936) (lf 5436416017) (lf 5436416017)) (lf 1040463)) (node (node (lf 1269787) (lf 981879282806915100) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 945844441829752844) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441748119) (lf 90170020102166) (lf 119311441748119) (lf 119311441748119)) (lf 13872528070710125068344)) (node (node (lf 125355869667493) (lf 9297996769550045495326) (lf 125355869667493) (lf 125355869667493)) (node (lf 17114325179) (lf 1157522971104264218) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 1062964971921309778) (lf 6241869901) (lf 6241869901)) (lf 2105599))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105904783) (lf 9372026952319524274228) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551661581) (lf 945863684692525124) (lf 59928551661581) (lf 59928551661581)) (lf 136355549839560)) (node (node (lf 28589181566997) (lf 6420178589958019465240) (lf 28589181566997) (lf 28589181566997)) (node (lf 134702322458773) (lf 9372063014101892137072) (lf 134702322458773) (lf 134702322458773)) (node (lf 6040502355) (lf 11141218316) (lf 6040502355) (lf 6040502355)) (lf 16846315699)) (node (node (lf 33537051025429) (lf 981886979388424220) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393267) (lf 801729253887852558) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 909818394529316890) (lf 8120901657) (lf 8120901657)) (lf 68177976049722)) (node (node (lf 11879653543) (lf 9372026940224896368670) (lf 11879653543) (lf 11879653543)) (node (lf 96718788214909369626001440) (lf 1157562553523453978) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 134152364916786) (lf 8523604059) (lf 8523604059)) (lf 3408153))) (node (node (node (lf 13691617421) (lf 3539325) (lf 13691617421) (lf 13691617421)) (node (lf 7583703057) (lf 9371864826031473524794) (lf 7583703057) (lf 7583703057)) (node (lf 121509793800333) (lf 16375619700) (lf 121509793800333) (lf 121509793800333)) (lf 62129722466349)) (node (node (lf 47281013456919) (lf 8043618169236979400728) (lf 47281013456919) (lf 47281013456919)) (node (lf 105015642841255) (lf 9127075848) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 1107970180258152462) (lf 64327672045589) (lf 64327672045589)) (lf 134706483601589)) (node (node (lf 86441664369572614550798358) (lf 1144034160575987740) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224227824150620029082) (lf 91270270844948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905947) (lf 1062940782531280932) (lf 52232909905947) (lf 52232909905947)) (lf 9372076526007534436538)) (node (node (lf 129204361732267) (lf 8043618180232095678508) (lf 129204361732267) (lf 129204361732267)) (node (lf 9445588753034933305504) (lf 1125990077601628196) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 16510435402) (lf 17114587295) (lf 17114587295)) (lf 3506473))) (node (node (node (lf 11745353871) (lf 954842291477118992) (lf 11745353871) (lf 11745353871)) (node (lf 3892756531) (lf 9371864833728054919240) (lf 3892756531) (lf 3892756531)) (node (lf 114912858300559) (lf 1098993768604794962) (lf 114912858300559) (lf 114912858300559)) (lf 139104127590605)) (node (node (lf 31337759301653) (lf 900806791724777500) (lf 31337759301653) (lf 31337759301653)) (node (lf 8120639541) (lf 1157506477490077708) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 84672327663636) (lf 134704738771093) (lf 134704738771093)) (lf 136905775538391)) (node (node (lf 270361) (lf 6862999530218191224862) (lf 270361) (lf 270361)) (node (lf 16980091067) (lf 765700457405693974) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 1125993376472055850) (lf 122610245066955) (lf 122610245066955)) (lf 9445872513900345000124)) (node (node (lf 90673421238059478307651596) (lf 9372026947921477763116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1477229061658452036) (lf 141304022745210) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 1826977) (lf 3506497)))) (node (node (node (node (lf 21991843299337) (lf 3490139) (lf 21991843299337) (lf 21991843299337)) (node (lf 8707709976289488486540) (lf 7896026217641687826484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119860593524939) (lf 17248436274) (lf 119860593524939) (lf 119860593524939)) (lf 15906676933)) (node (node (lf 97316510998665) (lf 9371864802941729341456) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025331) (lf 9371909876321398472788) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948559) (lf 93467615510536) (lf 16174948559) (lf 16174948559)) (lf 1974385)) (node (node (lf 50031738740763) (lf 927837185984806940) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624193450035) (lf 1098966829160628236) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068439) (lf 107762206408726) (lf 135804653068439) (lf 135804653068439)) (lf 16712130777)) (node (node (lf 11745435815) (lf 8043699237328807100446) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 10335821850) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 107763548586026) (lf 6241820701) (lf 6241820701)) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969082510) (lf 9371846809433940754486) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 114912724082885) (lf 1157559257807093828) (lf 114912724082885) (lf 114912724082885)) (lf 136355549610152)) (node (node (lf 117110136316053) (lf 7600770210677578252312) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 88520619204628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119861130461395) (lf 1107983374263664652) (lf 119861130461395) (lf 119861130461395)) (lf 68727597867093)) (node (node (lf 85837127663781805736280084) (lf 1144016568389681180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911276715) (lf 10805690382) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 97866870046746) (lf 14564384921) (lf 14564384921)) (lf 139105067163867)) (node (node (lf 11879653541) (lf 8043618178033072422952) (lf 11879653541) (lf 11879653541)) (node (lf 1564833) (lf 1157518573728776228) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 9002956961756329164850) (lf 6376054815) (lf 6376054815)) (lf 3522841))) (node (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 9371873833230728282170) (lf 16174686383) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 2105590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 61579966644268)) (node (node (lf 100615985504407) (lf 9371864807339775852568) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418967) (lf 909815644542287880) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400518164) (lf 93468018163726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905641074869)) (node (node (lf 105014032031895) (lf 8043537107742221467678) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094124085) (lf 801729254290505748) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 111061680865316) (lf 50033349713947) (lf 50033349713947)) (lf 68727329366077)) (node (node (lf 128654538801323) (lf 7600977387255553949740) (lf 128654538801323) (lf 128654538801323)) (node (lf 5100863557) (lf 107763280912452) (lf 5100863557) (lf 5100863557)) (node (lf 778321) (lf 16510500946) (lf 778321) (lf 778321)) (lf 3506477))) (node (node (node (lf 927837191354318991) (lf 7526983229984559317008) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 102266796671155) (lf 9371873843126332932172) (lf 102266796671155) (lf 102266796671155)) (node (lf 114363102478478) (lf 1126015366369067090) (lf 114363102478478) (lf 114363102478478)) (lf 9298240007368016167116)) (node (node (lf 84628054252200188107194376) (lf 963857187447488540) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 1157509776025010188) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 7231925398996240449556) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983)) (node (node (lf 1319057) (lf 9371756724247253647390) (lf 1319057) (lf 1319057)) (node (lf 4228341815) (lf 17248206870) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356763) (lf 1062947379735265330) (lf 138003676356763) (lf 138003676356763)) (lf 8523833407)) (node (node (lf 130304007577771) (lf 8855274920576303972398) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 11408850977) (lf 114912455598217) (lf 114912455598217)) (lf 1810593) (lf 3408201))))) (node (node (node (node (node (lf 1237129) (lf 3391821) (lf 1237129) (lf 1237129)) (node (lf 130303739125901) (lf 8855364992568851546158) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1157540564364312618) (lf 1663051) (lf 1663051)) (lf 1712289)) (node (node (lf 26939175854089) (lf 6862963493724590800912) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 9372026965513663807564) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 1157562559026380908) (lf 5436465225) (lf 5436465225)) (lf 9298240007367613317292)) (node (node (lf 119307280490633) (lf 1144001175226662940) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 765700456734605324) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 111060607123476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1144050661371822262)) (node (node (lf 3489988645) (lf 7527109338470707314718) (lf 3489988645) (lf 3489988645)) (node (lf 4228309023) (lf 1125988427595989014) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 14094221394) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153061709118423230))) (node (node (node (lf 11342585993) (lf 3490145) (lf 11342585993) (lf 11342585993)) (node (lf 34637770743823) (lf 9371864822732938641460) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388921925) (lf 1157559256599134258) (lf 44535388921925) (lf 44535388921925)) (lf 16175112393)) (node (node (lf 7674638256168252850312) (lf 9372062961325334003728) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702322573477) (lf 9372026971011221946454) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948553) (lf 16509894664) (lf 16174948553) (lf 16174948553)) (lf 16846332147)) (node (node (lf 120409073901723) (lf 981884780365135900) (lf 120409073901723) (lf 120409073901723)) (node (lf 67623924949019) (lf 725160913396727822) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 16510009366) (lf 5973401685) (lf 5973401685)) (lf 9445854497302812229816)) (node (node (lf 31338833158153) (lf 9371900839435329765406) (lf 31338833158153) (lf 31338833158153)) (node (lf 516145) (lf 1157540563290570778) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 16510173226) (lf 14832853197) (lf 14832853197)) (lf 3383707))) (node (node (node (lf 41783321034765) (lf 3539321) (lf 41783321034765) (lf 41783321034765)) (node (lf 3288719377) (lf 9371927874227233570870) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 17248632906) (lf 112713566560397) (lf 112713566560397)) (lf 16846250187)) (node (node (lf 116560313385109) (lf 7527046284777389129752) (lf 116560313385109) (lf 116560313385109)) (node (lf 34638307680279) (lf 134151224172660) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972369477) (lf 134149814779916) (lf 48933972369477) (lf 48933972369477)) (lf 68177774944308)) (node (node (lf 34636696870935) (lf 981901273039798300) (lf 34636696870935) (lf 34636696870935)) (node (lf 138001528610971) (lf 1062938032275816462) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564270233) (lf 134150754304026) (lf 14564270233) (lf 14564270233)) (lf 138005018534075)) (node (node (lf 1400875) (lf 7600842279266732589100) (lf 1400875) (lf 1400875)) (node (lf 2105533) (lf 909817295487451172) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 129755526299716) (lf 17114587355) (lf 17114587355)) (lf 3490077))) (node (node (node (lf 42884040622095) (lf 7526956208386795044880) (lf 42884040622095) (lf 42884040622095)) (node (lf 16174686377) (lf 9298140900131284402234) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 1157540566511796298) (lf 1695823) (lf 1695823)) (lf 139104127639725)) (node (node (lf 12282224791) (lf 9372080980121890029592) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 1157559253780561928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206611) (lf 115458251046926) (lf 134705007206611) (lf 134705007206611)) (lf 9298276040563618513108)) (node (node (lf 8191075032088930599054) (lf 9297933719155262193694) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094074909) (lf 1062938032678469652) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961242) (lf 137449960325156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672121417788)) (node (node (lf 59926403964965) (lf 9371873825534146887724) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377247941) (lf 2105510) (lf 125908377247941) (lf 125908377247941)) (node (lf 729121) (lf 16510779508) (lf 729121) (lf 729121)) (lf 3506487)))) (node (node (node (node (lf 1368215) (lf 3359055) (lf 1368215) (lf 1368215)) (node (lf 103915460010125) (lf 8855419035764380090414) (lf 103915460010125) (lf 103915460010125)) (node (lf 6040420427) (lf 1157559256062263338) (lf 6040420427) (lf 6040420427)) (lf 1990891)) (node (node (lf 82208726765350394861289480) (lf 7600842263873569800208) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64324987412501) (lf 9150566958536455831630) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 76974940848136) (lf 7583965261) (lf 7583965261)) (lf 8523751503)) (node (node (lf 7969822190145161576596) (lf 837764092583575580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 10805673996) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 16509992980) (lf 52232641470487) (lf 52232641470487)) (lf 2039929)) (node (node (lf 125906229502117) (lf 8043618172535514284062) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325111) (lf 765700457674129434) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 16778575994) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1056893))) (node (node (node (lf 13490266249) (lf 3408241) (lf 13490266249) (lf 13490266249)) (node (lf 97318524510351) (lf 9371900851529957670964) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710733) (lf 13154656324) (lf 59928551710733) (lf 59928551710733)) (lf 16712081577)) (node (node (lf 46731190542357) (lf 837753097467166744) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 9372026973210245202010) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033618231379) (lf 82472767504396) (lf 50033618231379) (lf 50033618231379)) (lf 16577880275)) (node (node (lf 14631256219) (lf 927843783054671900) (lf 14631256219) (lf 14631256219)) (node (lf 94905178124558541550600218) (lf 91270270795790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 765703206453198874) (lf 5973385241) (lf 5973385241)) (lf 68727731871803)) (node (node (lf 101716168335525) (lf 9298140884738121613342) (lf 101716168335525) (lf 101716168335525)) (node (lf 1056825) (lf 1157559254988521498) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 111062620389426) (lf 16980353229) (lf 16980353229)) (lf 3457297))) (node (node (node (lf 11543904397) (lf 3441021) (lf 11543904397) (lf 11543904397)) (node (lf 7583703085) (lf 8043681238323460374586) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323589) (lf 17248911468) (lf 130306155323589) (lf 130306155323589)) (lf 1941613)) (node (node (lf 47832447000599) (lf 7896017195049270280216) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 725160912994074632) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158293) (lf 82472901722126) (lf 64327135158293) (lf 64327135158293)) (lf 136905641320629)) (node (node (lf 52231030431771) (lf 1080983764853276700) (lf 52231030431771) (lf 52231030431771)) (node (lf 138001260044443) (lf 1125988427059118094) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278171) (lf 882796797436133412) (lf 51133398278171) (lf 51133398278171)) (lf 9372081034555501002938)) (node (node (lf 3892674603) (lf 9371765739143089799212) (lf 3892674603) (lf 3892674603)) (node (lf 1450145) (lf 1098968479837356068) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 115462277578826) (lf 14967038111) (lf 14967038111)) (lf 3490079))) (node (node (node (lf 13892722831) (lf 783705503086903312) (lf 13892722831) (lf 13892722831)) (node (lf 31889461510195) (lf 9372026955618059157562) (lf 31889461510195) (lf 31889461510195)) (node (lf 5302214671) (lf 135253487525962) (lf 5302214671) (lf 5302214671)) (lf 139104396091597)) (node (node (lf 963870386419859607) (lf 810734797835190300) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639543) (lf 725157614727577612) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 137448483930126) (lf 134704470319253) (lf 134704470319253)) (lf 9298262528114529304756)) (node (node (lf 1318945) (lf 8043564129339985739806) (lf 1318945) (lf 1318945)) (node (lf 8389107741) (lf 1125988427461771284) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 945849391376908330) (lf 121510733439131) (lf 121510733439131)) (lf 139104664527037)) (node (node (lf 33538124849165) (lf 9298140892434703007788) (lf 33538124849165) (lf 33538124849165)) (node (lf 125358554284229) (lf 141303620092020) (lf 125358554284229) (lf 125358554284229)) (lf 1827033) (lf 3408193)))) (node (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 9372026949020989390894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129207314784459) (lf 882803394304573490) (lf 129207314784459) (lf 129207314784459)) (lf 1876165)) (node (node (lf 79724190736521) (lf 8043618164838932889616) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593222676) (lf 9372026966613175435342) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 84671522357256) (lf 7583965201) (lf 7583965201)) (lf 1040431)) (node (node (lf 32437673631771) (lf 1135001672419213340) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232299) (lf 1157540562351046668) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804653068499) (lf 11141300246) (lf 135804653068499) (lf 135804653068499)) (lf 1693423836756377656)) (node (node (lf 125356406538405) (lf 9371783745845017919518) (lf 125356406538405) (lf 125356406538405)) (node (lf 12819292335) (lf 882794047985975322) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 135254024437842) (lf 8389369947) (lf 8389369947)) (lf 2105597))) (node (node (node (lf 110512261243017) (lf 3506545) (lf 110512261243017) (lf 110512261243017)) (node (lf 7010555477762724118670) (lf 8043618185729653817398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 1062957275004371012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 136355549839528)) (node (node (lf 46181367611413) (lf 6641539518842936737816) (lf 46181367611413) (lf 46181367611413)) (node (lf 6936804533563976614036) (lf 9372081028500401651824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410953392339) (lf 1062940780920668172) (lf 120410953392339) (lf 120410953392339)) (lf 16309182643)) (node (node (lf 51129237069845) (lf 1080966172666970140) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399583387) (lf 1157522970298957838) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384981) (lf 945847191548346394) (lf 14564384981) (lf 14564384981)) (lf 69277487677498)) (node (node (lf 12416524455) (lf 9372062969021915398174) (lf 12416524455) (lf 12416524455)) (node (lf 1564861) (lf 91270472278052) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 16510238770) (lf 6376087583) (lf 6376087583)) (lf 3424537))) (node (node (node (lf 112161729937549) (lf 3359103) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879702701) (lf 8043708259921224646714) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 17248977012) (lf 130305886822541) (lf 130305886822541)) (lf 68726792233005)) (node (node (lf 47282624069655) (lf 7822320290746845429784) (lf 47282624069655) (lf 47282624069655)) (node (lf 105015642841239) (lf 10805641224) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 90169483231246) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028069)) (node (node (lf 86441664369572614550798350) (lf 1144046255204073500) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9224227824150619963546) (lf 141298385453076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 93469494558756) (lf 52232909840411) (lf 52232909840411)) (lf 2072701)) (node (node (lf 129205167038635) (lf 8855274919476792344620) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613893) (lf 1157562554194542628) (lf 1613893) (lf 1613893)) (node (lf 9371950412022486253726) (lf 137452510462026) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522857))) (node (node (node (lf 13892837519) (lf 981863889643995152) (lf 13892837519) (lf 13892837519)) (node (lf 102816619602099) (lf 9372026963314640552008) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439694991) (lf 1157559258746617938) (lf 122609439694991) (lf 122609439694991)) (lf 139104127590573)) (node (node (lf 84626873552489231146975240) (lf 918821190502694940) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825541145) (lf 725162012774154252) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 90169885884436) (lf 134705007206597) (lf 134705007206597)) (lf 136905775538359)) (node (node (lf 270353) (lf 7600869293167915466782) (lf 270353) (lf 270353)) (node (lf 12685058221) (lf 1157518572789252118) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 882803394640117810) (lf 122610245066907) (lf 122610245066907)) (lf 9445872513899808129212)) (node (node (lf 90673421238059478307602444) (lf 9372080991117006307372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1477229061658451976) (lf 801734202965245994) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1810649) (lf 3522881)))) (node (node (node (node (lf 39584029343753) (lf 3375457) (lf 39584029343753) (lf 39584029343753)) (node (lf 8707709974640019669132) (lf 9371765743541136310324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656686547147) (lf 909824992068845618) (lf 128656686547147) (lf 128656686547147)) (lf 15906676901)) (node (node (lf 114908697043081) (lf 8043708236831480463376) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996995749) (lf 9371927890719907987540) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448465) (lf 97865662087176) (lf 14027448465) (lf 14027448465)) (lf 13577380161132188794928)) (node (node (lf 31887850700827) (lf 981880382318559260) (lf 31887850700827) (lf 31887850700827)) (node (lf 34638576050203) (lf 1157559254048997388) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621101266) (lf 111060741341206) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 16712130745)) (node (node (lf 12282306727) (lf 9371864810638310735902) (lf 12282306727) (lf 12282306727)) (node (lf 17114325167) (lf 17248239642) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 111062083518506) (lf 8389369933) (lf 8389369933)) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780697969049742) (lf 9371864823832450269238) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323595) (lf 141303754555460) (lf 130306155323595) (lf 130306155323595)) (lf 1117024664285675688)) (node (node (lf 12080840853) (lf 8043492068447412797464) (lf 12080840853) (lf 12080840853)) (node (lf 9002857884217955877012) (lf 93469293944874) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 133055269994707) (lf 107761535320076) (lf 133055269994707) (lf 133055269994707)) (lf 68727597867061)) (node (node (lf 85837127663781805736280076) (lf 981894675969933340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911276699) (lf 9530515470) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 107762474844186) (lf 14564368585) (lf 14564368585)) (lf 139105067032763)) (node (node (lf 101716168319113) (lf 7822320299542938452008) (lf 101716168319113) (lf 101716168319113)) (node (lf 2105535) (lf 801730904430362660) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 1108000969000108082) (lf 6375989279) (lf 6375989279)) (lf 3375389))) (node (node (node (lf 43433863553039) (lf 684626310076760080) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 8043735281518988918842) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 16778215457) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68177036410924)) (node (node (lf 118208171548823) (lf 9298113859841822457880) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 945844441561317384) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 97866064740366) (lf 119311307530437) (lf 119311307530437)) (lf 139104664461525)) (node (node (lf 122606218076311) (lf 9371702681051725103134) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094124077) (lf 882794047583322132) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 115459727441956) (lf 67626072694811) (lf 67626072694811)) (lf 68727329235005)) (node (node (lf 128655344107691) (lf 8043699245025388494892) (lf 128655344107691) (lf 128655344107691)) (node (lf 5637734469) (lf 141300398866500) (lf 5637734469) (lf 5637734469)) (node (lf 761945) (lf 137453047332946) (lf 761945) (lf 761945)) (lf 3522861))) (node (node (node (lf 1187857) (lf 8043492064049366286352) (lf 1187857) (lf 1187857)) (node (lf 1089973376620331187) (lf 9371900864724097204300) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 999913480378728590) (lf 1157562557281550418) (lf 999913480378728590) (lf 999913480378728590)) (lf 9298240007368016167084)) (node (node (lf 84122774184073) (lf 981871586225405980) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639145) (lf 738678858970333196) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 97866467393556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204310421719)) (node (node (lf 1351717) (lf 6863008537417445982238) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 1062938032812687382) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 135251876954162) (lf 138003407855819) (lf 138003407855819)) (lf 14093889002893577273406)) (node (node (lf 103915460059301) (lf 9297996778346138517550) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270277) (lf 11409825834) (lf 14564270277) (lf 14564270277)) (lf 1777873) (lf 3424585))))) (node (node (node (node (node (lf 1368201) (lf 3457357) (lf 1368201) (lf 1368201)) (node (lf 97318390243469) (lf 9298086850338686091310) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081294923) (lf 1062942981353209898) (lf 50033081294923) (lf 50033081294923)) (lf 9445732885817342951584)) (node (node (lf 44531361898505) (lf 7600833256674315042832) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579237) (lf 9372062994310682837068) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 141303754948724) (lf 7583965263) (lf 7583965263)) (lf 1040497)) (node (node (lf 119309428007061) (lf 837761893560287260) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622837) (lf 1157518572118163468) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834291348) (lf 115458653700116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1117028513516011702)) (node (node (lf 3490021413) (lf 7600896314765679738910) (lf 3490021413) (lf 3490021413)) (node (lf 8523341879) (lf 738678859909857306) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 15839051884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1153061708849987774))) (node (node (node (lf 13490069641) (lf 3514795) (lf 13490069641) (lf 13490069641)) (node (lf 4228243499) (lf 9298086853637220974644) (lf 4228243499) (lf 4228243499)) (node (lf 51132458688581) (lf 141303754407986) (lf 51132458688581) (lf 51132458688581)) (lf 16711983305)) (node (node (lf 7674638256168252833928) (lf 9372080975723843518480) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702322573461) (lf 9372062999808240975958) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027399313) (lf 137448081276936) (lf 14027399313) (lf 14027399313)) (lf 16443662547)) (node (node (lf 12483543195) (lf 1144014369366392860) (lf 12483543195) (lf 12483543195)) (node (lf 67623924883483) (lf 1157506477624295438) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 137449020801046) (lf 8120901719) (lf 8120901719)) (lf 2056315)) (node (node (lf 1333096279248805896) (lf 8043744273325080887326) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 499769) (lf 1062938033081122842) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 137450362978346) (lf 16980353243) (lf 16980353243)) (lf 3375377))) (node (node (node (lf 41784394776589) (lf 3375485) (lf 41784394776589) (lf 41784394776589)) (node (lf 7583703087) (lf 9372026953419035902006) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629963) (lf 14094180434) (lf 130306960629963) (lf 130306960629963)) (lf 16846250155)) (node (node (lf 1237015) (lf 7600842268271616311320) (lf 1237015) (lf 1237015)) (node (lf 11437260579666835947542) (lf 137449759055994) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 51132995625029) (lf 16509927436) (lf 51132995625029) (lf 51132995625029)) (lf 65978550091828)) (node (node (lf 52228882915351) (lf 1144030862041055260) (lf 52228882915351) (lf 52228882915351)) (node (lf 102816351084699) (lf 1157554856136638478) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711884953) (lf 16510042138) (lf 16711884953) (lf 16711884953)) (lf 138004481663163)) (node (node (lf 32438747504683) (lf 8855220876281263800364) (lf 32438747504683) (lf 32438747504683)) (node (lf 1515697) (lf 945846092506480676) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 134153572876356) (lf 14967070879) (lf 14967070879)) (lf 3522845))) (node (node (node (lf 42884040736783) (lf 7600743184681767469072) (lf 42884040736783) (lf 42884040736783)) (node (lf 16174686353) (lf 9371927876426256826426) (lf 16174686353) (lf 16174686353)) (node (lf 5436465227) (lf 1062960573539254346) (lf 5436465227) (lf 5436465227)) (lf 130307900154029)) (node (node (lf 14429708439) (lf 756691601501437980) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 135250735857672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785941) (lf 129751902421006) (lf 121510330785941) (lf 121510330785941)) (lf 9298276040563618513076)) (node (node (lf 8191210140627843104918) (lf 9371720695450234617886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389107765) (lf 1098966829697499156) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 801734203300790314) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792886373586534460)) (node (node (lf 59926403964941) (lf 8855392013067104190508) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026937276964864197) (lf 111061815795786) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1056849) (lf 137455329034356) (lf 1056849) (lf 1056849)) (lf 3359035)))) (node (node (node (node (lf 91269532598408) (lf 3391829) (lf 91269532598408) (lf 91269532598408)) (node (lf 130304812884133) (lf 9298140893534214635566) (lf 130304812884133) (lf 130304812884133)) (node (lf 6040436811) (lf 141303754342442) (lf 6040436811) (lf 6040436811)) (lf 16242262244)) (node (node (lf 82209907429036952849072140) (lf 8043564121643404345360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325524299813) (lf 9298140911126400680014) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448785) (lf 78074452492296) (lf 5436448785) (lf 5436448785)) (lf 8523751471)) (node (node (lf 7969822190145161576584) (lf 918828887084204060) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33539064487963) (lf 17248124940) (lf 33539064487963) (lf 33539064487963)) (node (lf 1540282755513507862) (lf 137448886583316) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 66528305946681)) (node (node (lf 98967590600869) (lf 8855274911780210950174) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819325103) (lf 1157518573057687578) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 945866983562952778) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056889))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105904807) (lf 9371927873127721943092) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388872717) (lf 17248583748) (lf 44535388872717) (lf 44535388872717)) (lf 16174882985)) (node (node (lf 46732801155093) (lf 918817891967795224) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 9372063002007264231514) (lf 103915996881045) (lf 103915996881045)) (node (lf 5772050515) (lf 84671790792716) (lf 5772050515) (lf 5772050515)) (lf 16577880243)) (node (node (lf 119859250970779) (lf 954865381221548060) (lf 119859250970779) (lf 119859250970779)) (node (lf 103916399648939) (lf 141298385403918) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 801732003472228378) (lf 8120901705) (lf 8120901705)) (lf 69827243499579)) (node (node (lf 92919941079177) (lf 9371927861033094037534) (lf 92919941079177) (lf 92919941079177)) (node (lf 401441) (lf 135250736005146) (lf 401441) (lf 401441)) (node (lf 6376087639) (lf 115460666966066) (lf 6376087639) (lf 6376087639)) (lf 3490065))) (node (node (node (lf 13691388045) (lf 3473789) (lf 13691388045) (lf 13691388045)) (node (lf 3288670225) (lf 8043699252721969889338) (lf 3288670225) (lf 3288670225)) (node (lf 114912724033677) (lf 16375513121) (lf 114912724033677) (lf 114912724033677)) (lf 68727060930637)) (node (node (lf 47832447049751) (lf 9297969744653746339864) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 1157506477221642248) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 6567734522651896659982) (lf 48933972254741) (lf 48933972254741)) (lf 139104664576213)) (node (node (lf 34636696838159) (lf 1117012562409111580) (lf 34636696838159) (lf 34636696838159)) (node (lf 7010609527555859234970) (lf 725164212334313492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 11141414948) (lf 51133398212635) (lf 51133398212635)) (lf 9372081034554964132026)) (node (node (lf 3892690987) (lf 7527109346167288709164) (lf 3892690987) (lf 3892690987)) (node (lf 2105521) (lf 1157559255659610148) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 129755928952906) (lf 17114587343) (lf 17114587343)) (lf 3424553))) (node (node (node (lf 96217938927759) (lf 837748699420655632) (lf 96217938927759) (lf 96217938927759)) (node (lf 3624304691) (lf 9298276008120105762874) (lf 3624304691) (lf 3624304691)) (node (lf 6375989263) (lf 1126010968322555978) (lf 6375989263) (lf 6375989263)) (lf 139104396091565)) (node (node (lf 1253401) (lf 819741997224149020) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 1157503178955145228) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 1126035156303298574) (lf 134704738771141) (lf 134704738771141)) (lf 9298276040562678857908)) (node (node (lf 270367) (lf 9371729702649489375262) (lf 270367) (lf 270367)) (node (lf 12685107381) (lf 1157515274254319638) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1062942981688754218) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345131228)) (node (node (lf 59926403915789) (lf 9371927868729675431980) (lf 59926403915789) (lf 59926403915789)) (node (lf 125358554316997) (lf 17248993446) (lf 125358554316997) (lf 125358554316997)) (lf 1827025) (lf 3440961)))) (node (node (node (node (lf 40134926016521) (lf 3359067) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 9372062977818008420398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314800843) (lf 11946696754) (lf 129207314800843) (lf 129207314800843)) (lf 1876133)) (node (node (lf 97316511015053) (lf 7822320286348798918672) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740197) (lf 9372062995410194464846) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448525) (lf 90169080578056) (lf 14027448525) (lf 14027448525)) (lf 647215)) (node (node (lf 50029859676187) (lf 837765192095219740) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624059232283) (lf 1062938032141598732) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631447) (lf 93468555034646) (lf 122609976631447) (lf 122609976631447)) (lf 13872528070710125068344)) (node (node (lf 125356406571173) (lf 8043681222930297585694) (lf 125356406571173) (lf 125356406571173)) (node (lf 12819292319) (lf 10335035418) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1126015366704611410) (lf 6241869853) (lf 6241869853)) (lf 2105593))) (node (node (node (lf 900812294652559497) (lf 3539313) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855780697969082534) (lf 9297996782744185028662) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 100344827939109294114947084) (lf 1157554859760517188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 131956697792680)) (node (node (lf 46182978224149) (lf 6862900447727854010392) (lf 46182978224149) (lf 46182978224149)) (node (lf 9002857885867424759972) (lf 88519813898248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605361361107) (lf 93467883945996) (lf 133605361361107) (lf 133605361361107)) (lf 9224480056519836713138)) (node (node (lf 33537051025421) (lf 1116994970222805020) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393259) (lf 882794047180668942) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 1125991176643493914) (lf 14564384969) (lf 14564384969)) (lf 140204713140467)) (node (node (lf 11342766217) (lf 9372080983420424912926) (lf 11342766217) (lf 11342766217)) (node (lf 1564857) (lf 141298385584164) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 137450899849266) (lf 6376054863) (lf 6376054863)) (lf 3473689))) (node (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 8855364999165921312826) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629901) (lf 2015265) (lf 130306960629901) (lf 130306960629901)) (lf 68177238007884)) (node (node (lf 47282624118807) (lf 7600977376260437671960) (lf 47282624118807) (lf 47282624118807)) (node (lf 135802505322675) (lf 9127862280) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 11141234702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028053)) (node (node (lf 86441664369572614550765582) (lf 1144050653250650140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9224218816401005428890) (lf 765700457271476244) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 67626341195803) (lf 97867541135396) (lf 67626341195803) (lf 67626341195803)) (lf 68727732084845)) (node (node (lf 129205167055019) (lf 9297996777246626889772) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734412161093) (lf 93469629751338) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 129756465823826) (lf 778333) (lf 778333)) (lf 3391789))) (node (node (node (lf 13892968591) (lf 6346391609265000529936) (lf 13892968591) (lf 13892968591)) (node (lf 133602945179827) (lf 8855365009061525962828) (lf 133602945179827) (lf 133602945179827)) (node (lf 122059751022794) (lf 135254024396882) (lf 122059751022794) (lf 122059751022794)) (lf 130307497500845)) (node (node (lf 84628054252200188107210772) (lf 927828389891653660) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 1157507577001721868) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 11141283860) (lf 121510330671253) (lf 121510330671253)) (lf 140204444672215)) (node (node (lf 1319071) (lf 7896017198347805163550) (lf 1319071) (lf 1319071)) (node (lf 16980091061) (lf 882794047717539862) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 11946737714) (lf 138003676356811) (lf 138003676356811)) (lf 9445872510601273245884)) (node (node (lf 97318390292645) (lf 9371765740242601426990) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101460473106039078920) (lf 1157522972178006058) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1810641) (lf 3547567)))) (node (node (node (node (lf 39585103085577) (lf 3408225) (lf 39585103085577) (lf 39585103085577)) (node (lf 8707709976289488437388) (lf 7822257255745224917044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128657491853515) (lf 945853789087875122) (lf 128657491853515) (lf 128657491853515)) (lf 16443547845)) (node (node (lf 114910844559501) (lf 9371873810140984098832) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915996995733) (lf 9298239993616737894484) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432137) (lf 111059801817096) (lf 14027432137) (lf 14027432137)) (lf 16175177905)) (node (node (lf 49480036745243) (lf 837768490630152220) (lf 49480036745243) (lf 49480036745243)) (node (lf 67624193450011) (lf 135250735890444) (lf 67624193450011) (lf 67624193450011)) (node (lf 999917878962176150) (lf 115458787917846) (lf 999917878962176150) (lf 999917878962176150)) (lf 16712114393)) (node (node (lf 12282355879) (lf 8043708244528061857822) (lf 12282355879) (lf 12282355879)) (node (lf 17114325151) (lf 909815645750247450) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 115460130095146) (lf 6241755165) (lf 6241755165)) (lf 3482023))) (node (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780147877691534) (lf 9371873831031705026614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 1126007669787672644) (lf 114912724082829) (lf 114912724082829)) (lf 16846266603)) (node (node (lf 14228324501) (lf 7822176175558769311768) (lf 14228324501) (lf 14228324501)) (node (lf 9002857885867424645268) (lf 2105377) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133055538430163) (lf 111060070252556) (lf 133055538430163) (lf 133055538430163)) (lf 66528305913909)) (node (node (lf 85837127663781805736230924) (lf 981896874993221660) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001528610995) (lf 17248141326) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 111061009776666) (lf 16711885013) (lf 16711885013)) (lf 140204578791643)) (node (node (lf 12416524453) (lf 9371864816135868874792) (lf 12416524453) (lf 12416524453)) (node (lf 1548473) (lf 882795697723179044) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 1108019660698058802) (lf 8523603999) (lf 8523603999)) (lf 3391773))) (node (node (node (lf 43433863667727) (lf 5829855753602429288464) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 9371900854828492554298) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 16778272890) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057873101)) (node (node (lf 12282175639) (lf 9371900836136794882072) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322647) (lf 1062938031873163272) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771155) (lf 9224173755661961019406) (lf 134704738771155) (lf 134704738771155)) (lf 139104664461493)) (node (node (lf 105014032031887) (lf 6862963501421172195358) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124061) (lf 10805739540) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 129753378816036) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792889672658419804)) (node (node (lf 128655344124075) (lf 9371864818334892130348) (lf 128655344124075) (lf 128655344124075)) (node (lf 5637767237) (lf 1359905) (lf 5637767237) (lf 5637767237)) (node (lf 761937) (lf 134156257230956) (lf 761937) (lf 761937)) (lf 3391797))) (node (node (node (lf 9346855575561) (lf 9371657637358869921808) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053122248883) (lf 8855419052257054507084) (lf 133053122248883) (lf 133053122248883)) (node (lf 122059751022734) (lf 1157559260491448428) (lf 122059751022734) (lf 122059751022734)) (lf 8855504637150434525356)) (node (node (lf 101715094462613) (lf 1080950779503951900) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 1157515273583230988) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 7748434233061047418900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 135805995245751)) (node (node (lf 29140078370853) (lf 8043600158137004769310) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 1157554856673509398) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 13154697284) (lf 120410684874907) (lf 120410684874907)) (lf 140204578889951)) (node (node (lf 95119232770189) (lf 9371783754641110941742) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 11409563690) (lf 119310502109321) (lf 119310502109321)) (lf 2105561) (lf 3457353))))) (node (node (node (node (node (lf 1237135) (lf 3490125) (lf 1237135) (lf 1237135)) (node (lf 130304007577765) (lf 9371873826633658515502) (lf 130304007577765) (lf 130304007577765)) (node (lf 49483258363979) (lf 1157554858015686698) (lf 49483258363979) (lf 49483258363979)) (lf 1925349)) (node (node (lf 44531361882121) (lf 8043555114444149587984) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 9372081008709192351820) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 1157562559563251828) (lf 5436465169) (lf 5436465169)) (lf 925775)) (node (node (lf 6789122479188201341064) (lf 981877083783626780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 801729253753634828) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 129752305074196) (lf 1761367) (lf 1761367)) (lf 1144050661371592886)) (node (node (lf 99517413531813) (lf 7822257243650597011486) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 1157515274522755098) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 16375922804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473))) (node (node (node (lf 11342651529) (lf 3539297) (lf 11342651529) (lf 11342651529)) (node (lf 3154468879) (lf 9371873829932193398836) (lf 3154468879) (lf 3154468879)) (node (lf 59928551710789) (lf 1125997774183022642) (lf 59928551710789) (lf 59928551710789)) (lf 15369576617)) (node (node (lf 1220629) (lf 711652306021744664) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9372081014206750490710) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948497) (lf 78074720927756) (lf 16174948497) (lf 16174948497)) (lf 16443662515)) (node (node (lf 14631026843) (lf 900822184887795740) (lf 14631026843) (lf 14631026843)) (node (lf 94905178124558541550665770) (lf 725164211931660302) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401625) (lf 90170288537626) (lf 5973401625) (lf 5973401625)) (lf 69827377979483)) (node (node (lf 10920724719606218129416) (lf 8855419026968287068190) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 499761) (lf 1157554856941944858) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 107764085456946) (lf 14832804045) (lf 14832804045)) (lf 3408145))) (node (node (node (lf 41784394874893) (lf 3391869) (lf 41784394874893) (lf 41784394874893)) (node (lf 3288703017) (lf 9372062982216054931510) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849485) (lf 17248698450) (lf 121509793849485) (lf 121509793849485)) (lf 15772246187)) (node (node (lf 30238650343447) (lf 6715425574329711493144) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396149973103861782) (lf 725156514947497992) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 64327135158341) (lf 137448349712396) (lf 64327135158341) (lf 64327135158341)) (lf 68177573347380)) (node (node (lf 34636696870927) (lf 981902372551442460) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001260109995) (lf 1098966829294845966) (lf 138001260109995) (lf 138001260109995)) (node (lf 9150562459341049888920) (lf 137449289236506) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 9372081034555501134042)) (node (node (lf 31888924573739) (lf 9371729710346070769708) (lf 31888924573739) (lf 31888924573739)) (node (lf 1515681) (lf 1062939682818326564) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 16510386244) (lf 14967038159) (lf 14967038159)) (lf 3359007))) (node (node (node (lf 10671497359) (lf 7822104113566684741648) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 9150666026733141884986) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 1098989370558283850) (lf 6375989323) (lf 6375989323)) (lf 139104396091621)) (node (node (lf 118209782210711) (lf 774706000279355420) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 141303754063880) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 134149948997646) (lf 134704470319301) (lf 134704470319301)) (lf 9298276040563618382004)) (node (node (lf 8191210140627843104910) (lf 7527055295275178770462) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094009373) (lf 1157559254585868308) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 882798996593606698) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245805)) (node (node (lf 26941055082509) (lf 9371900847131911159852) (lf 26941055082509) (lf 26941055082509)) (node (lf 116561924391109) (lf 115459862306898) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 16779231354) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391803)))) (node (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 9371927869829187059758) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 1125993376136511530) (lf 120410416455883) (lf 120410416455883)) (lf 1941733)) (node (node (lf 82209907429036952849072136) (lf 9371756716550672252944) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987297813) (lf 9371927887421373104206) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 81372987424776) (lf 7583965257) (lf 7583965257)) (lf 7583948847)) (node (node (lf 7969822190145161560200) (lf 954857684640038940) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67624059232307) (lf 909815644810723340) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804250415315) (lf 84672461881366) (lf 135804250415315) (lf 135804250415315)) (lf 1693423836756607032)) (node (node (lf 1026919682631073957) (lf 9150422816960100646942) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12819325087) (lf 801729254693158938) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 1126010968658100298) (lf 6241869909) (lf 6241869909)) (lf 1056881))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218744414351) (lf 9298239976024551850036) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132458639373) (lf 909834887673495620) (lf 51132458639373) (lf 51132458639373)) (lf 16711753897)) (node (node (lf 46732801187861) (lf 981868287690506264) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 9298276037806919712880) (lf 134702859460773) (lf 134702859460773)) (node (lf 6040485971) (lf 90169349013516) (lf 6040485971) (lf 6040485971)) (lf 16846315731)) (node (node (lf 15944730714125) (lf 963872580610506780) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 765700456868823054) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 11141333018) (lf 5973286937) (lf 5973286937)) (lf 69277555056730)) (node (node (lf 11342766245) (lf 9298239963929923944478) (lf 11342766245) (lf 11342766245)) (node (lf 1056817) (lf 1125988427864424474) (lf 1056817) (lf 1056817)) (node (lf 6376087631) (lf 129754318340146) (lf 6376087631) (lf 6376087631)) (lf 3522833))) (node (node (node (lf 112161729937549) (lf 3506557) (lf 112161729937549) (lf 112161729937549)) (node (lf 7583703081) (lf 8855355991966666555450) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323533) (lf 16375881844) (lf 130306155323533) (lf 130306155323533)) (lf 68727060930605)) (node (node (lf 29688827412503) (lf 9371765728147973521432) (lf 29688827412503) (lf 29688827412503)) (node (lf 135802102669479) (lf 141298385354760) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 84671925010446) (lf 51132995510293) (lf 51132995510293)) (lf 139104664576181)) (node (node (lf 52231030431767) (lf 1135026961187029020) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227824150620029098) (lf 738678859507204116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626206978075) (lf 945847192219435044) (lf 67626206978075) (lf 67626206978075)) (lf 9298289549712696230074)) (node (node (lf 102816082665643) (lf 7600896322462261133356) (lf 102816082665643) (lf 102816082665643)) (node (lf 2105505) (lf 141303754293284) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 134153975529546) (lf 14966972575) (lf 14966972575)) (lf 3457321))) (node (node (node (lf 113810124972175) (lf 927820693310242832) (lf 113810124972175) (lf 113810124972175)) (node (lf 3892740147) (lf 9372062984415078187066) (lf 3892740147) (lf 3892740147)) (node (lf 12322848423588720623630) (lf 1157554860700041298) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 132507057627309)) (node (node (lf 13745439023113) (lf 837756396002066460) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 725160913262510092) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 82473304375316) (lf 119311307415701) (lf 119311307415701)) (lf 140204444672243)) (node (node (lf 270365) (lf 6715425577628246376478) (lf 270365) (lf 270365)) (node (lf 12685107373) (lf 141298385469462) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 135251340083242) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513900345131196)) (node (node (lf 59927477723149) (lf 9298239971626505338924) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 137450094862458) (lf 1646665) (lf 1646665)) (lf 2105567) (lf 3473729)))) (node (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 9372080992216517935150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053962173398221003) (lf 11946434610) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16443613413)) (node (node (lf 114908697059469) (lf 7600977371862391160848) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 9372081009808703979598) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448521) (lf 11141185544) (lf 14027448521) (lf 14027448521)) (lf 8523472943)) (node (node (lf 50031738724379) (lf 918829986595848220) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115739) (lf 1157554856002420748) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116164759) (lf 97866601611286) (lf 135804116164759) (lf 135804116164759)) (lf 16712130805)) (node (node (lf 100617059377319) (lf 7600977379558972555294) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 10805788698) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 97867943788586) (lf 8389369941) (lf 8389369941)) (lf 2105585))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 792729753094504590) (lf 9371783759039157452854) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100344827939109294114897932) (lf 1098986072023400516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136354744303784)) (node (node (lf 46182978256917) (lf 7526983234382605828120) (lf 46182978256917) (lf 46182978256917)) (node (lf 9002857885867424759956) (lf 88520082333708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133605361377491) (lf 97865930522636) (lf 133605361377491) (lf 133605361377491)) (lf 2007157)) (node (node (lf 51129237069837) (lf 1135009369000722460) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393243) (lf 9529729038) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 93468823470106) (lf 16711885015) (lf 16711885015)) (lf 140204713140459)) (node (node (lf 97318121808009) (lf 9371765736944066543656) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564849) (lf 765702107411333156) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 1107996570953531442) (lf 8523604055) (lf 8523604055)) (lf 3490073))) (node (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 9298086856935755857978) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132676) (lf 2015393) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68177238007852)) (node (node (lf 10671562903) (lf 8043699234030272217112) (lf 10671562903) (lf 10671562903)) (node (lf 135801968418983) (lf 17248092168) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 6567806580245934718990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104933028021)) (node (node (lf 87421577519247) (lf 6862945487022662680606) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 1157518572655034388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694859) (lf 107763145932836) (lf 67626072694859) (lf 67626072694859)) (lf 68727732084797)) (node (node (lf 102266259734699) (lf 9371783753541599313964) (lf 102266259734699) (lf 102266259734699)) (node (lf 46184589230149) (lf 141298654036010) (lf 46184589230149) (lf 46184589230149)) (node (lf 778329) (lf 134154512400466) (lf 778329) (lf 778329)) (lf 3457325))) (node (node (node (lf 113811198828687) (lf 6862900443329807499280) (lf 113811198828687) (lf 113811198828687)) (node (lf 133603213615283) (lf 9298086866831360507980) (lf 133603213615283) (lf 133603213615283)) (node (lf 999913480378728590) (lf 141303754670162) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104127393965)) (node (node (lf 84628054252200188107210760) (lf 954849988058529820) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 725164211797442572) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206549) (lf 93468420816916) (lf 134705007206549) (lf 134705007206549)) (lf 140204444672183)) (node (node (lf 1319065) (lf 8043591150937750011934) (lf 1319065) (lf 1319065)) (node (lf 16980091053) (lf 10805755926) (lf 16980091053) (lf 16980091053)) (node (lf 122610245001371) (lf 945853789423419442) (lf 122610245001371) (lf 122610245001371)) (lf 8523833439)) (node (node (lf 97318390292621) (lf 7600896323561772761134) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 882798996258062378) (lf 14027399365) (lf 14027399365)) (lf 2105565) (lf 3375433)))) (node (node (node (node (lf 39585103151113) (lf 3440993) (lf 39585103151113) (lf 39585103151113)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 128657491869899) (lf 1157540564901183538) (lf 128657491869899) (lf 128657491869899)) (lf 16443547813)) (node (node (lf 7674566190327676371080) (lf 9371900831738748370960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702859460787) (lf 9372026969911710318676) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948557) (lf 115457848393736) (lf 16174948557) (lf 16174948557)) (lf 1153054011597390000)) (node (node (lf 49481915793435) (lf 981883680853491740) (lf 49481915793435) (lf 49481915793435)) (node (lf 32439015923739) (lf 1125988426924900364) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 129752439291926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712114361)) (node (node (lf 100067236446375) (lf 9298086841542593069086) (lf 100067236446375) (lf 100067236446375)) (node (lf 516157) (lf 1157536165243994138) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 129753781469226) (lf 8389369885) (lf 8389369885)) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 9371900852629469298742) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 1157562556342026308) (lf 121509793849541) (lf 121509793849541)) (lf 15906726091)) (node (node (lf 116560313385109) (lf 6641602569237720039448) (lf 116560313385109) (lf 116560313385109)) (node (lf 1499191) (lf 1319041) (lf 1499191) (lf 1499191)) (node (lf 133055538446547) (lf 115458116829196) (lf 133055538446547) (lf 133055538446547)) (lf 68727329169461)) (node (node (lf 1302559) (lf 1144026463994478620) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 909815644944941070) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 115459056353306) (lf 14564368537) (lf 14564368537)) (lf 140204578791611)) (node (node (lf 11342749833) (lf 9372026945722454507560) (lf 11342749833) (lf 11342749833)) (node (lf 1548465) (lf 11007172644) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 111063828348996) (lf 14967070935) (lf 14967070935)) (lf 3440925))) (node (node (node (lf 25290780835855) (lf 6346364587667236257808) (lf 25290780835855) (lf 25290780835855)) (node (lf 16174686381) (lf 8855419042361449857082) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 17249026170) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057873069)) (node (node (lf 14429659287) (lf 9372026936926361485336) (lf 14429659287) (lf 14429659287)) (node (lf 135801968320663) (lf 1157554855733985288) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530389) (lf 107761669537806) (lf 119311307530389) (lf 119311307530389)) (lf 139104664330421)) (node (node (lf 122606218076303) (lf 7527046288075924013086) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389107771) (lf 909815645347594260) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 134151425392676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 114852675792889672658419772)) (node (node (lf 1417261) (lf 8855364991469339918380) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 1360033) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 16510713964) (lf 729169) (lf 729169)) (lf 3424565))) (node (node (node (lf 26939175854093) (lf 7822176171160722800656) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053390684339) (lf 9298140910026889052236) (lf 133053390684339) (lf 133053390684339)) (node (lf 122059683872910) (lf 141303754883180) (lf 122059683872910) (lf 122059683872910)) (lf 9298240007368015970476)) (node (node (lf 119307280507029) (lf 1116979577059786780) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622839) (lf 91270270779404) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 9002812830075578630164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310192311)) (node (node (lf 28590255439909) (lf 9371765731446508404766) (lf 28590255439909) (lf 28590255439909)) (node (lf 8523341883) (lf 1098966829831716886) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 1062957275339915332) (lf 138003407855771) (lf 138003407855771)) (lf 140204578889919)) (node (node (lf 130303739125925) (lf 9371864819434403758126) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 17248370730) (lf 13490495625) (lf 13490495625)) (lf 1777825) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p37548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5452387970f26292430083c307760a841a78a3718461ae451f8ef51d5a1a0c77ec1870c653bd63ca87970c613bc630586070f2a1e4c15886e49dcf0d3c51b4a3d8f221e54523879314923b9c51e8a1b0d76181c30586e50e063212773c63f0c82182c30387970f2a1e4c30085f7079a0f0c109868308b23b9c27c86e29dcf190477a8ee6947b18fc32085fd079228f47788001017a3bee0038e32947b18f431f86410f261e4452485f70bde0f0c1dd80b9119e249451e83530b1228dc52181170e562ec277ac63d0c82182c30387910f2a291c3c98a4907920f0c1dd86b90d7628fc50d80b9056a0a0446783531de628f63c88795148e14c417b80a702e21e4c52489250b3e0dac08881390f7a1e643d880f9001e20743cb8a450f0e18041e783cd1dea199451d804d0916028c2f3806b00ce28f42dd897e9deb19043038ef49df33be4053863d0c82181c01b864b0f221e545238797148a1e4c52483c3077605ec10789cb032a092c1b481f305421f5c1a7879d146e1f0461186b9147e02e4467892502e2167c09e4c23990e302c1908c229df3182c30380370c961e443ca8a470f2e29143c98a490f0e17f42fb8b6702f6083c4e5868304960da40f984530fae14143ce8a3f109a1ae42cb876496cf1e443ca8a470f2629241e483c3057a286c35d8bcd16ce0a1c13e8c229daf1e443cb8a4509161e4c52480370f2a0f241e186e51dae0acc492859b0f0e0f0c1dd816f06d61d94427879f0f8604ec0888ef786a60a0276bc7950f261b943718791148e29243c385fd0bee17bc0538df50172160c4678925148605c4298836b1dae146c5204ef59de600dc05387910f2a291c3c98a490f2e1e1c4e5867b0d060da430586330c621c0c77a8c850dc61b9405c88cf124a05c417b85310b3e1c5409e8e2310713bd63c88795148e1e4c52485fd0d7228fc02580311cb53bce3c88795148e1e4c52487970c0217dc1e683c3042619ec341860b0c7e18c422c83df0dc628fc35c8ee69793301c58b81e117913bc63c88797148a18042f783cd077608e423d8eef93ea1a3c51e4eed96ce1e441e185f7079e24947768ee71636302c30085fd079a0f2477488cf015202ac50d8a3f056e13fc28286b30c420a0418581cb03be00e40c8889100460292776c791078617dc4928b1b16ce04bc5d585fd07923ba446780a90156286c51f82b709fe0d14775c6b305013ba62fe83cf0792042c001810e9dcf302c58d8791079a0f0c5e6821303c2272a772cb490f2218041e783cd15c6028c03e88909dc71ac41a482809dc318241404df38c3e1a9c6f94edf8692049200fc0ef003d3b7614781849db7155c2574ed98f2e1e4c32086789daf16542d68ed09dab096c0c381c092273b541af835b12253b564858369126d3b4e3c685250b5a179a72dc49d1cb53b46749813c9d9f17bc23e4ecd877617bc0b34ecb8c2a0642764c61307d93b1e35682809d8b179c75f881e9d13179c74484d89d87179c3bd885310353b063ee82929d7f1e6c41d87129d7b18840c94ebb8c2a064a75cc6b104f922c602d805911613ade183830101753ad612982189d6714ec27f4ea7892e17044628ea70c0a103c758c53b07d93abe35482e29d5b0f7c2d38458918b16842d183ec917322e402b88c49d571fac1d84ea984160652753c49708ed3a063bd8e8107613a960cc823a9d471c1c750c7030d56147274fc2e105ca3a76356827e9d371aa43804e998f42209a74bc19705c13a563cd883a9d27179c3de884910393a4642487d49d1f0a4c746ce7d0fb93a2e30883ec9d132074743c8491019208e3cf88230bcd3a161b48e838b36194c0f984370fb2201e41288069d031fa4429c85510a539fe42487dc9cfb1e6473dc8390e2139e630983ea9cef0cf435882d104f539d631e86809ce713e415a4e71867a0b44737c6b1050139b631e867c9cd718840ca4e6995fa2bec1e84e6784b60dcc0c382129ccb0dbc13f4bd397a22f4c1e84e6382ee38cc2fe83d09cc304f414987bf1cbf20f43ef4e5d8d52183272dc3df080139663518e2e9caf061c72ac373056938e631e8e389ca718f4728c60f0c19393e30d862108ad041e0bb81069c9b18f43064e4b8f860ec43cf87f096a32d445a983d09c93089c0e44bd797aa2f5c1e84e4785fa02ea722c38b0699390e208860c9c830a9c0d581929c7b02ec71e80c09c7f0c1c71ec53f1c6538ee15080ba96af2d545ab83d09c7318643064e378d62183271ac1770a860432719c177021905860ba838f02c138c610f81dc9c5f19143064e2d8c8e1832712c36b1c4938ae323841e9c53191471447e590aa1f92714c34703b9389e210840a9c4b1e2c2cf83b1027a1fac711c8490f7938861d8882f10621fba70fc4e90979387635584be9c3721244154e1983fa012a70bc61f0c193856356860c9c271ab413e481390aa204a708c2b10329383e3cb87930f222a5c3468a909bff1aac6ff4e0d8d5e1832701c7970f26380a705c44307d938163cb87931c093826097811e9c0f1aec1374e0583fe19ea701c4410cf1380664284c7187537fe3ca879107920eec38087030a2e0b826fec12f016d37ee0568b669bf30a241374df789d203026fac7950f2613ac3714df38f2a1e4c15186e49be30f7c22b4def83da10ac6f6c12f008d37ae38082d90a3937a632886531551) (ReplayFast.packedGroup 6 0x3c0098ee7112125fe51f87910f2a291c51e8a390a5a0fc43c98a490f0e0f341e18f091e1e3ba405380b9143624941b282f10e2a25fc41c821d0f3205ec7604f0f947e1e443ca8a470f26292435d8a1b1e1b02e47744f099dfe28fc3c88797148a1e5452383f10f2629242fe85f7079e0f241e189cb0c9e31f435d8a1b0172141415e810f0c263c160df81909dff1e5c3ca8a3d186929063c88795148e0bdc492897f806e1e443cb8a450f2a291c51e8a390a5a1e4c52487871df225fc3268891009228ea51fca3d1cf21e4c3c88a490f2a291c51f86b90f2e291451e8a3907e218042fe85f70792290451d8461006e3bbc63e864f1396012444889251dfe0bd417b82f1136e233c50d80271e113bbe3cb8795186b18443184a418c9a0f5461a4a3d8f221e5c5228a411476122c3c98a490c9a166c3c38f0507a628f444882510d3620ac3cc8803086e00ec4924a3d8f221e5c5228a3d001e18041e783cd014601a40358eee9e0f061c15e4f05947a003c7764a41947a003c2fe8e5b0f221e5c5228795148e29044db82f5147a003c3c98a490f0e18042fe83cf079228fc35c85290b2e1c5441c8799101a3c1432789cb1dce224400888cf021e029c26c83d308013c163c9879114921e545238a3f0d720fc463e86111e19290652083f11e0a31f43138f071e1b0fc43ca87930dc61a8463f4f07947a003c2fe8e5a9e0b28f400787910f2a291c3c98a490bfa1ae472d8a3e948328f400786010bfa2904200497f8f261e44524836b0b3e1e5c522849304a205cc3ca8a470f0e0f3c4bf4eff8f261e44524836b0b3e1e5c522849304a205cc3ca8a470f0e0f3c35c852912ff1c5441c883b0f321e6c3de87a9103e04ec04685e70222052402a8ecd12fd29063c8879314923c1451e800f0f2a291c3c385fd079e0f241e983df147e1ae429485970e2a20e43cc880d09b2029c08788cf015624920a7c0c50f261e4452487870bde0f3c1dd859f06d6179c09d83b1029e04440b2897e947b0fc43c88795148e1e5c5228793149218042fe85f7079e0f24783864f0c9a272c51d8f051dfe2904230803700922244492817304a2167c1b587d70f4e1e643de813b027a029c51e8531119e3bb4785c00302153c163c88797148a1e4c524864f13961e5452385fd07920bd417b82f11e0a26dc4678a1b1e133b540058e329dff1e443ca8a47147e14a43c98a490d721e5c5228f070c9a28ec32789cb07e21e1c1e683c30e2a20ec3cd87a91dfe3b9c57188910c22094437687d71dfa087277fc7910f2a291c51f85290f26292435c87870e2a20ec3cd87a90f2e2914783864d1476193c4e583f10c0217dc77f87d707fe11823ebc037009222440b987d69e0f0fc46254f0585ea0bdc4db8033119d3bfe1278251136e00c44484a4187e21e443cb8a450f2629241ef8a3b0c9a0ffc56f4a3d87e21e443ca8a470f2e29143c98a490f0e18042fe85f7014e141435b89250e2a3be4097883b0c9e19343cd89cb14761ea42308049112209443ebc49301210fc630787d70c961e443ca8a470f2e29143c98a490f0e17f42fb85ef0cf619e451e83f10bb6177c29285290a5a14c45208a3f1472233c1ef84fb09fa1adc05c89250dca0dac35087650a3e211c07d87991dce20ac4488a4384a21a6a1f8ca3d0f2e1e4c3eb86790c961e443ca8a4714921e1c2fe85f70bde3bfc0538f050d6e1ae435d8a3f143613ec05c83d308820f7c4678925147205c42cf836b07e21e643de884702721d8c08885851486318e2ad855d18c50fc63c88797148a123c3fc83f09e0b3bfc053864b0f221e545238797148a1e4c52487870c020f3c1e6892502de167c1b58ef90eca0ea417a82f7108e213c4db88cf0f321e7c41587c30d3604f42478493006e28e4448803301493c0e12884930d353c061b287649dff28f43c88eff124a192c3c88795148e1e5c522879314921e1c2fe83cf0792167c1b587651df2211c1d482f505ee1e644db88cf1056043c34d8033091e28e277fc7910f2a291c3c98a490bfa17dc35b86b909fe28fa77cc36b0b3e3bd638a87651de720e4778c849108d3b9e30083cf079a01240524ee589ae3a1c41c4a3d947a3b5e3ca87970c6528f651e8ef496cf1acc3064a3d8f2e1e4c3eb867b0f221e545238a4907920f0c1dd8a370c1a1acc3578e5714361aec51e8c231dcd28f63eb87970f2619ec1e683c91c0a080c58d802b1dca00240e04a378d4a18323dcc7a10f711f5e51e87d7146e181c3ca860b0f26190431e8b670dc61adc3c887030c7e192c3cb85fd0bee18cc3188ef109fa114c76b8a3a9de3139c0158eed8c0217f42004a3d8c0e190477987d78f221e545238793149228f43eb86b70d723be451f863f0c0e1e5c3ca87930c0218cc31881871d5a1a0a3ebceed02f6192c3c88797148a1e4c5248787006e083c4e5824b06d207cc3ea87d70f321e74415884d0eca177434d4eed947a28dc31f860b0c0e192c3c887950f2e29143c98a490f0e1804492859f06d61d94423879910563bb43718ef51d5a1a0c51d8187091626dc127869a947b28dc30586070f221e5452387931492286c37286bb1df23bb251bc6070c961e443ca8a470f2629243c380a7147a05ec51b8a1b032a1aec1b282f10cca0a4c51d87df0b361e6c4258764946f28f47788ef90c7a18fc32086070f22)) (q (ReplayFast.packedGroup 6 0x2a143c98a87029a0f241e182b514461aec629496d9bfe14824adc3c9078639cc159492587fe0fa23fec6111dad06d63cb8795036a18ca3d7c14d0dce1e443c98a870f2e2a0c1e683c3043a277432787d5029a1b9c3cb879115061e4c54383c3079a08744ee864f0f5e226458b8adf00fa2d140048be88fab00145f447af879a18041e787a7814a1e8600080a083131e843d7414d829a06247654563879a0eec247c2350497002411c41898f2a06240c58797029a18ca0c4cebb029b158c01b817b0f221e543c98a870f2e2a0c3c3814d14e2123c12589dd031218c2125c24b0c9e0da40f9869b1c361f520a6c563006e05ec3c88793150e1e5c54187fd001e00c444c817304a2124c04887a70f321f540a68a23030e2774327836903e505363c887fd0066236401888990f2a2a143c98a870d7605323fec5630f221e545428793150e1ff435d8a23030e01423fec563006e05ec3ca8791150a1e4c54385fd079e0f2449f80510b3e0dac0c38a2305e2249405380a90ff924960b78e60829b1e440a688cf815224fa448c3b10fda1e6c41d871490fb1e1c73d414d8f2a1e44542853105e21e4c54383650f2e2a0c249825102e6158c01b817b0f0e17bc1e783bb05261f743cc87a70f621fac04680f507620154062814d02d2266a2b1c7910c2a1e543cb893f0ac618ca3fec10f11b1158e3c887fd14461b9c3c98a870f2e2a0c30083cf079a061c0df89dd014a158c44c483f8c2a1e5c3ca81af0c651ff63ca8793050618543cb87fd0dca1a8431981af17d91ff63c88793150e1e5454286bb0fef18543cb87950c6606bc5f546e78ffa1b9c3c987970cfe1e543fb8187031618ca3fec6e70f261e443ca8a85150e18041e783cd14461d5c35d8b1b0fee186c0c98beb035a0294571889900fa00245a447f78f261e5c33f83cd0786084c3078ed88eaf1e5c3ca87930c2e1b9430586788dcf00dc3c987970cfe083c373800f0eae1e543c88a850f262a1c1e483c30d6e1aec35c8a2314f60af405380b9127e23640b7859f06d604f429882f701f21f5e3de88490f611b9e3ca8791150a1e4c54387570d761b9c51147578f261e5c33f8203006e192c3c8860f0cf218f431f8757127d1d6e4ff805b14f11d5e3c88793150e1e1c2fb85ef07860eec0b7859f06d61d94427879f0f8604ec08883530b12294408b8a808ddb1e7441746e78f261e5c33f820f006e192c3c88795150a2a1c54187870c020f3c1e683c907861adc35c82bd14f6029c05c893f11b205bc2cf836b027a14c417b87bd0f321ec441580f90dce26f412780110d36226424280a300d629e2373c79307921e5c33f8601079e0f3476a804d0d070024051467f8d06181c33f456383be193c01c8053162d053e2b1814e8c771bb430486e68ac70fbc777414f818a024c063806f0196029c2f783cf0776053c31d856302d118ee1f780a70f2e1e543c9879107920f0c4da89b313461ae40568c7d15c625e4307863b037e0af22b1c00100122b3a1f8c6ad0e050916307863080df1e5c3c885ef079e0eec2478491090626c44508a9300de05a20a7c5fd0bee141427f82e90f2e1e4430085ef079e0f341dd814f048a05a44d8824f04a2256c43e8023014509163cb879107e226c4122825112da01a443e43f18bfa17dc28283d30f2e1e543c883f50ffa1e7441f8381156209141288a1500da228a1c0c7870e25053e1e985ef079e0eec1c0814f02d10e063cb87910f0e26c41fa869b0ff620f4416414f80aa12a41e982e902e21e5c3ca87930f221e1c2f783cf0776059408883f50fee1fec3fe87a30f361e7440a87a9105a20fc047869b11422acc5588aa3029e01bc38a84b30eae1d6c5498aab0b5e158a0a7c05505d205c43cb87910f0e1ea43f6808f076222841c0806d1425024e3cb87950f261e443c385fd0bee29245228a47147a28e4247852d147e3bfc4bf88cf02e20bdc04989cb0496193c34d882d0f361ecc3fd814f01f23b041fa414f829e00dc3c8897f119e28f451c8601079e0f340078013014a22420a7c7910f2e291451e8a39091e1e5452387931492024c4e5864f0f0e092c34d882f0f3a20843f7882d0f361ecc41587990faa1ef477f83f118fa1aec50d836912fe233c17b81710a5a0f241e181f302f60af405380f5029e2492049c79112fe233c3ca8a47147a28e41f88793149218041e783cd07920f0c52086bb14361f5c51d89f5043a024c026800f002e028c4db80091da927d63cb87950316061c31d409387e21e443cb8a450f2629243268adf0f2a291c51e8a390b3625fc46782f71dfe28fc296848f0f0e0f341dd80371e121a6c122824f04a227d44db8891036a024c11d4f0982e217f42fb882b105a1e643cd88030f6610dc07c8ec187a6200605385048faf1e443ca8a4712fe233c17b8171147a28e42968797148a123c7608801006e0124492889104a21f5c3d387a90f561e643cd879d0f7a1ecc3f78821029e03da400cec10f221e5452387931492290435d8a1b12fe233c17b8797148a28f451c852d091e0fc430085f7079a0f0c230821d07a605ec0c383f5136e200412781a70fa71e843e94a418f221e54523897f119e0bdc77f8797148a28f451c852d091e0fc43c98a490f0e18042fb8c7d0e2a193441f8a3b0f3a1ff476083f514820f4c2304ec18f2225fc4678a3d1472) (q (ReplayFast.packedGroup 6 0x384719470d8f221e1c2fe83c90a621c3446e8e3301b603844a289a301260dac1c183b08a371e443c3851b0eca0dac4a2451b8f22167c4a244338c320f4c46c87970f2a1e4c30085f70bde0f3c1e683c3084219fc76486791db213a431e863f08ea18cc2c1848b08661e644158abd0a3602941098e67107e1c3c35d8bea8e1f1e5c3c88787111e290c518451b8f261e5c210867f0b36029c3ca87910bfa17bc1e683c9006e083c21b81c1100a1e743e086831292147428d82df0e051a0e1b5813c875b054446c84b70c320f4c3cb87950f2618042fe85f70bde0f3c1e6870f1cb613a40a6867f0cf23b642cd863d0c7e11d43198583091610cc3cc881d10560eb4052820f0d050eb629287970f221e1c44e85b50bce05cc1d6869b11412276547889d02e626f2219c48b0b361e443c38803108e28e450d8437086600dc2028e67144d122e3cb8791091612045494a1b8f2e1e445558a2d0916399c01b84368e1f141c05387970f221e1c30085f70bde0f3c1e68a9f142a110422980a5113e05cc24982510d3620ac41787990f3a1ef441089bd153612ec2c28111128a167c1b58138896f18643cb87950f261e443c385fd0792182c31986790cf6380c72d8ee7153e227c0b9849304a21a6c415882d105e1e643cd879d108e20ec41084b7153226f450d8a9b0e4a1ac43a18e5714ba28ac1ac86bb0ebd12de3c887870bfa17bc1e484b70a361ab437e8e57012628ac17586bb0e1d12de3c88787079212dc3598a9b1cae164c5158a398d763c0250dc7910f0e17dc2f783c90a4a26f454d85830d66395c51586bb05e21c524dec5931da523660a887970f2a1e4c3c887870c0217f42fb85ef079e0f343ab8617137a13e42208453153e2a8437180a50d421a8c352889f0a36160c0b9849304a21a6c54c8a9b105e164c3ce88211da505463cb879502a2183c46c863082a305442fe860108021e5c3ca82449367180476749558c020f3c1e6806b014124fe2f388e18f6620f440f48a38f3a1eaa2efc5fd0bde0f3c1e483bb01ae38cc26ac00102d112163ca87970052009c31c4151927e13043ca87910c020f3c1e6861908a60fac50d815102e205cc47088a3005e02920a8c7950f22286c260861907d624fc22985fd079212142eb85df0a4614ac55288e109aa04440a880291c6505463c887950f2e2ac43c38601079e0f3406280fb01c2036c05280931366228c1c1815089ab1e4450d8795090a148c552852b11c2177c2eb84c10c3224fc22984410bee17bc4aa84d50b0a162425b8e4c89ab1e543c885fd0bde2ab426a85210a3a288e35584bc89ab1e443ca879715621e1c30083cf079a031407d80e101b6029404989b311460e0c08a815184a21a6c0a8882910aa1f1a242c7950f22286c3cb8ab1127e11041e985970f0e18042f78a2309aa28e424285e6947324fc2208a1b098218641f587950f2218042f78a3d136616ec51c4a3d8bfa0f2405e8a3b8052035c7194a3988ea2a5226ac597014e1e543c887870bee17bc40e87990f7a203442384d50ec612a43928583155a156c09c895494471e543c8836b12a912162428493152a228c035847694370f4c2cb80a70f0e1ae429484d9101a203c3cc879b1072212c3b283a50e2924fe2608a150c1e24fa50ac61907d9229607c87d70279093e3cb87930f22093c4528ab293ff1e543c986a7054a1b924f9c60b0dc5272e05288a0936b187c0c947578c221d5c76b48a58ca227ca3abc7570f2e1e540158c348ffb0ac430f80bb0fab009c0c947578eae1d6c3cb87950c0217f43ea861f0ff91f560a688a5009a233c3ea48a58f2a1e5c30085fd0d06266a3eac7930f221e5c5598601079e0f341e180a5043a22944f9803d0ca22c5a3abc75b0c0217f43ab80bd01820ac43ea84011ddd1f560a683cd0786008402687d5119f1e5c3c983cd078619fc30b8ed904251d5e3ad814d079a0f0c4da8757017626f40138021009a233c30f87d5843a1f54127c7970f22093a467c7970f220f341e18193119d26f63cb87950c0217f42008c34936f0f341e483c3077600140058e62936b1d6c370893f927e22624cdc4010c7125fe3cb8795079a0f240e08632927f1e5c3ca893f0c6125e63cb87950c7124fe3cb879511b300ac31948cf8faa0874127c64d0ca627c20a6c7970f2a093c308814d0eb618cc30085fd1dde00ac20048998f2e1e5430085fd0ffb1004318475b89f23a2a0a6c8cf049e1adc3d78037029a1e543c88a850f2e2a0c3c386010bde0f341e48ee911b205c4298871510761e6c3d487fd0d06226412884930122023400780550382066423e875a8ffb1ff412748cf8f221e5454282f512fe26f2127c14d0f221e5c5418793150e233c05387af006e1e5454287870c020f3c1e6893f009a05bc2cf836b027a1ef43418799137a18e43f5824f004a028c034806713fe266c1c382f50761233e467814d0f221e4c5438795150a17f42fb83c907860af477484ff1446236453d86bb1bf5233e4bc8267029a1e443c98a8707861e545428787079226dc30983ed09d23ba415e88d9144614c417b88cf136926de3cb87af0f2a18042fe89b70c7201340128400936f05343d7804d0d0718041e783cd0792008c34181c0936b1aec1b28e8d052125fe3ca8791150a17f41e482f705d62364049802701ba38ca4bcc7950f22) (ReplayFast.packedGroup 6 0x4c46f407f8f221e5c30083cd079e00ac05288a1108e20343de879315660dac2cf816f0f2a2ac43c385f70d7214a43b2864b00fe1a0c26c803b07a611843d7407f8f2e1e442fe83cf0792029c055807e81031e443cb8601079a0f3c01580a511421e4c559836b0b3e05bc2fe83c9027a2b24053801300ff043c46f4033907e1e443cb8601079a0f3c01580a511423bb41ef814d00762c02016c7930f221e5c559836b02de00ac3ca8ab10f0e18042fe85f7079e0f343d88839006628c401688df0a620bdc07b80f5001e029c05580a5153e22840088013137e29cc040817b030e27c401c808300fe1412041c24907a60f7c0a6848d1d0502063c383c907860af403fc6b70e2900b63c88797006628c441c8795156217f41e783cd07920f0c1dd802d0216398c05c8a9f0a5201fc17a8027137d01fe1e783c90bfa042c37387910f2a1e5c558802f8f0e1c52016c02b0f221e543cb8601079e0f3403f88a1014a00b4017863880ff1e443ca87971562037c5518525103a1f243c98ab30b3e05bc015878700fe0e8417580931dd2036407d89b10b72179c0aa808501022b2203fc8390f221e5c3ca8ab101be2a8c29287871dd21b9c38840338fd61f243d887930f221e5c559836b02de00ac3ca8ab10f0e18041e783cd05e21f3c46f88370bae14942968aa314e601fc06d80e11362024c1c183b102aa015405088a10066020a03fc3cd07920f0c1dd80291cc500ce3cb87910bfa0f241d1824d00fe26fc0aa80331362036c71940838f221e5c3ca8ab1106e14b453985251546175c3d887cf11be0bc43f587c90f262acc1b5816f00561e1c57a80db01c226c40498383076205541268083137e00cc56448378f221e543cb8ab105e21e4c55986bb10f91f3e178816f0a6202a407a47c782e2167c054868287e31e543c882d707e11ede41887ce8e1f05c445245bb8f2a1e4c27386a50dc512161d880f70fda0da641e87b282a71fb41d840898e562aaa015c02b06d2001c5bc87910f2e00ac04488df06d2019c4d8806b152616ec0348a13070e002400380550f2a2ac417b853102e200dc3c98ab30f0e0f241dd80c701261c4c170883710721e8c3cc87c70f7a054c4a9859f02261a0c53580a904e628c21b4c7950f2e18041e783cd01460094011863880571c3c3c887970112237c3ca85fd0bee0f241e187b7090a0da401581bf0c621844309888e86d31e443cb88a10112237c1b487ab94e6004c56b4369890a1edc3c887971142022446f83c9113a015400483691526121c3d5824913e23b5451880a912a51eae3c887950f2e2ac404488df05ee14c40b880370f0e227c0464369913a002402a84850f221e5c04488df11421edc3ca8ab105ee14c40b880370f262acc3c385fd00e601d44d88a13070e090c1b4808d0116176424680ef029a055472d87c7153e1e8c35c88370e290da63c887950f2e2ac417b853102e21e4c559878707921ea43d5879b0f3a20ec3f7871507621aec1b48a311daa27c244ec6011d9e12143c8879711422a4c44e8a1300b62cf244ec3cd07763a92242c7910f2e228404488df02e200dc4df8011049a227446c879b0f52024404580550909236612680110f221e543cb8ab105ee1f340d2489d8f221e5c45089bf049a022446f80110f6e1c3c3ca8ab105ee14c40b880370f0e000444e8091113f3afc3d4489d8f221e5c04488df0f2a18042fe85f70bde0f241e1848d090e05345498477088618cc3088615111f0af42828a31015a2a7a3dbc7910f2e22843ca8ab10112237c17b853102e21e1c447889d091a121c248814d152629cc44f89bf00221eda44fc6010bfa17bc0158401088611d2447c70f0f221e543cb8ab10112237c17b853102e21e1c12489f1111e1ede07c87b70f3e2104389489d8f221e5c450870f0f2a2ac404488df05ee14c401b88550096223e00783c9079a1e443cb8011137e22740e0817b0f2a2ac417b85310f262acc3c3888f1daa28c435d8e8e913b1e5c3c885ef079e0eec004800b03322c940b48a1300ae26c2447c7930f221e5c559836b12a51c3e3c887970f262acc387859f12a521560b880f9012220be3d9883d0f511c3e3c887950f2e2ac404488df05ee14c43c38713014e1e443cb808911be05c401b879315661c3c41c482d8f2e1e442fe85ef07920eec29082e51546032c04947e18c0217dc3ab8df50c2e187422b470f8f321ef434189528e1b070430a8630890b1e443cb8601079a0f3c05188a10bfa17bc2438491091a2a4c539814d08ee110c2004089806e1e4c3c8879715661e5455887870c020f3c1e684851dd2177c00180dd01be001c05389b101261c1c55180a312a605b417583830a4a16e4450859f06d63894768808915cd1b9e3c987910f2e2acc3ca8ab10d721aec54f80b91461146e42a87e0890b0f341e483c30776121473144b78b0e1c943b044339d2604ea1c0c64b08c1091641287b682a31e5c3ca86010bfa0544200824482a318643cb87950c6218640a887970f2a1e4c3c886010bfa17dc2f783811542396c274814d0cf218f431f84750b062a54556840518850eb60048234870323640a887970f221e1c30085fd079e0f341e484b7075a10cc37384531cb6029454f8a99113e05cc24982510d3620ac416882f0f321e6c3ce884710761fbc28d870d07020bdc17588dd0126)))) (q (q (ReplayFast.packedGroup 6 0x17dc06480c71546024c04081ad153e12cc2c3851f0c861bf43a441ad85ee14c41b5859f02de1e1c35c80ab027239f43de4081805a1e443cb83bb0bde03141e78165136203243ca8ab10a6200cc2a4879315660dac2cf816f0102054454f86b9015604e43df879b0962203c26b40338f221e5c1dd85ef005a03141e781651362044c5358081006505463c88797077617bc01680c5079e05944d8879315661e5455887870bfa17dc29882f70192031c55180930966147c2c386fd0e4a18340a886b70d7613ec518862104e6256a0a8c36b0b3e1d84779871081030f0c1dd86470c860d4a019c7910f2e0eec2f7802d018a0f3c0b289b1028200ac1e683c907860204019814d08362554450803b15da00040048e631592070429288de8067100c3cb8791081e00cc5494081805a0504062802b0bfa0f240408aed025e2c940a88e330dce1ff45a441518f2e1e44016802b02822bb40978b250226237c05d80c705060a841358b32810303143cb8791079a0f241e183bb0002002473188df0192031c41686151546024c37e860c80671e443cb83bb0bde00b406283cf02ca26c40898a6b028a05040158601079a0f241e18033108a212c3d1879b101602040008009014a398c0e088a111be23644df40818f221e5c0158601079e0f3405088a1090e11ba019c7910f2e0eec2f7802d018a0f3c0b289b100561e4c5598795156218042fb83cd078600cc325821d08c227c4044808114621aec5e681ed163502061e483c301020af2044c36b0b3e1e1c2fb85ef0d6e18742dd84b6810303143c887970bfa0f241e182b504e6024c06388df1c6602e40148e78806700b43c987910f2e2acc1b5859f0f2a2ac43c383c9078628e43b28a310d6e0ad415e82730dce024c06388de805b1e4c3c8879715660dac2cf816f0f2a2ac43c385fd0bee0f241e1802d0f321ef44238033035a02043258a390eca1d8c51886b70d720af454f80a70dce04e446f853105ee03d43d9879b103e02244f886650cea1e9c70184fb0f92103c2598a93154616d42f3848709062284539802502a11f260d687930f221e5c559836b005a1e64423859f0f0e02043258763079200cc3ca8ab1147228c41e187650d6e0af435c8a9f02de1ef405381390f4e044404489f10cca0f3c555841f022a26c40398ecc8f4f0444392802b0f2e1e4430085f70bde11642c484e918c62aaa044c7930f221e5c559859f02de00b43cc87bd079200cc3c387951562211c040864b147228c41e1836b0eca1adc15e80a70d0600ac30083cf079a00e40444081835a00b43cc87bd00561e5c3c886010bee11843d38af5000601fc0408a9f07be29ca3d3c7c90f221e5c01583c3079a00cc10e89f10c020f3c01c81ed11421e9c5b647c98f221e5c01583c3079a00cc10e89f10c020f3c5be8b17007222843d3c003014906b6019802b0f2e1e441e683c3029a06b410e89f1049e00fc58b41ad829a00cc0168799108e1ef43c987910f2e2acc2cf816f00561e5455887870c020f3c1e683c90786192c4678a3914620af40538683007602263d388a0806700b43cc884710061ef43c987910f2e2acc1b5859f0f2a2ac43c386010bfa17dc2f78033035a1f74325861b14721d943b18a310d6e1ae454f87eb029a19e476c863f011214141e9847509161f2421b40898e4a1e4c3c8879715660dac2cf816f0bee17bc1e183bb014e0a8409c834f022229ac2c480888fd71e5c3c8879315661e54558836b005a1e64423859f0f0e1f7432587650d722a7c3b187250d6e28e4518861b035a00cc3de816f005618042fe85f707860eec75683df0c7e141470280a705420d3c09c8a6b00060c945b947dd835a00cc0168799101a1e4c3c887971566167c0158795156218042fe85f7079e0f243ee846107a60f7c54f86b90a52136405380ab1e16237a3eec033035a053401587cf00062bd23e7c7970f221f2601d802511410f5631083ec835b00b43cc88470f261e443cb8ab306d6167c015879515621e1c30085f714e606b454f86b90eca192c3d08461029a0f541278c3913ea18ea3d0c62107d514b622e824f029906b63c887970a5a029c4bc81ad146202a477488de835b00cc3c88797030e06b44f880010f221e5c0158601079e0f3405088a100722c02296c03302f600b43cc87dd0f7a1e4c3c8879715660dac2cf816f00561e545588601079e0f3434180851462020e04182938f422282041c7970f2201ec01c808313e1021635d82f10525020e0c38f0d006900ce01687990f7a1e4c3c887971566167c0b7802b0f2a2ac430083cf079a029445080830d6e1aec51880850d0600e44f8818712f21e443cb802d0f3201fc0198a9e810b1e5c3c8807f153e18041e683cf0056029445088030f7a1e4c559859f0bfa17dc1e480a7010a043c28288df07a60f7c0a6803b091a14b421b40838f2e1e44016879900fe2a7c42387bd0f262acc1b5859f0f0e1d843b2864b010600cc042452d849e2b240c38525802226fa042c7910f2e0f3c1e485fd014e043c46f80a9146218041e6802b014a228453989790102061c01c89f081071c943c887970c020f341e7802b014a22843c98ab306d6167c0b785f70bde1a0c09c803b02221ebc23083df14e6020c27c84e90b0e31cc2ad8aaa81071e443cb8601079a0f3c01580a5114217f41e4810f159a) (ReplayFast.packedGroup 6 0xf341dd83c3079200b4062802f1cc6237c17b85310f262acc3c38ef880df180401580330bee117432587910f2a1e5c55883cd07760f0c1e4802d018a00bc73188df05ee14c43c98ab306d6167c3c386b71de900be01987930f221e5c559836b0b3e00ac3ca8ab10f0e18042fb800f00fe2a7c04288df0a620bdc03786b7005e1ebc22e864b1de900be0b787930f221e5c559859f06d6003c03f8a9f010200bc09d802b0c020f3c1e6803b052501be0b787930f221e5c559859f06d6003c03f8a9f010200bc09d808511be1e54558853105ee02240548a31014e17f42fb83c90786141415e862100de05343e783e880df1e4c3c887971566167c1b5800f00fe2a7c040808511be1e54558853105ee022405385fd0bee02a451883c90786141415e816f005e04ec0158601079e0f341ef8082805f1e443cb800f00fe2a7c04288df0f262acc2cf836b01021e54558853105ee02240548a31014e00cc01680c500561e1c30085fd0bee0f241e187bd0f861e643cf87f9109e00bc35b84ff0a0a0adc1e980930f5e0f7c22e8a730c96053c3b1827314d61cac55584b31546032403783f481271e4c3c887971566167c1b5800f00fe2a7c040808511be1e54558853105ee022405385fd0bee00bc35b80a914620f241e182bd0a0a18841e987c10f3a2014019842107d2024c3e786010bde10dc23a848a81271e443cb87931566167c1b5800f00fe2a7c040808511be1e54558853105ee022405385fd0bee1adc28283c9015228c41e182bd0c4210841f484ff056e00cc01583cd0c961d5412780930f9e08645908645068a15fc3a6402f8f7a1e6441c87910f2e003c03f8a9f010a237c3ca8ab10a620bdc0174093973e10ac57c408982de06b2042c081006600b406287930f221e5c559836b0b3e05bc015879515621e1c30085fd0bee0f3c1e683c90786042c37380b9014e28c409c87bf0f861e6c3cf87df109e02143b2817b0c9608742964081806600b4062802b0f2e1e4430085fd0bee17bc1e783c9077604440b289b1022604545358aab0b1216143a2874302a2237c08586e70fc213a458d8c3918d21164214814c80ff00cc01680c50f261e443cb8ab306d6167c3ca8ab10f0e17f42fb85ef079e0f241dd86b90a5201fc08881651362045455585890b0a1c94254876110961e6c40784d7014e02ac040407f8f221e543cb8ab10a521e4c55986b9006600b4062836b0b3e05bc01587870c0217f42fb83cf079209ac46f810b014e04e43df87c30f361e7c407884f09b21d941e98459029a1d5c2188b1a806700b406287930f221e5c559836b0b3e1e5455885fd079e0f24019811100fe003c0448a9f04d6237c049810a84d714a40b782f7015606b607c87d70271024e3c887950f2e2ac40448a9f0a521e4c55986b900fe00cc088836b0b3e05bc3c380a7027202f43de80270f3226fc41c82f50e29022603f80330f2e1e440448aab0afa0444016879315660dac2cf816f00561e1c30085fd0bee024c27e84fb014e1adc3ab813908c21f0c325879f109e1d92049c0c50f2e1e442fe85ef079e0f241dd800102d214744d88aa30192237c08586e709f2314a03fc02d01261e5c3c8807f153e06b43cb8791006604443ca8ab1079a0eec1e183c9005a031473188df05ee14c43c98ab306d6167c0b7878701de04e43de879910721c4a03fc7910f2a1e5c55883cd07760f0c1e4802d018a398c46f82f70a621e4c55987870d7239f403f41ad8f221e5c30083cd079e00ac05288a10bfa2b2401d8e5b0f5d024e3c88797079a0eec1e183c9018a398c46f8601079e00ac05287ab1141022601680c50f221e5c2f783cf077602242d785b3152609ac4d840898a9200cc09585490066044401680c50f2e1e442fe83cf079206b41c0846f0216022446f80a9146209cc13b809301962a8c3ca87910bfa17bc381852088df152401981270222100c01687930f221e5c559836b0b3e05bc05381390f761e8c40a8561095211bc30585ef018a0eec1e781690f2e1e543c885fd0bbe002446f851d0e0220b2237c5ef005a03141dd83cf0066049c0b48073083d0e06019802d018a17bc1e783c307760d3c715812704d701cc0b44089805a031401587970f2217f41e783c902162bc404488de835b15240198111080600b406287930f221e5c559836b0b3e05bc2fe85ef079e0f241dd87250692190c2b28747102a1aa435787a305c6147c3dd8093154604e406580a70103042c46f4033880600b4062802b0f2e1e4c3c885ef079e0f241dd8165136200cc55581150b662be404088df018e024c04480a9146206b45d886430e9a1d1c1398eae835b1e4c3c8879715660f0c1dd87250e5629ac139835081131e443ca879715620bdc298879315660dac2cf816f00561e1c30083cf079a04e43de87990f62207407c85e7001e021c4e540818f221e5c1dd85ef005a03141e78165136216cc08a879315660dac2cf816f00561e1c30085fd0bee0f241e1810b014e1b9c09c8bab0f761f0c3ab87a30f3e205442785650eca1c94395864b14d611841a8861d13fd00ce01680c50f261e443cb8ab306d6167c0b7802b0f0e18042fe85f7079e0f24019808111be042c05386e702722eac3e187570f3e213c3b280890701020601987910f2e0eec2f7802d018a0f3c0b289b10f262acc3ca8ab10bfa)) (q (ReplayFast.packedGroup 6 0x179a40dc81f0bcd1fc640e85e68fdf206c2f343b18fe20ec22afc7ef076105b63c585b10e4e164c2af408f82e6023a0aac16d02a9233e32188ce81b7172c06d47b38f221eca3d5c7930f5502860bc80a08a4b05cc29249398f1e3c0a492c53b1cb5240e1808ed491c70c0472b48a18ff2383a052c1790149027e0bc809e814705e4051416982ea05a20b2c17502c91a7e3cb869e821f05dc087410982ee0422085c177021521f631f8e028eeb1e4c3ba47858f221e12391c7950e45058e0ba816282cf05d40b347838f221e0a3b9c7930ee51dc63c987708edf1e4c3b7476d8f261db23d7c1790f5d1fce1e78bfe8fdb06941d887ed0f9b20f43e647e98762179c74c87f286530ec419487e50fd1177e3f483b088ff0ec43fa87f288f3089c6b4423d88fe17b423c4237846e0edc11e43cf8f261e441e786010bde0f241e183bb1142316435585df0a2e238c322887d096e1d1c21b860d1bfe0d2c2bd861502ca11d415a800916f230646298b9b17822cf40a08289110625ca471c8a118b21aac3cb87930c0217bc1e483c318be240c32384370c1a314c30a88dd1782024c5f183f118320ad4004828908fa238a481c8a118b21e543c886ab0e061e5c5f1890318b22f8c1f88c19107e2f046218c5f11421aac3c986010bee0f241e184370c1a314c15a860f0c2623741448c4b08ae30b42138a209207181c0cd863291c31d545124899828226720dac1b51131237630786111032312a450c7950f2217f42f788dd0c8a21f462c86a90e021c0c28e82df1141237e0cb863291bb1e5c3c986010bde0f241e18c5f18b2225c60c8be3107e2f0447088dd08fa191c20d843711be314c15a8c4b05121d5404988e3945e1a2c51248dd91c22cf46238c59112e306462f87970f2a1e4c30085f70bde11d462185830aae220c46e881515122a2c546830b0d1a381c5008c5303aa10da470c00917c5237e3cb87950c0217f430784410c6206d420048dd98be311c3c885f70bde310c2c188830aae2a3a44bc7950f2217f42f78896905b190410181da896f1e4c3c884b6902b205441b87930f2220b246cc07d00c5233e3c987910b021aa43a348a58f2a1e442fe85ef07920eec170851d0e0d22863ca879107920eec3818701113f03a4170489d8f2e1e5430085fd079a0f240e0899a912f1ab46f5870290fb1e4c3c886b110f9223e2be841e911b1e4c3c8857b0e8d22263cb87931406193c502488388d6310a43ec3470e9120663aa8c528abf157c3bd8819104a215a423c7f90f2e1e4452a868d14b120ee4fc8729142120e63c98791140e2814393840c906f1cb43958092905b20545478729151920563c9879114a629643938a56901f271434589c2901b2734405c90b0076220a3fcc6970d1e00aa3f5c889112e017443c47e18fc221ec02e888c8fc3016402d896a8fbf0a8406047dd94fe29f432789da8f9f05343cb879314ea1a2c4ec864f14ed1f260a080648f8705bc05582f301f11ef60098249007221523ddc6cd0db61832050c25d01411ece2e18784821b009c08647af894e099405147ad893a168c30240db82ee036c0b447ab8dbe16a43b847a78f260c1436b87228f470f4414a82128f3f0dac3b1479d8c2624923cdc61907d11e662f485ed08b91e1e29a85c7092e181226ac5f90bd20e3c26a47578cee285238ac1730076167409e470d82de0d9c01c813c8dfb0a241478cfa8dcf1a9427584bc88df0bdc29885e711c203d2049c46f01261e5c3ca86010bfa0f341e48001001210043868638896f1aa43a4446f88de1e443c983cf0792024c00385fd00020434471800916a62de40778ad688df0f3c1e48093000e17f4000810d0012184c3cb87950bde0f341dd86e708de0b943568633096e070428e82a109d202fa237c7910f260f3c1e48093000e17f4000810d11c61e54524846f0f2a1e442fe85ef0a3a148435987028dcf1e443c983cf0792024c00385fd0002043447180090bde0eec1708a4916de032c553896d0a3908be11781dc8bbf1aac25b42f585ea069a2ddc4430099158605585990e1d14b617086ad0e01024e4d987910f26024c54b4529904a1eb2049c7930f2200ac3ca85fd0bde0f341dd868f142e08ec4db819d0016238c5248ea3012514961288493011912de3ca87910e01024e2908092891715f420e448389f20faa237c707012510de35083818c221832149c61f1c2109ae2cf8683035a1d92127c61d0b75024e3c9879101262a9a0d6c84f02a320943e1414f8d421832049c0cb17010226353860c810b1874306402f805e254449c8119120500be0178993022a2992041c61f0c2e0872040c3df08c101fe03f808106460c945fa408198220c7c614407f971a2ec41908b9080df185c33d40339c421a6a017c117022626b2016c325039500ae3c8879712a600ac3c987910f2e2acc3ca8ab10c020f3c1e683c907860eec01680c5005e029473188a111be00cc0a6803b159203bc009801115e229cc4df875716361aec518806f0cfe093c58b406f879a0f0c0c38e670c4e3b6410e40338f221e543cb8ab1079a0eec1e183c9005a03140178e6311be0bdc2988601079e00ac05288a100661e4c559836b0b3e01bc03f86b90d762a7c51880811d5a29cc4bc80131592022401c80a71e0e27c203fc601005600cc2fb845d0c961e443ca87971562) (q (ReplayFast.packedGroup 6 0x275c20782150c3e00bc5d5416d87760f0c1a9867b0f220f344e786150d1a085458289d680ff211c09f83cf091e181c44683c30776264c1a9807f081e05b4370c7f30dc20c945cd46e18c0e223462f416d8cf61e5c3c983cd078629a4527865316da274a03fc13f132600ac1c48609097a181c44683bb079e0f0c1a9848f0952100c33d86010bfa17dc2f783cd08fa10741f1846102da01fc13f86e10a0a0a8410a806b009505b601587970f2629a40b68a5e908f25941e78607111a19ec3c983cd0786211c4d78bb1171a184430a8bab042a2e1c3aa81e312c526be42389938afa049a423c48f108e17bc1dd807302d125961e788470c0e2234304867b0f2217bc1e683c3077604440b28353135e00ac04989930c9e01fc4b28afd04fd26be303888d07760f3c1e1811106a6211c2f781650f2e1e4c34289af131a1ca462f4afd831608524e7cc110c2a2c140e448cf931225ec06588b4913b1c9c4c9448f8c0e22341e183bb111e123c1e78352891f211c1dd83c3079a0f24303888f091e2d2430e86210c12223433d821d03b62bf44e7827f057a13a405e8e63000a233c407448f8fe6123c303888f111a070c03f8ee10c0e22344478b4516661e5c3ca8615113a066c31c4b33838619ec1e683c307762cca5a2c1c30cf618042fe83cd07860eec2008b338c2a000410a8239101e2c141928ba703c62e1a247c48f1071211e303888d079a0f0c1dd8b33111e0f3c1a98b4500fe001c11c8839908e20e25a2cb33079e2d125b6c61504292d160038b44939f0f0c1e6867b042a0eec1a987970f2201fc4e789d70d16274a5a4c44308352cce5a4851716652d4e33d8c4a969318243ca87910e022cce3008b331d9d2d16303888d07760f0c44783531dc2182413f867b0c0217f42fb83cd000603a420d80a309760f8c37084610a0a0a8410a804a966700245f64b2d83fa0642582c67b079a0f241e183bb19062f4c0f18c1095fb2f245828bb903ca2bf2582c1e303da2c12219c16f06ce00fc2194b258aae102a590c20308b12c6e3508b10962f0d2c41648cf879a0eec11a44b787860eec25b88cf06992236357888c962706840c0467b8cf6123e1e683bb079e123a588c6170c192c36320820303b12c0641f8bf095f3186c306483b8f2e1e4c41d4af59de21fc2578c68514212bb63458a108d131a4c344802a93fb0d2c0ee49f7881e160a41cc9f70f2e1e4441c89fc93f30d140ee48398d1627e233dc67b0c0217bc23a83cf079a0f0c41c8be3107e084c40787f31782078458649c7844e2cb241ccbe3138e1e5c30786010bde19ec23a8793036a114c33c863d00121fcc59e8c5f1106089c41c49c78cf6310a407c7970f22278c40789c693c71fe43cb879113be1a344f1487d8c7e112420d467b90fa18fc1e787970f2a1e4c30085fd079a0f0c30786310cf619e43198401089206fc109487d8c3221f2573c63f08352b8e2d0858895631ac45584adf8d5e15fc25e4ad787260b8a566c1911593077c0e54abd8ec23bc47554a59857e296253ec42707ba102c2608a7c956718bc3744ab1854209fa556c4c10d8d2aae30a860c954f15fc5324aa586e6094c1e84aa396262c441e84aa197462e841e84a9f898e1b1a50bc6b10536285a54dca5903252a6612f869e952f1d642c987e8952b15245234a93854609f2546c1bd055226d2545c549095d028625080a0808b07940224a8980123532543c42707b92a162a4840a95070afc50d4a818b1e0f7253fc3750ee90bfe17f872294fb152425e4a7b8a9212f453cc4c107b929d627284bc94e7187427383ec94e314d42904a6b89ce12ea532c6af097d297604a804a933704ac09380bd01820cdc1a1817513352966141826c94ab127c34f4a51869204aa524c4990d3d291e185812a948b1a8c1c04a4387fe39e23a6c4c1095d1d2e3a6860b0e95290603380d702d128fe3e583b0947b1ac45154a39884213041f64a318c2639e41f485330b4e1812516c5370e4528ae309860c944f0a241364a2583c60612510c42109820f5250dc0ef01a5285e198827e93ff0cdc4ff4a13855206ac4da4a07851609b2501c4a1014527fe1a183d093eb151405f49f1855a06524e5c7350c19271622883ec93870e540b449bf884e26f626483dc9093072c0c2830b109126de1bb877493670a1c13649b1843e07224d1c07d0089266e18183d0810b1a8c0424979863e25ce13781cb0506077c0ca496d86de08624adc4c7095925563a986990ca9254e18581cc92a30a8c4a4c6b1069209fa4a2c6a31c2d22e62158408916304fc09648a58ab212c2424c28304fd20f6376881c8f470dcc3d147bd82de3b42237c4910f7905c60b8846e84d705bc13548318f163be22b0c52b0ac1209e45888b8904b05bc71248219bfe22923e1c52b0f850436183810c8f3f1e2c3cf481f8f1a28e2341c16f0d051fd617d8e968e271e34389413b82de04ea09cc16f027104f60b7813c8ef71e243bd408b82e6022a388c78d0e211d7e3c5875e812305cc048408d82e6023234dc78f0d3503e60b880f881eb05c407a40f382e203ca07bc17101ed1d863c587608ecb1e2c3b2475d8f161d723b1c78b0ec51f6e3fa87da8f8b1fd43e247ff904a1ffa3e5c8250f95201641888048ff720f43fd48179092205a401c84910051f9e42487e68bcf209c2f3481d9042) (ReplayFast.packedGroup 6 0xeec1e7814d05be1acc1a7824b0f2e1e4c1e68a69079220fc11a868d13f50f261e183bb079e053416f86b3069e1aac606867b0f260f3410a848f13a90b7e62f867b079e05341e183bb180631bc63b86a10d5a31cc1a78c1f06420b7a125c14d18be19ec049824b0d421aac639875518dd092e63b867b18fe0534352809318be1d5464241c78fba26aa0b6c115126d05360cd807f1c5a19ec0a6816d184219ec0a68c0718be0c843ca879104e20afc3818c7e82db053433d816c836b3bf410a414d80fe183462f81b50a92066c1e183bb038e1c9c015814d0822092c1a786871029092e62f81b5106e071c3aa87270056193c0cd814d0822092c1f88c58849719ec1e683c3077608d44078839042a0d3c6f98bea838f024c3cb8793079a0eec34481c7046a2bc20e3c68918be06d42a483cd0776071c125888c838f1a1404941b5833601fc3cb8793079a0eec0da860d0ff2071c1f88235079237cc2fb8747082a28343468aa88e8f22843a345f798be1d545f543c9879a0eec0da81c707e208d403f860d079219ec1e182150bee203c0f18bb4838f317c0da807f0c1a1fe41e4867b079a0f0c41d8215091e17dc4f187cf0e52071a3e7c7930f9e278241dcc5f0ff2066c3cb8793079a0eec6f98c850eaa227c5548415114220ec3a3489f83361e4c1e683bb0d1a1a2c41f8235140a105450647f9833619ec3c883cd07860eec0158093029a193c2088413151e27b43fc8215141e20ee41f8234879330340da83cd07920f0c1dd83f117ad06d662f807f0f2e1e543c883cd07920f0c1dd834f036a1d54049889f181a1c0c344868517ae237c41d489f98be06d41e183bb069e0b7c1908c1885bf1d5404987970f26093e3428a68836b1e543c881b50e0231620dacc5918a61e543c8870307760f2444f87950f221c0c16f807f0bfa17bc28e824f036917de0cd8411082a17da4e9c4430f39273e35984be938f07940e449af8b7a0e2476149938e8a04924bfc6af1c5d25963548e2e92c724f44cc8113149923762bf812691132734486811312bd1946328890c9107239c4b0811712b9211e2598584904319141a581da8c03167c09e40f181e21fa20a6c847029917de3cb87930bee276c4f5864d13d117de0ef87970f2637a42fb45638d6609fa296c3250399066e0cd87f2846713a41f6419b97c6070c1e183cd0cf6066c41f8214833708cc41f807f0466002c2b187970f2a1e442fe85ef0c66066c2968ea10a4114b63ca87910e0e123e33d848e8467070c29683cd077608cc2b1867b0c0217bc23b89c718962cf444188888a5b01fc3ca87910bfa17bc0048007000225940ca88dd0a5a148428e88210d561c0c15082bf12c5259603f897e91bb002400385070a5b14b45f6456383860f341dd8563001208d446e4963879a0f241e183bb16de2b3c50d8b5091bb18042f78475101d158e0e18562912f19144fe452d8f2a1e441e483bb0a5a1c1a446c7970f2600ac508872714151f765318113129d1af60f188488ca715742064651822a257a2fbc7970f261f722b1c6010bde0f341dd847b0472203a1f0c559095d01fe5a986150c12181c3c987910d7a1d24185807f0ff22f043f981e3038d01fe30a83c3079a19ec1e7821500fe18042f7847516a61e5c3c985f70ac62784548865107c229da2b1c61507860f3433d83cf042a01fc30085ef08ea2d4c2fb86530c2a0f0c1e6867b079e085403f86010bde11d42b1880e8d7b01fc35e8c428f9f1e5c3c987ce8d7b18541e183cd0cf60f3c10a8b530f2e1e4c35e8c5f0fe62f040f188dd0f9f024c34589ee8ca7194c3e783e188ae0f841f18e788d7b18541e183cd0cf60f3c10a807f0c0217bc23a8b530f2e1e4c35e8b0513c2277c32684088d7b01fc30085ef08ea2d4c30a83c3079a19ec1e7821517821e4c3f988dd03c6278232bc4c707b519562108050891f31fc0f18bce80ff01fc5a9848f0d7a22340498685091e1af403f865703be2d4c30383cd07920f0c1dd86550842225c60181e500a22a8a44bc1db083a0c2c2a487308d7b123c32b8b530c22185435e8755179a078c1e78c0a8d7b17dc30885fd00fe184c27d86150f2e1e4c0498685153a380462987930f2a1e5c55783c907861af42638a2f17b60fc415a474781261e5c3c98aed1409195e247865711ba024a32bc48f16a601fc3a386850cae2236308875518e51d1e3a3848f16a6223444b87270cb5225e30487910f2a1c0428384b0911b0f3c33d83cd07862db4247872500fe1d1c5a9879707860eec446864d0e52274c44b834e911b1e5c3c9868513dd1d1e2478b5300fe1d1c4238c770f2e1e4c2fe85f70c2232143aa8613187613ec26386851539211e015864d01251d1e3a3861119091d1e3aa865a891f123c1e7867b079a0f0c4238613042a1e443c986090c0e123c3a383cf00fe211c5828611187e31ec3cb87910bfa17dc64384fb098e279c34289e4908f1e443c986090c0e1d1c580448f891e152403f8c770c2232143098c3b0dc3131c257448f8a9201fc30487950f221c04283848f096231ea247c7950f221824380807f0bfa17bc28e86090c0e123c1e784b6891f1e543c882d90e0505b65f483f118fd01fe33d8c4b108e04fc4c9807f0d0a181c44683cf00fe1b840b683bb07860d4c423813f091e19ec3c883cd012619343278755029a))))) (q (q (q (ReplayFast.packedGroup 6 0xba451f8154988f05d43968729038d310e0ba872702db05b44c84c3f85ae3b1a61dc253043930e6197827e985b07840c0410f860602e429f810e9853191c20d40a584ba0292279c53f09f513b627684f303f13096220841c9847078c0e54c218d5218f43a84c1f883a125420f4c198c7a1a8c3b3874e9823168c22e4c0d8856102a605c6a515f108ce3108232816f02dc08b826e980f0a0c601c4c101812ffe1a2880e97eb0a8c35386ea97e3223c2be8bed8c1612fa5f5c2310456066a5f4c27f05f20a025f1c44308312996143818504de27960ef830b03b520e6320861b13c91e4e1c58195107226d21ddc4950d5e0eec3578a650f2612f25edc4db1cf12f4e26484ae8a23137c28884b8867b0cf45e7c2d505012f3630285c108392f260d786349213180c2fc8457173522fe1a58124917b05dc45f80ab121121fe43f801311792f06185826e875b05e40ba83cb07720eb403c4bb9898e2d925dac17507820ee43d64bb18c0617e4515860d0c1e11825d5cbab15d52e8e5d18c449757002457f4ba7861604925d1c57d172d2e7e0bc804a973705e40264b91850e09ba5c6c7170dc92e1e355860c97032d040048be696fb0f1c1e083cb07722a8c2648b0896f30da40a943d1873e0e841e8813c96e70dac3b04b6f8c221c5c31b4b6d8d4e09f2563c17902ee06840088035158d2d4e260828301852d161078194967b0a8475d48478b4216fc42346cb82ae049210dc6330c6a150418286cb0e461ab415b4217842e0efc10d4b33878a0ef417c8193031a186c10c482f85ee14c407b882f011d174621184251035059e17b871082c317440b440e78d66039c1408161071e059c28a8b3281cf1acc1ca80e702ce2cce2e284be960b156c2574b01841a081c0cd4afd840a082c0cd47ab86ea1eaa578c7670e912bb63218e5c8eaf1d5c31d4ae7898202f204fc1af000a1ebc04f84a50c692b3e0d7800503221ebc1028635157b12940514aaf89362aa62e0847c954b1124107804e953b07f40ed4a9199b62a3e2358daa94ef16943b94a6f872e1e0a533c1f514cd29b60ed81dd03f607d4116819a94d306bc30a83050325299e0fd81af0c2a073c0cf838b03260be40cd445f8c2a117a51ac1fd1469295e0ff861b0cf9293e30f814e946b07640ed83c913c528c62e78126945f131c1ee4a1183fa07fc2304a0f8c8e0e6c1c881dc941b150429e87a09417191c1c9838b03b928163a587510d461dd24f3c6210c8e27840ca819103b60db44f349ff8c8e27ee4fd841a93fb16fc0fc85350a661e824fdc62107aa10741f4853b0b82168424b81f8911b16fc44649ef83fe186c34049e383fa2cb44ed89e3032927b63aa86c693d72bd43b049e583b607640c8819513c20db44f249e386da278a4f4c34b0255279e323880f03b227961c689e384aa066a4f0c195060206424efc1bb0325276e0fe8b2d060206524ebc5330a4127562d381f8933706441b9819288bf06bc0c8445b88be17d422d48df8b9a1e0a450c5cd0f09227e2e085c7097d223629a82ba907f19043064335866a076a41dc203009d20e617d87f8906f07743fc81d881cf0e5407388198b9605a240ac46b0819203e32381da8ff3096c1b7819a8fef06bc31b47f382ea1f8e1a281248faf05dc71d47cf89f60a4c27e47ad869e04923d1c17701791e5e35984ba8f2b172c0b147938a661e462e381f88f0f1d0414047798d6209fa3bbc427081105961c785c5024605923a3c64308390bfe17f86f31ca5178e2ed85e10bc61ca41bf8abc8d13145c35584ba8cf7167c7788e231d221d8c09d832503e1188e17886bb0e2118162208ae68bfb0ddc33b87728bef1514184810e8bdf189c30644b78c461834247c65f0d3d0fc6522877487a31f5c07a43cf8af610721e6c45307d10f260ec838d03b50f0e2fa85f30bd20024290851d0d560d5c1ddc5a30b4e12f21abc051009a09740514355818202f41818e32805700ac55242eb8056266a16fc02b14610b1e01589fe857700ac3d642b980561e1a127c02b0f45092e0158ea683f300ac302419b80560f420a6c35507660d5a049c2bb077a0ae203fc1f903b100ae0cd802b0c860f3c03f84b718b101fe0cd802b0c8601fc71b402b87860eec1e7814d049e1a9c1a786a10496024c0158c5f0cf61e441e68c0d18fe30945f6864f064220fc10a89d6849f092c0498c5f0cf60f3c0a683c30776093c1a786ad058e1d5463f42c787760f3c1e1824f029a0b7c1a7424f879e0534163824f18460b7e3568c84849f317c1258093058e19ec1e7814d0eaa301c190824e858f092c049802b079e19ec3c883cd07860b1c63e864f13ae1fdc10a42c78f2a1e441258a6f0126317c33d814d0eaa1aec137824f98421ab462c424b98be19ec1e7814d0f2e1e4c1e183bb18b21ab41a7824b180e3084190824f079e19ec1258c0718be053462c86ad18420c843508c7d07860eec1a787970f2a381c3428a668497053462c86a118be20640a68c590d5a092c62f8c1906421fca125cc5f0ef21ddc1e183bb079e053462c86ad069e092c254807f0f2e1e543c983cd14d21a3434589fb14ae08d411c805500ee264446f87930f2a29b43c885fd0bde1c1c51a851d05d6031416381550f961f8a125c14d0cf60b7c35286ab190a31fc1e7814d05be1aac6068c5f0d66309419087550786) (ReplayFast.packedGroup 6 0x31ec499849304a205d40da802f0f12065c2d98c6f189605ac0b6874b0b26320417a8c7305ee14c43f488230eb2210438842f582f221b428d8ae900260044493862f120906d609881150c060f2c0da869f126506d60cb8131022a17c41dc878305ea31cc1c18593126e1cdc0da4383826231bc0bc811510da124c2d9816b18a50bd62f883b90f0a05e408a886d092609443c785b318de05d40b583c10bf205dc1eb86f5124203ac49780c705d22dec29387170eea2dfc54b816c836b0f042fc85930b1e24dc49687bb0ee9065e0bc8131022a21b4637817507460e240a38143070e0e0c0178915124231ec1eb893318e6124c4178011032e2412098c1b50c060f2c098869f14bd04c60bb81b511a20bd4530853105ee0fc44988179112605d44c5816b078217e41e58251092621643ee87730eea1a8c4a7813306c60d9c0988135143e274442a86dd002226e40c38e2f0429253e0ba898b07122dc40174133929e124c12887e9076204cc09b8529048a14940a080f4929f09444a7485984a214c417b836b10b2253e0a58149028a0ec4294824518d121661b5859f0926094429882f70fd2179c0a3814303121494097817085eb0fc40da817711a224c40bc889302ea262c625816b078217e44b582f505e60ba417789b91466287c31583d714be00bc24985bd10b21dd431787dd1496167c29789ae90b305dc468893102ea262c0b586b70db21b5c52d87dd0b3214ac4f543f1836a05d44c58c4b078217e43c4878b158a00bc3ee873707e10bd60da89a912d60bd40bb88d1126205e444981751316312c0b583c10bf20f2c1d88eab02a614a4122894d1de21f34525894f137200443e18a5b10b21dd43ee86290b3e1e7c0d38a5f02f6124c327809113a200dc10e494f836a26a44b582f5129d26a60ba898b07120e0c01783d7146525ae0da893102ea262c1e085f906c60dac50f896b0fb9253e0bb88d1126205e4449816b076225343178a4a929b0914294852f18f9216635b86d50fba167c3b042f582f2224c1268251137218ac52f41b5989605e40ba816b18b206d4089835d10f60bd42eb85e10a4e14bc29889a5132a26a431386f5005e1edc42b847f049a09444ac862d134d215e0ba82f30c5e25623dbc8590ef51bd62f883b90dea1e12313c17506f20dfc4be832787ae00ba17ac175036a044c0bc887b06ba31641e3816b07820c9c4ac8011049a0bcc313802f18f6269c3c7849310ae0de44be83d713521edc42a8091014e02a43d489771d2a1f3438882f50d6e05ec15e47b785e60934008817507820f2c01b8039025e220c07c821d0f6a05ec3db82f490af0bcc1268011076225342948ab88c4f3164179817902ea044c43d824d00220d740b5860307961e241bf894d076204bc29480910926189a193c175036a044c0bc887b18b2312c0b583c10bf2253c19383a105d20bdc177897d135225dc31589a709260f5c01786f70df226942db877b10ae208c62f896b8dae1dd237bc3d70bfe1e9c3a58c8887af17c41dc86f70f090c9e0da811302ea0c9c1bd837906fe25ac4be802f032f065c64185f107960ee41eb4c83878217e43b987e596e21dd21ebc7850f0608d435486450e9d0c9e0da811302f205d443d860307960c9c1288626864f06d4089894f02f205d443d835d18b205ac0a983b106d214a463e8995064e18bc4d44327836a044c0ba83d712ee31640bc887b02d6253c1ae815306d20ec42948c7d132a18b44d381510bbe1f9423f881110a20f042fc83270eea1adc36f89a10b3231fa1ebc16b036a044c4a7835d02a60da462c80a907ae03e263fc0ab0e2a0f6426c4327836a0d740898c4b02ea0f041e58c5f13561e7c3b086bb0c9e1adc4bb888311c6061c133821503860c9a63ec01309222de607c8ab9825e02424a7c1750f1e1e344d3862b13510f5e0ba81b50226180c1e583d70f1e189e34f89a687af06d40ba811318b205e443d8013132a02a4141835d189617fc0b586030bf20ec40a8871512c6253c4d083d707be30f422b86270c86183452286af09f5253e0bb84c1058b030c5ae41b598b205e40ba816b078217e40bb88fb10e60df4162894f0eea06d436b86d5123e030c4a1835905de02b42958ab9129a241c315894b04a2054c1b480f9002618bc49d494d802209345bc80f8836b0b144a78c59129a0bdc298894d0f1a17e41e087730eea1a8c35b817511f60df40bc887302d6180c1e586110e221a7c421894b04a211fc1ad83591222247c5b887510c8a06d25b8c5f107721cdc21b8784858b05d447d837d18b20d7c162894d05ee14c45b84c7b8c060f2c34f4b718f1605e4439816b0c061c4c421847f049209444888a9912950b163a98c59058a1d2c625817910e605d447d851b15d2004c008893b0c5e241a28dc00100062d2c0a08b82858b17c41dc878506be1e2c3a9817511f60df40bc887318b2312c0b58603079605dc37786f70dea248c07580c705d22e0c3a7869f0c8a252c5b88251063e177c28d82c4989717c41dc87250f06312a63bc17902ea21dc128898c98e705d44c78115126905b60ba816c98df05d40bb88ab022a22d2634c525025e03d2631c94d022626a262fc1130b3e26aa62cc17502ee22ec08988ae98a71e3417b85311d89312e0ba802f0bf20f043928773188e310c30183cb0d3e1a1452f4a3f818e)) (q (ReplayFast.packedGroup 6 0x198c50f8179112605dc4688011002626e4525818702fe17bc3678bca90071d942468af48067094424980328fcb05e44398931025202041248251122219b43e646cd82ee22bc35386cd0d9e250c48f80c3015a2d623afc66b18851d76249883d12711806246803b0fe2200c21a408782ea04a40408c190ebe135c08a85af005e16c43c4817910ee165463786b702d605dc36a86d70186261c4b8852b01560bbc04344d782521d7c637808118321adc325817902ea05ac0bb886d11de16bc2d9802f0f121d7436a86d7018624b448e858f0a560bbc056808796d615742ad8b5f09ae18fc30088111d0e2bbc3dc87f1010e03e23aec17511de0e242d9816d1886164c40d875c8ebf020460c86b70252192c0ba8117023216bc017872d0b620dfc3f2890106be1d7c40dc37910891f960ba8177114e1b5436b80c311ee23ac0568b6a8fbb05d40948081183216bc01788fb06fa316435b816b062a311c19186d50dae250c48f82ef015a3aac73f82908f9b05d44a58113134d1d6638b87588ec300441798091026a11fa3acc179112605dc468862b0c5226e401a801115c91b6e09486db14c1071e0948175038d1bee1bf877a8dbb17fc1e383c10bf2029c05580a9056e13fc50e46db82ea318a369c12902ea28cc4bd811512411a3623e84168d17020431e874f0ea219c631e867113951a163a7874b0d522282341c179110e00ec488464f8e6a28aa326c17902ea267444d8057140118963568e50825305d40948b968c4718fc300c4490839178e31f860c8b5f17c41dc87828aa3184438b86308a37184438b863288bb1914042408182ea04a40408b9684f7077c0ed41b588d610220cbc783026304c43958729135904c644e898a8103065c0988081023205e40ba811710d231ec47e84930f1e05dc4538c4b0bfe0f1c1e086030bf206d43ba89010b2609ec017874b06fe3204326868b11e623d41f8852b0a4e14bc29888f711f223c447f83df0e4618943788e4308ad0fc60b58ec286f3214c3bd427b8262020408c8175022e09ec47585f907821dd4480835f0b26065c0bc886918f623f424982510f1e05dc4538c4b0be205ac30183cb07721e143c183830d521d3c3f8881d0c86191477888a30ec6193432788f31106117410a8037030e024400888e484f702040ba81310232045c2fc83c10eea24041af8593032e05e44348c7b11fa124c128878f02ee229c0b582ef04f60e0c40d87e91d2a0de431188ed07ae23fa1c1c17502ee229c293853111f21bd447f427b8262020408c8175022e31ec47e82698d0a00ba0dac1970262020408c817902ea045c4348c7b11fa124c128878f02ee229c625816b0d6e06d4480859306be1d8442788230a56149c29888f711f223fc36c86f511d600bc17785e2836b1adc0cb8131010204640bc8175022e21a463d88fd09261e3c0bb88a702d606d436b86df11fe23dc17b85310b1e206c74a8710836b17e41e08773032e04c4040811902f205d408b886918f623f4128878f02ee229c0b5860307960ee4475835905de06d40178a0506fe190c32283b10a521a34474823900aa149401b845d043223cc01e8882836b05d42fc83c10ee61a8c0bc8869092605dc453816b0e6e18343dd86d311ee23fc2c78c52832f04c4040811902ea045c0bb88a70be20f042fc83b90b5a16c42d788f9005e23d43c287830dfe1bec0da88ed0c8618343a787750db61b7447b88eb018609ec056826916b102060bc81750c060f2c0cb88770102124c34f898c8103180c1e5869f02ea065c040802f0d0a2632040c13118de02046398175032e23bc2ca816b0706314a1c3c7b903122de21c1c131010231cc0ba819711de165463785ad0aa216bc4c489850a6205d447785f1078217e41dc87850f061bec0da86430e9e18343ba86dd0d6e1b6c4b88167130e02a477241b58be2180c23a4081870e05d40cb8131070602040da85ad0b62262437a802e870f05d40cb8c4b078217e43c4878b158a00bc3f28990810305d40cb813118de14ac2978987130202043148c7702ea0e0c0bc88770c5e255c00882f301221ea43e681a480eb01d411d408182ea05e443b88ef0c0617e401b803b0102260a1c1c17502f221dc17ac493092226343148980836b04c40ba819711de16540bc887718de05ac41187f10bce213c3e88e231d0e06243dc81b5131a18ac3148957130209341798c7c836b04c40ba819711de16540bc887718de312c1e086030bf21a6412881b50d6e1dd40b6879f0c9a193c4c1888305ea261c1c1897105de1f1c63e8037010226021c1c17511de0dac0bc8877078e0f041c180370c0202440538011057a061c4ab43838782180c2fc83cb043a118430a818707be18d217ac17502f221dc47783c1079602ac35f868312e200dc10e817b030e255c00882f3034d06d60ba817910ee23bc1e085f916e626443ba86d50dae261c4b882ef06c631f463f4197826231bc0bc817502d60f042fc8177022a16cc43681b5005e1e2463d89330926065c3b98775140a1adc32182f518e61b5436b892d123a030c2c7852b015a1fc45af8e870ab2135a17ac131022a31ec2d98175036a00bc3c485f90782065c3ba86b70ee628143218c6f05ee14c4303870b02f221b4499849302d6180c2fc86310e22210441185910b1e24a46f8892c832f05e4098811510da) (q (ReplayFast.packedGroup 6 0x71c3cf884f129a265442686ed0022256431689390f99023609480ab18b2044c09b814b0266189c36d853102ea0dfc017831b02f221ec1ae80810c9617c40b5860302fe1f342498197110619dc4cc803b0b3a07cc4198529100e208c046843508d20154201847b133907ce0bc817510f6124c34d4197892600e40f88e9110561a6a0bfc17502f221ec2f883b90cd6199c336899900a61e0c3c2803b12ca2c0a0a5c17902ea04a4055811310f602043c7878b0f9a26ac335866d1332014c01d8ab6826f05e40ba81290156044c43d80810be20ee4124825111061f3432f866d026e1e0c3c281478d521d3a09bc17902ea04a4055811310f609443e680810492220c3378999007619b462f81c70cd2197c1ae8c590c960f1c1e0874b02621e7c58f884f105a083c0a88c0f0e2a1f1c18f860d014e25dc61386a7057904ce0ba81290156044c1ae8c5902d60f042fc81330bae149c29585310a5e26944d086db132a1bd442b802f08fe1edc3928c470daa1dc2099c175025202ac0898c590102192c09982e905ee0bbc4be86db12ee0f5c0178135038e317c623879f108a214c3bd85b7134a1be437b4135810217fc1e085f90f4e1b5c6108770826705e40ba81290156044c43d835d0102192c0b58eab026604d409b87e918be16744b1866b00661f3209bc05502ea04a405581130be2180c236847d133904d60b580ab06ba3aac099847f10a2157c451817902ea04a4089887b0102192c2f883b9026e02342ea80390076220c4b18677038e1d8c3928196826705e40ba81290156044c43d835d0102192c246849312c61f34335866f038e220c01c867a815704a4040817902ea05ac0bb898b11a2224c09a814b015605fc36d878d0a62051c60c85af005e0e2409981f314bd04de2af87e9114604dc046414782ee23440bf86db0a621e34055813502f2224c0ba898b025202040b583c10bf20bfc52f885904a2124c0998a630712051c0a18771005e20bc31e87350022004c4dc85ef14950bfe0ba898b025202042f883b905fe0e2401783ab8f061e141b1c6a91ca50bfe0bb88d102fe1b6c29880ab029604d40bc8893010205ac0f9c78d0c9620c43888a63108619b423f824913a105fe055814b026a05e4449817711a204a4040864b02d626a40bf8ac30066297c3158629137200d40088ae082ff04a44d480ab029604d40bc889302ee23440ba898b0102192c0b58c190b5e00bc3c4875914be0944099847f0bb614ac4288a5b0eca1b5453140ab829604d40bc889302ee23440ba898b02520204325816b07560ba417b82ef0da61b6c50f83d7005e16f40bf86d70db2071c52d859f0a5602ac3b2826b109e00e401d882313a2258c249866f14bd05fe0bb88d105ee1b6c17486d305e626e41d480810bfe0f042fc862b05fe297c3b88525038d052e0bb88d1010217fc1e085f90d6e052c531877102fe0ba417b86d305fe1b6a0bfc081078217e435b814b14c61dc431e817711a217fc0bf80a70156296c28284ff0c3238320bfc179112605fc4e88249026a05dc468812902d607cc2f085db0a621c3436d815113520ec20f9c081078217e435b814b14c61dc431e8179112605fc4e88039049205dc46881290bfe05d42378a4b03e617742ce859910aa258c52d801107be26e427d86af0bdd07ce0bc889302ee23440bf89d108de292c01c8249026a05d44c5812902d61c3438787bf02a200441b489b901ea18bc0a186db0f1a0ec20a5c179112605fc4e88039049205dc4688175131604a42cf83630db614c417b814b014e20940a183d082970d8c36d86b914b61aec50f817711a20bdc0a58179112605fc4e8803904921adc09a81290102192c2ff83c7078217e415e850502f60f7c0f98a4b129a1f621b1c179112605fc4e882490a4a297c3c5813502ee2344094816b135218ac31489b914960bcc4a683b0829705e4449817f13a209242928a5f007205dc4688a4d00a6052c36d862b0c522b1c4dc414b82f2224c246817f13a200e412486b7026a05dc4688175131604a42ff83c7078217e435d86b90a620bdc50f8a5b0296029c15e850502f60f4c742414b8b3e1e2c412814b0f7905fe35b813502f2224c0bb88d102ea262c0948081078e0f041b181c70f16167c0bf83a9049a09444dc8a5f0c5619bc36d8a4d0d7614c4246803b143e061c15e80a7027a1ef43df814506d203d20bfc363038e167c0bc889302ea262c040864b0be2180c2928a5f0cde2934246803b0d9e228c402808d086a015402c817e8d9f05e4449808106c6071c2928a5f0cde293401d865f0cd204d40bb88d10bfe0f1c1e085f90f821c543e380a70156287c15b8a5b16ce13fa292c59f0f1604d40bc889302ee23440ba898b02520204325816b10b2124c36d89a9127220cc41a86ed0a5211fc3b082e913721b4c31783d7149600bc29785bd10390d8e09a8179112605dc4688081078217e433686630cee1dc43398a5f149a00ec2ce83630f8204f405385250152287a292c3c7078238dc15b436382f2224c24980810c9617c430188a3100a149421a805508d605fe201847b14a504d60948179112605dc4688081078217e41d38367026a0d8c1b589d1143e298c336866314be1b3c008801302fe26e452586b711c61dc435885ee8d9f05e444984930102192c048852910661a6a0bfc9d10102) (ReplayFast.packedGroup 6 0x263c040864b0bfe0f1c39182f501ea024401b80390076220c4c186770cca2ec40b686ef0de61bc43548131119e03ac5c140f582ea05e443b85ff05ea05dc45a8011049a0bcc2fc87a90a520da43fd88330f861a6c4c3898d0c52260429783f51d8203e2055c08b02520204325817901ea135c055811318de21b40a58133092612444998629124d04ce0bc886d120a00441268133011d052e0bc886d02ea23bc02a8059125605262f881378c0611f2099c17910da2414008824d05e605d447785b30bfe05ac2fc81770f5214a40c483690ff620cc34d89330c5200d44938ab50a5e0fd42f380f907a6163c05385051259044e045812902f205d40bb811910d2229c08988e505e60934008813311fa18a447881370fa2069209bc17902ea21a42488177114e14bc3ff83f2826705d40bb812901160464453817910d2004412682f30102192c0b5878f092624e44148833106a214c29487d30122069c0998383005e1cb437d4133848a0bcc41180f90b22163c6fe817d008d02ae094808b01ea020432580ab0c5e04dc0bc817502d631bc43688ef1266249c2d9878f092624e4297801310661ffc411813307e904de04581290102192c0bc817502d605dc08c8869114e23f4478878f092624e4297801310661bb43ff83f502262074099c5911501044e045812902ea16c42d6802f0dea23e207ac17518e6046447f40ab815618ac49a40ab811604a40ba81190c5623fa045c12902f2022c498887301ea093412889070f9a04cc040808b01ea04a4498817910e609443e681130fca071c12489110cde24f42cd848d0cd2197c12689070486246c1d483af02ea23ec0bb88af0c9605ac1dc8531015603dc06280c7028a248c41187f5109e207c0f9891e8157022c07a87e5038e05e4439824912220204094893104a21f34337893d0b360e9c32587b11de202ac3b141358282052449f80f6822705e4439824d120e05dc45780130c5a24ea07ac175011623ec0bb88af02f221cc498812901020f1c1e0813702aa01540a08059128208bc0a583a506b60c341ac8911123e198c09a86db0a62044c07b80f50022004c05389071276061c15e86cd0bdd044e040808b026e24c40a5812906b6244433687cd0226192c3da86ed0d35052e0ba81290102022c09b815500aa23ec0bc887300b22504117802f0f1205fc0a4814112620df40bb88af02d6054c17786db02963a02177c53105ee1212117c5f10c060ee43c1847b0ce218f420e415382fe022c0ba88fb02f221cc0aa8129029204dc498837d02ee22bc040816b0022004c483893b0c5e1b6c3c682f70bbe054c4298e9505de18f43bd82ff005d05fe045817511f604a409b893106fa05dc457816b078217e40bf4155826e022c498812902ea23ec1be8177115e05ac1e085f902aa05fe39283150ee21adc2d7802f0f121f7436d853105ee22420aac137011624c40948177115e05e4439808102fe003c008890702aa0d6c18883591222060448f86631206061c594822f176d05560bb808b115e04dc0bc887302fe00444838013127618bc36d82f70f1a24c40ba88fb06fa02040b583b102a61f2c74a82ef0c7a055417fc7350bdd0556040863d011624c40ba88fb06fa05dc4578129078e05ac1dc802f18421d442de86b102aa28fc06282e312450bbe0bb808b115e241c49d862f0db60bdc29883c10bf21dc435b871082ff04dc089808b126205d447d837d02f221cc04085ff078e05ac047852902fe0bbc36d872302961e9c60c891f158a0d641d842ef82f2022c4398113011e14a409b893102ea23ec1be8177115e02041e3816b07721e3417b882f07620314063835b06b2248c488891f05c6198c33981f384ea18320bfc179011621cc089808f0f4a214c294893102ea23ec1be8177115e04a40bf86db105e031c06481451246251c3bd86ff005d05fe09b808b126205d447d837d010205ac0a5817f07620d6c1ac8911123e198c33981350dde18320bfc08b126204a404081750f1e1e2456287cd005e18f439a86670c19052e0bb808b115e0ba41778923123e0f5c09a41378226022c498812902ea23ec1be817910e6071c09b85d50b36165c4b189430156052c017874b02fe07cc04783790f4907ce0bb88af02f221cc009893b07b2065e1ef8c3c82ff05d404588fb02f221cc2f8860300aa016423e8940829705d409481c7026e166c4b1808b0be20ee40a5894111421e0c354868a8297022c0e381370b2e250c0ba81290b36258c2ea893106be1e2c08988fb06fa05dc457817910e605ac02c8a3f12460f5c36d82f70abe228c047800f0026249449d4137838e04dc055c7250be20ee40ba8129038e022c0558930826f022c498835f0f1605d447d837d02ee22bc09480810c9605ac3b1884510a2214c23f82e905ee248c36d83d7005e16f43bd4113811624c40ba88fb06fa05dc457817910e604a4040864b02d617942ee848d0926258c3e6866f0cd6071c48981130ec6214423f82f305ee241c099c62b0db5044e09485f102ea0ee439280ab8e5202363c1802e811704a4040864b02f205d40558c59022621ec09b814b02660e8418e837b0c4e1b6c298808d038e317c3cf884b109a21441b488a302fe03e41c380f7025e121c3e4808a82ff04a4055811302ea05e443d8c59026e052c09983a10102192c18e808d18be)))) (q (q (ReplayFast.packedGroup 6 0x5d449c8868812305d40948033005e021c045808d022e05dc08c88a70a621e3404085f107720244055888306b603cc2c98591120223cc338878281e72144325817502d6179c3b1808f120102ae0bc817510d205ac05585e7091a124c479866f11f902ae0ba80aa8123021c094808b011a045c0ba81770232229c17b817910d21e34040816b0152220c04880ab8b261644480867711e5024609481750116023408c816b010e1e3408b817910d205dc45382f70152220c019802f010217c41dc80911202198c33989cb0f0502a61ad824908fd024604381290116023408b817502ee046445382f70a6205e4434878d0102192c0b5835f0ec611fc42782510492208c47e8883091a19bc4794033810e04a4045808d022e05d40bb8119114e0bdc298817910d21e34040864b02d61cb42d8837f006624042c9835f0ec6213c428882308fe1234249824911e623f43378882806702341bf808b010e04a408b817502ee046445382f702f221a43c680810c9605ac048859111e619ac33b88fd11060d6c0194091810204a4045808d022e0464047837f0b621cb4043817502ee229c298878d07e1023e0bc817510d2123424988f30cd623f2046c0870f1a022c09480810c9605e40ba816b18de14c417b808d0d6e306404781150b2a21dc2d7802f0b6202440098491026202ac41183a70492213c3b288830cda05b2048c08b02ea04a4040808d1832023c08a85af005e16c40bc88770b2a1adc0438c6f0a621e340b58091091a208c42081668123022c094808f022a05d4040808d0c2e30642d7802f0b6205e443b8595010e31bc17b85310f1a192c4c18091015619bc32e888306ce00e438780a912e2158430686d1130d02ae0ba817910ee05ac4c68c770926044a048c175130205e443b85310f1a00440798956811f02040468c190252022c637817910da023c0098927012216442c7854f12520f640cb892c8123022c094817511de05e44368c6f0102023460c85af005e0e242d986b7010e0bdc298878d02d6024405588411086208c23f848d092624a4499866f0cd6244a055c53102cd02460bc886d0252022c637808f0026249c008890504a218b4499408f82ea04a4040808d183216bc017808b11de16cc0bc886d0d6e021c63782f70a621e34325816b011e024449980ab074e0924485866f0cda24a4401816c815705ac637817910da05d447785b3012224cc1c48133091a03d43af8928812309442498132811f04a4040808d1832022c2c8858f0a9a153c4948c6d08820f7461e408d82f2022c09480ab022a21b46378081078217e404885930b22163c2a5816d125224b43b88661011a004407b8904811b0204094808b0122164c0b680ab022a05e4436808d1266192c0ba808f00aa0164495822f04d103de494817910da004c49383d90bde0f7c3578c30811f05e4436849304a2023c2948833127102460bc808b025202ac08a886d011a24cc2d9808718de14c43c680810c9605ac3ae408d811604a405581150b66021c63785310f1a02042f8817502d60ee40a580f7120a054c2f3882303121ee442780f912160244494866b02aa02340b640f9829605e44368c6f05ee14c432583c7078219b40b6881f123a061c15e80a7026a03e2048c17910da092401e8091026b004c09a41558296192c337866b12261d8c0b64153811604a4055811501ee24140bc886d092204d6316892681ef0204094808b022a052c0bc886d0b66021c63782f70a621e342f8817502d60ee409a848d125219ac0b680f7011b1c94393808c81ef04540bc886d02d631bc2d9814b026a1234494866b02da19bc4898011049a192c07a87630286212c1b480f68297164c2c8816d0cd624a209ac011049a04ce09a85e70312023a07ac17910da192c0b585dd091a24a4337866b122605b423f88510ec502ae0438129011631bc17b8531010217fc0bc81750bf221dc47785950156255c00880f5005e052c099848d0926260c4c6866f0cd6220c3a5836700722c7c2b0870f08a620044c340f582ea02ac4ab817910ee021c0458129010217c41dc80f5091a124c4c1898d0f0a1e0c32e866b028d03d6637817502f221dc008824d11de165417b85310f1a192c0b583c10bf20e1c42885e70aaa1e7c0b687710e6a394a055c17502f221dc094808101ea31dc12488830cde260c24680ab029503d6045817511de16540bc8877010e04a463782f70a621e34040864b02d603d401785b1026203cc4c0414b8252022c0ba802f026616c44778595010e31bc298878d0102192c2ff85f1078e05ac1e085f9077205dc411884f0f3e05b43b8863d18421d4435886af0dba05c406282e30a3e233a099c3c10bf21c943b88c4281e705d40bc887702d618b4079413180261244089c3870bcd03d6055808081e71d744c640ab8be20ee41d54087811604a4040864b02f205d40b58177015604542ca811710ee22d44c780870c5e18ac4c082f5131a31dc297878f127220cc4a6882305d216c419386d2810f022c09480ab022a05d408b898f02ee22d40bc88770b2a020432583c702d60ee44ab82f3049a004407a86b7183216bc043802f02da1e24621836b0eca2ba4425885106d2397c23f87c3070a261c36986d912e202a414880f304ce031400282e081eb04a404580ab022e05dc0ba8115116a05e443b8011049a) (q (ReplayFast.packedGroup 6 0x20ce31f869e90631ab4716482f837e022a415c55b1ba520a66a283e11ba11ed61ee84210f6a12ba412c20f0525208e1518194903f098405147d18ece1f4240ec8bd13911f4637586e506f21f4240dc2270a59204619086da90131a8c7294807883e20162a48bd29007190c4a248018b0a00ba3ffc64116350fce05380c5001e03bc1f947fb883a00bc22281f88d771aec25847e985821fa23fbc42908151fd619082708fcb0a0c09947dd8ea61a02174c3b90bf20f041a882e88fb7155c40a47d98ab2363a3e9c28b04d51f4629e84fc8f9b17243c143a7874e09ba3e5c28303051f1e0a080d48f8b156c3e1c3230243050409046738ce61c023e0c28303091efe38b85510c6e098c52444c5898a130c3f447bd8d2607323ddc1fb13e11ee61a8802e8f6f1a843d847b58a9204d23d8c7170dd11ea60fe82928f4f07f40ca47a58d421c5c380479f8c8a07723c9c55d08151e4638b81950dd203e4372478f83362fac19f81d68f130bbc0fc856d08311dee3218e368ecb19144a24761872e0b823afca3503fa2e7a3aec1fb055e06523a7c7530e9d1d663218e0c8e9f0a0c375473588d61bb2396c463084230a2394c60f1b991c9e3078dd48e2b18546ad46858c2a1a12388c28b1abd1c3e18582708e1b0db415b46ff856e063237dc5ed08ad115618f81cc889f113c22a46f7851e134c6fe46f583c60722377c60f19811bb611387c88dbb18446d846db844e073209ec13d0f8a204236bc60f0c22377236ac5810c451b4e15f89b28da30edc10a46cf83be26c22cec581083905ce2ce81728d9b078c72446bb8242033413846b9816a032c256469b86463692345c6111b9d1a163088d5e8cf718446d046738e0a0e5c46f4671886219b60f689a28cd7134c1ee4669851609ba333c5eb02d1198e0f281ca8cbb07840c2462b83da0612314c2410fd9189e21883dc8c0307b476e438987120f722fec28b074517be2108a788bcf160420f45e5850e060a2f0c287144901ee03d8060837706ec153818c8bbf1d5454f45dd8642072a2edc3bf0b15176614580b48baf1d5451440b7816e12ba2d9c4210b6517561a381da8b7b131c1f045b7899612ba2d9c1df0b6301ec02745af898e132468445ad8752106a2cdc53309f916562f485f30a39164e0fb81da88ab11540fc459189f61e8a2c7c5f50b4e0d5a2c6c6090c0e0ce4140839303b9162e0258a0300a1157e1b98214875711241d5887c8aab0c0c29c8e328aa70db4775454f86e612341df83730146012a2a6c5330a0914c620e841b0b82161a297c2d7033d14ae25084568a531d543984527872600aa292c2890309147e18f81ca8a07109c19a450199ce131c67144d7863e308a25bc5fb0927115c1ab449183be0612247c39b0e05123602884a1009512161c5819a85df10f417744838e760dc43b8447f883e307c3c8446f8bd217ac282446d8bea17ec2824469943225bc06488c6886b17140b1443387ea25d406388ca87eb033406588b2879f12ec1e784be832f00140cb43f3821223221f8c39902d10f5e0bb80ba87a3095c05143cf8b42141212cc25904710f361368cda8787014412e804c877704942c443af842208240cd43ab8b8220ec24d847c875310841ee43a783be0c2c40743a3863e09ba1d0c6090e0a1c0c29c85c90a390e7e1ee860707131084545841c870f0de427d438585ae09f21c1c70114de1c121bfc34710590df629f80ba86f316842d3841c86d315642064367868e158a1afc57b028e0eec20f43358ab2102a193c34504fd0c7628185f30a010c6e0ef8050862b0c8461142ff863e37e217bc507057e1c2c38242f58e561b1a07ac20101e90bbe22381f885d3161c0174291851209ae191826e84d317ac2c3425187de0f620b9c1730c01091612c84b684871674219422f8c3e1e4a04fcacf013d07ce1c689e283e30dac13540f3892a03ca0e3c6a514d500ce1b78032834f0bec59941a588822f320cbc00b078506262cf8b7282ff18fc61241718c3e2fd20b6c61d0905059e1fd8bda82c307fc41c41558d560cf20a9c253091d052e30a87f6828f190c1e7410d82ee043209ac6470839022e30d808a810f0e4404341338c362d12098c39d02c104a630c83cc823316ac2fe41178c8e077208ac62107d1044e3538a9281f30ddc07bc5a90ee503d6322833481e717d42fd849707d20f9c30e84fe81570cb45f540a98b1a17a42c540918d5a0b6413e408f8d4e1ba2046c5a50ee1022e1078190810f1d04040c5c30f0500ce3a281d3069d00be2f88175077202040948033005e021c3c187850c7a051a043c175025200cc017808b011a046408b80810122023c2a985d90baa021c0bb88a705ee05e4434878d0c9605ac2d7863d0e6a19c430688f30ce6220c029803d161e10d4407880916060c6c05440918e4a16ba047c175025200cc01780870116023408b81770232229c298817910d21e34040864b0be205ac1dc8091073e03d404789010ec6213c411848d0926121c47988fd11ea19743428782811f0204043878d0252022c0468117023205d40bb88a70a6202441cf8033005e03d407987db06360e8c0bc88690c9605ac047881d0dda02ac47980f7110619b449c88fc81ef00f40f840ab8c9605d433580ab11f903d60ba83c10bf2164c2c8858f120223cc47b86610ce21eec3b840ab82f2) (ReplayFast.packedGroup 6 0x199433a874292b31524185802e8e87183420189590be205d41e085f90772258c3a186af069e0eea3a1c5f102ea17e42c285830e8604924b1c17507820ee40178127069925662f88175078217e41dc86b10d66160c4abc02f129f049c1a9494d88ea01e24a5c1b51671251e07f84f10179250e27784f503f125061c88352927f14fc084493d8b4e13fa49cc1ab052a24e40c9493b8c2618da3d9c6150f6524e6304827c926f0a8c30f808e926b10a41ee48eb8d660e3c475425d8c2a06e412e47b39d761fe40ca455385ae154c41c4775939e23f429985c70a4115a63b787750ad216a447e44e38ede29dc27187728f0b1e143d985c9139d24ce29c853f0975042e29f810a870b1ab41c249318c2a3c12198c3310ef120ae4978d3d1056372a497c8171bb6157469f48178ab2155c6a345658fe2205c2b2492b8c2218da494c38b05c9249e31081909247000c0b449218c1e18da48fc1fd03ad246e0fa8915836e064212ec25d0321244e139812a89c7138c1cd448585f212122eac4cb1bf9149e17c85d50a4e38a23a4c7670c7a30643a485c30b421612488c2cd052e09f2485c61109d60e6c35284bb0f6e16fc45a8520920f1a9c13f49058d66286c15f827d08d30a0c05a4433886611a2480c1b1033d042e05c810a91ff191c19c822d03b91f663ec8d951a6615746c647d98fb2156c2ab8d308fb31f6469a48fd8d6612f2463c379118d23ee32089ee91f3191c0ec48f78546187c0c740918d12145c16c80910006043c07548f18d5a0b5c38442698b4209a427f48ef8ac61de447785870b4630a2477c5630ef202a2476c12511d70e5414048e983f60a6c0ed8607032923460d488d091cb1acc13e48d183ea2344303819091bf0d140eb48d183ea08a40ec422f8d4e0a8c13e822f04fd233e35284bb0c3a22721cdc6a50979096638b86a1001206740cc87030a360e6c12c48cb835e3aea0a9c1af08be054c0cf48c9809a126c0358356816b03bc05a48c78a6611fa45ec5a10a6616fc0fc489d913a0faa45ac9f50dd122ce1c7834e914f155c39748a3869e0e3c09348a1911a10fc15c841e913b0fb444684bc91370fac1f4853313a9224e22183e89123156c09040898c220222443c1bf1679220e190826e90f7131c1c44877856226d23e8c6170fa121ce039812c8437182410d4245894609121afc64306bd027e30a809e83e31e2c0f848558c22215241dc611107520e635583848bab19142ea41a58c7e06921bec37d018120d62608835086e03046854835898203042d74829886e35123d8c30305691df60328549061622c235dc54902591a162c0812a8ce707fc149454b8a920482280c3171abd13162518a988957128c29a840084f70c2c13d8184873f184472c42258012336206ac39f01aa368c18f82251ba2156435d4225844a0e7c06a8da3063e1aec2ad83171bcd08961cf80d51b4608946f1831f05fe3584137823f835e08fa1cfc22501aa03141cf8de30c2239646f380090ab60c8c41a439f81aa044426388290707131c3da43178c862912186c6150ebd08966c480d5861a089435480d50e2e184445283e10a0e13043828a590f610c3611280d50ab21aec1f0831f098e140c6d086d712c9093610f879e844b03542ac85bd061a08941f084c1049a369418f86ba849b1844126422581aa15642de830d0c220314112430d9bca0c8c35d424d864619ca112c7170d4212a421b8641044a13043d8883b06ea1dcc2f48595070508965438b051bc1035611280d50d52093430a868b050a3562126c22501aa09346ac896512f2366a17bc9651b35093611280d5018a12a417b8d9b05fe373c26b824d1b990bde4b28224850b131c14486c5095a0bdc13640d58c86291406a424d8e2e1844354876710762154141826d057e1c0c382877d0a66147206ac4a915da20e41cf84c70dae1a1406a867b0d9a140206ac4c70c861aa40048ce7028209342a484ab1c56307c06a847d057e1df42e38708849b131c673814118a2313432184b10a96142c1858317061a1e7c0ed821f03be017c3e481850302121c12682850989215e0048cd2907320e43f4c64307110d860df8eba847f0a0c75d422586c208fc6e986111bca131c112885686c308fc308861506c20c8c2ad80090a961d862638b0486c335341488d86847f08fc26084c9098e0d846e98d0d1bca1a840a787b11c5a18fc1588da51bc2135c6b14361847e131c260832306c2373c339c6a10f621226141826e86c3099c088848906c2141c3b0814d0646156c2638009024233643398ce68ec30c8c2ad84c71c5a0024350854b8242339a280c0090a01122626080c504ce0d8428388390d421c5c3d887050e020be43b043618ab612c211fc4ad047e2c146e9423f960a08963da850b0a12317462d8da5063e12bc1ee83db0a96122428f81cd04e209bc1b0823f044a1fa2436c005194921665828d8a90af256c6f248558d422e32429c7671ce92146322875e8fa3190c35187d08b3b190c2ce45e78c86179a427c5330e0921360c9819503562bf2425c84b1b3e191c6e6484b8c8218fc6cd4845893e098a421c63704c7098c34f4841835e064a41ec63f086d19ce35087170e0a1c0433982db0f0607342e1869514a520ee35087170dc51d3e3a7826e9073131c6c3474f8e9e1cc241acd23024233a21d5c3ab0c45))) (q (ReplayFast.packedGroup 6 0xf041dc834f02ea04943ee8c1490df0a0c1d147dd93560f041dc834f005e15241e383cb0fba26b43a1c74304dd1ef601785490f7a1cca406c3210ea7134c1458a1c8bc721bc1e083b9069e05d409283c107720d3c0bc85e3101a1d4c0268b028ea726b43a98af7132a2e4a460c04d16111d4e0bc8753009a2c7a3a9c02f0a9205e401681df00a609bc3988b1d05061d4c42a480d9826265458345e387820ee41a7802f0a92178c6138bf3171e0c947048b59005a05c40f08bba8bc700bc2a489ab078e0f041e583b90bc61f766078b8b06460484597800917ad178e477802f0a9226b43ee8b93175e178c3a987308bc700dc35283c10796203410982190c3e178a406c95d174a185c31f86808fbb26b4477802f0a9226cc4068c3d13722304398863f0fb926e60ef802c901b23bc4d689b3006e0f041e589b90c7e20346058212901b26b4017854902f21a043a987311382078440649c198162f424dcc02f0a9200dc1e083cb0432257428f81e1178e38241498b62936700dc1e083cb0c2e187c10c88c112ba2f1c0f0851e92bb10c40f289cc918326ac0ba817718660794138895d018e23024d7c1e50a3d26b618f8321175d220644084ae935726045bb49a983c207224d3c617107d26564ca8b9a9047187c41149a58d4e20fa47dc1790c0617e470c845911f526863078680933b05dc573498382ea260c093490f807a243a4cbc54912ed26560748b9e932705d4092498f8afa25da4c6c57b08821d1a4c5c3ef0f4126264c08b93166a04845ba49878d620d1c1404985868e3baa48bc4c10f2d1fae23583688fc305e40ba87e10fd6016c4e08039122d016e02b805b132d260e2be858110dd25be2dd896e9303002c5ef497d896603aa4bdc3bb00a525de0ba812692c705dc27480bc911711043cd488589ce221233ac30b0a510ba6174896515da19d2387c4b10a921c3c01748858c3a0faa440c549024d16462ff85f90b2121be5da82e98be20ba2435c4290cd520d66338b5f0cd630ba3f0c17902ea1f8441a886b007e21d402e888090d705e40ba886b00ba21a241ac175007a016401d88e68fc31f8401d888a8fc305e4442803f10dd1f462f881750bf2252a1ddc7e118ae1f4400281790782180c1e583b912ee08e430a81af11ea14bc4b183bb106a394c10c869f009a18cc5e486f9124a12ea4bbc0090fc125d6354886692c71aac354896292e3306c5af828b18cd252e2c1812692332b640778b5e91eb06bc0cf480190023102445c1751232015c47a47e18fa225c410785f10c0611d41d68c411296200459583cb077208d40bc87e11232222c01d8afe92e30f041e5821912df05e402684210be2180c23a83ad129631024b5c6af10cd23be2f883c10bf20ee447749638be20f042fc83b9069e160c01746758be20f042fc83b90ce924260ba83c1077223743d648ef86a6162401748678c7a2be241ac7d107820f2c41a8af90c1a08643108908906b17c40ba85f912c6264c2c243bb8be205d41e085f907720d3c1dd802e8fc30f1c1e083cb0772089c5eb464d82f205d43f0864c900311ac59c47fb968e134c59147d18fa20f2c1e08b9b04251f4607483cb07820854109845318551bce2f881750bf2049c092834b0b0519d61a6880089fb0f1c1e083cb077213f2128c12f023503a612881df084203a41f9c17902ee0f641f78b13006903a61e986030bf203a45088bb3000a09460ef80e907a6180c2fc8a1107e60f041e5821d0cea19bc2108bbf0302068412886348ccb130424480c287e71bcc332840f01d20f4c30185f914221084101867715a6077c1f981110c8e2efc5d1880707ba0614141883487e72e5c301854907962f7c005869f07e6045c1858b3902422dda1f9c60307a617fc20081df0be2073c0cc8bbf030a0a0c31a88ef07ae18441f9474385060f5a379c0e907a6180c2fc8b2108ad199607486770cc90fce2ff85f907a614141e383c1056a2f7c5df8c4f16ba002c37e84d307e62dda33bc00917bd19960a48e2a89fb2d044d18aa284eb2c0c5838af315ee0c7c090417185620f5a00bc01710cd03a607485f90c060f4c22c83c10796086433286750cee19bc13a8171042617fc20083d30bf2180c22c85ff078e2be431887230d5a1aac354874282e30f2c1e0821304320f4c0b8819305621bca0b8c5ff0bf2061c1eb8c0b09fa1f440b887438bfe17c40ba83c10c0617e41dc834f0ff6161e09285868de7086c57c427581d210841e583c1042609440bc8177037e00d2074c74304ea0f4c10789090de610842ff8175078217e41dc896b12de25c420f802f129e1abc46e834d11fa273c282861f054609f472e80e90ee9253e017817507820ee44a7497187a6083c48481df07820ee42be857b06a625c43598563031618324b8c3d3121215ec2be83c707820f2c1dc8bd712e2147c2ee8bae92e32e3c0168c2692df10843a1820f07a62424379827512d605dc3eb83d7017a258c0c584b50c1925ae1e9895717ce26f41e383c107960ee45a849578bfe17e40bb83d7017a0ac427d4275801209d41e583b9047109d63a183d3041e2424379861504e91bce0ba83c10772104c321895684eb180c1e985ff0e86001420083c7077206bc0a5860d0326067c00586f304ea0b8a3a1c74307820f2c10a844918811d0e1e986030bf2100c22b84590406) (q (ReplayFast.packedGroup 6 0x2ea421b8bac828b05d445f40c382ea2c9c59188bf167e0eec0618b2e807305e40bb88c30072218a061c66b168e102c3418549168600bc0f280438616072a009c0590a96010c33b8013028a10a406181ef164619ac3b28b4683df10a44d581750282020c4798697025e07fc5b1850316c205c63578a7c828b26ac5af8b3f025e046e0a0811b12b20472061c0c316522c8c59f8def07ba04bc5a187fb008e077c34140c3935605d40a0808311e6268c0978acb07e62d3a009c54b002610a40a1401380b2152c02180130cee26ac2ff85f902ee319c59f814101061a5c0a1843118ca07fc5e1818505060a240618c1b06ce13ea0a1c99d07b903c64718034810705e40ba808311e600e443c408382f205d401f803d10d1004e33b89ab00262cfc0a080830d060a4c34b8c6503da2f0a041c03702e2077c35189ab02220f041e58177043a2f0c0c28283018613ac630874901aa0d1c60d40138cee00dc214801303be020c0b8897f0cee26ac08885f10bf21614017830b068e03c406a855902422cc2078cbc509fa0fcc56d401388521a8c0bb868305260f741ec84c101860a0c0098bc70a0629f45e2401387de26ac0bc817502ee06140c181ed03422d0c01a814115ba22dc00988788087152c02c817507761e8c3418043052603c46008c05176e10a40f68651081503c6149817501e210a43fb85490ab2194437381e1178903c60bb8c651786189c5a9865c80870eec02180f116be3194097843103ca2432078c11102ea0f041dc84290fee1524328802f03c207941a68823178d010e1dd89ab02ea05ac0bb8abb18022d546028429025e189c48688f3008622b426684cf081209240f781450286121c07847a38776152c2ff85f90f46141443385ff0bf214140bc8b5f18ce20d409784d3121e21c2433c11107820ee421487f70a921564017834d11fa2d843358c708f471e8c2a580590bfe17e426084fb0c4e1abc43383dd0852300463381e105fe212460d486787ba10a45e1886718c9214e3578e528d07185c42940598d0601642a5c995161505260bc897b160501d64ca8af680b317c42fc807502921624341805910ea2e745d784290816155c2a58ba090eb01d40a480590d0605d42f885f90b1226ac0bb887511aa152c3c98c790ab222aa46ac075188122ae25889990192235a43ac429188120364d5880d18c21f4463c480d93560484448855918d91f462ae8120829301640a480750fa21fcc60086830852152c2a4814900ea01643f98c010fee1a0a2a5ca7911f901d60a4805900ea1fcc5fd40758cee01d209bcc29075901d60a48075171617c409b8c2880eb052403a89ab07820ee44068353165e152c017480d935601d409a85490f6b048459c4683829201d402c8bf70fe62e6c5848683026a15243f987b48d072e4c61e85f102f205d42fc8c2f0b1215740178989081a102c08f8463007e01e40e786828f6b1ef44c4469782f205d44af88e7007621d20a4c14900ea1ef436d8b348b0f141c47841498b0e052462081c3115623ba0a4c075039a087c33b8587006e070c03a85f107820f2c1dc81490f6a106c31f878304322d0c0f2843113b21a5c4ee47b595921f822f1cc45131e2e5a2c3c0750bc62eac0bc85868ee32bbc3eb8afa8bc701d436d45879592014a03ac05906160d442b18283005e17c40ba83c10bf20f2c092858900ea0a945cd87d70ee2161c10985e3101a1ed45cb480d960606140f68c050c7e26823dac3250cba2c7a2f1cbb717a20c945c2458780b21f5c2f885f9005e05d41a881250b12158c141880f03be161c2f14743830a2ef22f1c1851765161e2f885f9005e05d41a881250bc6162203ac5f10bf20c2c017817500b20d44092858907960ee42c38c29022e01d42f1c117033a3baa2c3c179009a0c2c02c8175024a161c5cb830b06a23bac16b802f0ac60a0c2a489ab0bc60c945b58b1f025e04740048b4a8bc70f1c1e083cb07722d5c2f18b02823b050408e45e3930217fc2f885210f2e13046fe458797aa2e241928bee86a300bc2f881750bf2161a02cc17506a22e9c61585e306a220343da898f18361d0c4d58c1b17ca002459f826f18d625c43ff8b9b18ca2c3c0028431123201623dac5e306a230ac4bb854911aa23ec3da8bd316b11ed6379817715ce1ed247dc6f311f619960bb8665095d23ee5e98b690c8e0e0c21b8b6491ab178c1a886f307af3074323826f18ea0a0c46a83d716c12356145828718e2293c5e2480d86a224742018c2b101a109c2f18b9b078e0f042fc83cb07722c1c58a8b1d0ffe1dc458c88fb1bf239a202cc17702f2218c0ba88b7001217c4301805908f6235248ec351185622ae214880d932e102a326c5f10bf212a42ab85830c991f7659a87bd80122f62041c3c10796020a1a8c3b907820d442f185f10bf200bc2c487539852052633b81488bc717fc1e383c10bf20f2c1dc834f0bc630543ee82b70a0a2ed440689b30ea6303c5c58b5718120c8c4dc475382ee26b43a98ba916ca04bc49688ab015a24723a9c9ad0f7a1d4c5a647bd8f7a2dac4dcc12f09a624b24d9cc3717ee2e4c5ad828b135a04bc48e480d901a2e6c584480d976a178c2ff85f90fba14141e083c7056e30541dc834f13662e6c4068b18936705e45a68aef16d62d544dc805292bb260413a8aea901b2c7c4068b028fbb) (ReplayFast.packedGroup 6 0x51e00986ad0c8628aa08dc0b1018e17c42fc8585005e26042ff85f102362f940a1c51d0285046e2f8860308ea00bc1a383ad0235050e356801311e21cfc515411b935600bc18585590f6902c606386ad002617c41e086030772046c0a1835106160d4c70a8e2d03aa02c423d8147101a2d0459f8149866a28e41f04147975e2e845ce864d164d050e08d83c10772050c0178353018e00bc00988fd09ce2f7c0098963078e0f0416b88391c2a0af40ea88f48287031c08d86ad0be20f042fc83b90b122f7c16b8e2d1ded04de220863f0cf1046e3098012818f004c30980c717bd03a62058c40818f17c41e085f907720ba435580e91c5a259406340e980260ba4355860d02f20f041e583b9069a00bc07485bb0c7e104c20a8219026e08e458587e1164e2cbc5a189af166103a61dd8b9f00260ba41e083b9069a00bc355860d11de18f43018c110e7a0eec4b185f1078e0fb45398847056e1c240ca84750c060f041dc834d005e30441dd8549001206744ae87e1164e2ca45978b4309ae2cc2063c5890f71030e00989630de502c62f8817902ea180c4a6405b8df21b8a02cc9ab078e05d41e083cb07722f945c48bd708d605041138968807b0a2c2194013802630ac0748b9f007a030c0098bb10d5a315a01ec059002600f406180c7081e30ac210817700b602c440383dd15ce2d62058c0b10186031c2a485f90c06004c2308c2b08422f4c5b48b1b17720f7202dc175007a016c092830b1306263c1eb40c792ee016a061c03d0026190c3238413129d02c60ba805b024a0c2c09385490cc901d630b89a480b7004c61580e90c0617e402d8b9f08c1017e07780b080b7315c01e863f0c1e3854009844917621aac1744059932a30aa01ec013185617e4301899508b1004e0bc8013118226ac0098059007a16745c9805f166a050402d83c107960ee401b80750a9200bc09a830b04260d343eb825116b501d600980751826004c02f8b3500b200f42ce8b931356262418f8bf71852118c02b40758026017c59a8059007a16745c9805b03be01d44c4812f06162d6c3eb87790f822ef202fc0130f79016e0098059007a16745c989ab018605043ee403f807600fc42f403d8026016c3ee403982f205dc01c88a9007a216a02dc01300be2e4c02d80591356050406183bb068e00bc4d5801300be2e4c0a080c30776077c02d80590be217e42c2836705062e6c5848075025e2d6c3eb87428187004c0bc805301062c2202fc05900b605d476f405b80b2017c1dd81450026017c1dd8677166a26ac2f8817902ea180c5c98141018621e4063802f039e259c23b805a818f004c33b8b35018630bc2a4846b080d030e4d580130cee2cd45c98141185e2e6c5848075007611ac0304075823626aa02fc01317362c24609817902ea0f041dc808300be2fdc03a80c317260d3418f880b1111030e0098c2f17362c2403a808300be2fdc60980591356030c61b8683186610ac01c80c701921c3c4848c308187004c60980590bfe17e40bb86b7018602ec5ad850505162072061c6b7078e0f0415b85910afe010c01740758026020c02f8bf700b20f1c1e081e103ca2ef4619861b0d06065415b896b0b21017e0098059135619dc4108b3502822e4a009c05913560f041e583b90026167402f803700ea030c0a181410106084c10c814702920d340178549023a04bc4ab89ab16b203545b04149802601d406183cb0782017c01b89ab0286050404182130432186c3bd8058828f186c3ac805882870164009814700ea0164009859d1716030c02f86431356106c20e84630a92050c1138e4900c601940ef803d019200e20a1c3b907820f1c1e584b11541030e02c80130b3a2e5c02c8013028e2e0400989ab01aa0164321841d028e26042ff85f10a3a315c60a8bdf0d5223c416b878680eb1d4c009405f80b2004c2ce89ab132a2bdc02f8135185219dc2a4846300ae2baa02fcbab0b3a26041e383c107960ee43a385490af6017c13a8aa317a61dc202fcaf7160626ac0a08ab7080626041e383c107960ee42a4857b00ea09d408e812115461ac418583110ef20a0414182bf144a060c0c287c7019e0bcc0e285090a16158402f817307b901d657b8b03135605044c0854904ea0484358830b0ef20a0414182bf0306061406781c50022017a02bc1210f920c2c12640138026015c03a8059028a030c02b83c702f205d41e083cb07720eec0298aef02862a8c5be8880828701640ba88dc8187015c02c8145077605240bc805300b20f1c0ba83c107960ee446e81250b220c2c14986831cd2308c58a405780b205d40b580c300262e74214814300ad05ae02b81430776015c009805902ea10a42188b9d18ca1a0c46e859080af004c02c8725135617fc0b585f900ae10a4218842d085e2b045ce8b5f18ca05141dd80830d0614146338adf09a631842568bd30b7214242b2414582ea030e46e86f280af19dc02b408381061a5a01cc177007222b202bc01300b2030c02b8b4d028a2d7c1dd83f316a9015e02c8013018619ac0f783bb043a015c3418c0907e620d202bc3bb0492300463281e50392011402b869684930eec1248c0507e7102420584630a921f84017821f12a5092654389bf09822b7c622421d87762e2c5ce8ba908121a0c2318ba50fc207944d841ef80b2004c3358645028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26423fcce4f03211fce21381b48fc30e2c1ca81248fbb0fd41cc81248faf0a8446547c783560b3c0cf47bd80a605e40dc81908f730b8c1d982b685930b2449c47b580fa01823b8c6b10ee10b2e165829704f101fe320807e84970db412547b38b82125402d47a38a821c8a2d4c7170d421edc2d486e482370e2c0ca819305f6046a3c7c53d109d1e2632180848aeb190c0cd83df0aea10723c3c4530f391dc61a3870f84fe1c3c14047658c4206540c88283034202d400f84c113151d4e35584bd0976159c287805a849313a470f860b0c12107412483ea8e9315f421c843f09b6016c3a3c1270e8b172c2e78bf084930f7c25e84b90c160922079c62310fa1704224888b0c3203cc50a853b118a016a3a1c46b08521022387c2f9022e203c505802a85a70b4c19c82788df31eec0c9819504b6014a379c2cf05b605e200cc07d00311bae093845902551afe06080050be11a5e072812c8c07076c0ec833f0666180a341c3bf078a0ad233bc4210b3919962c089e88ca3356c1448dd68bc718242be85e3097d193604b804c8c0708a402945ff889a01422fcc56b14e917c62aa80bc8bc71824303857d0bb30ae425e45b98a7202f22c8c57b0979161625d856701590d464e782b911f902461a880e70121159613f8be9005515863588ee3049e0c9a2a5c2571579149e06c81688a0b129401280a289fb038c4e144ed860e0702267c00708b5133627083ed09c212b630484bc890f14d402d44858716046a240c37100a511fe35284eb097511ee1fd8e7888ef37241908d9888c3181c4f9445b861215147194459871e05a2014c0291c69113e06b81308867169c24e805a807b128401e421784be19bc10c821708b60dcc75e442d8a8a0c2439144138826103c6cf81ed1969104e6ae8caf03ca354a207c1e303c23302203c6ab0a2612fa1fac36d071a014a1f9c26f095e1afc39843d78c0a18640bf808311150f5626d805a8797382c1268be2878f110c06343c189b6150c499860907d50946273825087770efc1d9823b03ad0ec66808d0519de33ec06a8cf0835b0aec1f54139835a04e20a8c3b102a204e21dcc3bf078a0ada1d7c303020d0eb6274822e86bf15fc52843518122145c01f8123139d0d362ab87f6862317142e589ce85e719143c142ef868a0a02174c33302490b7e0fb822903ad0b1e1fb83e88187184c1f4844d018508be16384ba8027004c11742c780262272162c01311350aee00989428573004c4634275802611fa128c013119d093e0098526849b004c45e424b80261212124c0131141090e00987b2846b004c426421d8026113a109c0130f1107e6009878e83e7004c1af41ef80260bba0eac013075d066e00984ec8157004c055417980262bf20bbc01314d905d60098b0082c3004c0b0417380262faa0b5c0131119051e0098a66828b004c41b411b80261fe2074c01313f9033600981f28197004c4f340c9802627fa063c01313f500ae009802a8187004c16f40b380260b1a058c013057502b600982b8814b004c12740838026092a02dc01303f1014e009819a807f0b64763403d8092029201dc9270c2a04543378634807318740a7402f8c7a3972009c0130a92016a009c02f002605e40ba803f007a30543f98bfb007216ec5858125061612bc0e584c103c207945df8c4908820f5201cc0b1188226ac01f850b0a12020c55f802f022205e40bb80e907761034210805309022c2c01c82430076217a01fc0b10106141c0178111002605e40bb8c450bc6258c6208b5d0816108401e8c150fe61e5c1dd84c100a602cc01f8b0a807b004c05880c901862d7428380c7007a31142658c4f0c3a02b4041802f0be217e40bb80cb050602bc14388af177e160c0ca81450775032e017826f0616264a01ecb5d04ce004c4d58981078e05d41e083b902ee12ec0e386ab189e0adc171803c819302c40618b5d0106141c00985d9095e313c0e38c44818f030c5ae8083002613042ec84af189e139c62240c3802605dc4b18c450e9a02f2056c02f022205dc2f184af098202f426080b1135600bc08885e318ae099c0418013078e05d41e0817716ba132c627861d015a09b406683f511760acc0a7841307a902b601781110bc6315c2658c4f0d42004c30e84c1010605dc14180af050e1bac4578bbf0b02065408c83d4810702c40178111135605dc06580830fe6305406185e304da0a0c25784c1015a0b12061c0b11356020c01787f3182a032c62080c316ba281c6278e27002618741f68a73098212bc6224083802605e44b780b117f626ac064802f0222004c1e083cb1616031c2f180830432084c220874d07a9020e017898f002605d40418441189207940e58961061616041a840c7935602c406483bb1882389c04140b1816200bc4c784b1188902c633b8c411002103202dc977005d01661418e6a805f315c06380b1005e004c4b183c70782051c02c805b02d60af202dc6070d5a071c27384bd0e8a1ce402d8eea80b317c406380b1005e046c301814708ea191441c805882d700bc0638147016217c408d860308ea19141dd845f00b1051e063801302871ab4515405982f205d41e583b9046a01e402c8b2a823715ec47e874700260f8c3bd402f972e02c406389810bfe17c42fc811b028e1614017814317cd051e06381470161046e06380b10236) (ReplayFast.packedGroup 6 0x187c3af43fd854e277a1fcc3fd07f1207624a881c8b3712cc2cd4981850e220a4bdc5c30e11121e2df848692330edc1df834e909b0db41a7475383c2072a15cc6ab097a0ae470e467d9266042224cc07d00810ca60ff8328892f1aac3a9857109790dc65f6848a81ef0dc407b437789321812056c61d09ce071c05683e4826f186431f813702fe0ddc33e43e787ce0dd402684a5093621341f443e789b613844e7827517c602b44b6423187ce0fb424b823088e311c448c437786ee023241bc4e9106e0fb229ac53b0a6a1e5a4bbc5e90bd613fa4b8c28b110513362b384cc92df30a4041813492db181c1f449698c422cb2423c4e9108d0f562d383d492cf1acc38743d189420f421bac4db0889046608c877306ea39aa34dc9671b2e1a6c69b496792ce24dc1928db492cf34e41908d4684330ee41b9821892c7182c20f493d89d212e2386ce6b13c21c3249bc323063e3692440c25f0c7114ce29988809253096c4b64917815a224a483c05b06f21d4a478c05b0c2623c2256c4e1095a23c627089c487f30fe402d45758c3a15d244dc43f1135233e22583f90f35227e09885948fe31aac1d6478d8d5a21223c5c28106da09f2222c571119d10ee222843b00b506a60d481ab00a508d60d481ab0c3e08d43b4c2af00a5066e220873702fe0fb4462819b09fd1d8e3e084848e3f109c32d46e58d4e0a8c49b811304fe121438f89288bbb34842638d1c8b0b0a9448344758d461da437243f587d624f41f4432d8322077c2ee42318c12181c19684750462161425e432d8c12227a118c3790a76016a115c22b046200ac1fa81da845308a419680528e2714f43cb46c18a0e245a2e8c08711e101fe196807f00a515a635583a5810212fa198c56906ea0cc21b2c29d18710bc63c584230ba21fc474a8ef106ca1c4c1d282f10ec61b1a1b2c6c50d820d943b1478b8f161e34360496186161c3a4afc4c90711257622480508acb1824303858d0ac9209e3048a7c8a7314e44134481871a12024acc30107e9028610083ba809301240504957860600aa4aac02105fa38ca3e3c60b0c0e002c0d9871b0e0a172431b851d8a6a1472122c1b30c0e1c6c319860b08be1f1c122814a929f00f403c494d8c120bf4181827c9287187c51b49399c4e0132496c6150c1e357248ec3391222014a48cc47300b503460a080ef01a1243e1138454921b355c30d8dc2921315642db48fb83c63b7213dc27b1bf123ce114858a8d731ae413643af941e1e0a087c621021e0ebc1538e3507d5211631b88450c61210e4218630897712ec06048cf8ace016a1cbc427150e0f6426083ef119d020638b87a50e0a0e5c04048ef8cfe06f40dc805291db094c12b804a8f3f1e7c07a817291d309fc08d8e1291cf185417dc2a110162cf470982fb0329235e38b86110a3618dc2518400916b13a473c47dd876e1f7240cc4f111691bf635b86fc8f7f15fc40c47b985f21ee21b5c6110f7d0ca61948e6a82730dac09c48d5867623b2316c6210c59005e00b87b291a715f41244527872a149a2d4c6110b5116463578590826f186409b48678c82295a3dbc32d11d1121630887b685f70bec24247b38b461eca219c53b0865120e2d284828ed71c5c35086110dc60dd43db425984b2067a2e4c7050b921c0a33fc2af0ed62152316c12908a6083c04581330c5a39b41944551845201fa018c4a50062207a194c927142a04543d5862d0cfd0a3602981790372249a120c1e3030206140e581c905da0904144828d06f60ca2131c3e910ce154438b85ed04c624ea126c89d0499165638487030b2a22742e5853700b521963238b488ecf10ac59243c9846e095c1e4823a8b7314cc2dc46fd9142132c2698da88b3f1c446d886fd1aa906263b386e4827306242cf81388e231c4414382891a111c463888cf290c315e402d485d871a00aa413c5a30b7e016a02ec82710ca217402e8860919f20ec4aa8550918f13a4359822e918715cc02d48c187fe290c1b081bf017200d245fc2d9007e145c45ec0870d661c2245dc5bf0a4217cc2c44367930a093c1b34565868a27e42b281da8be30cbc09244bb8be212ea445c2a509d602fa39bc4410c323ac444541b78c32110430281a5036d193e39b864e836f0fb41f484970575042e01a8303021506360298179036e0632066c61b105a033458648b7885228ba1a0c34100a522be35683450e1d180e1de82010c050b8e171805304be146a456c57717c522ae0df83ff0075150624e8541080101be3b3806e90330d2c44b812d00e22062454cc0307b922560f6842b134520661cc8818802f17ac2f989f6802b0e5402940118022005c44a4011802a004446948a199fa33fc2638cf88cc316ac330877282d705ac2df844d058922762f685fb0a39105e3218416913710e402d45758c862d244498e0b092e15d2446cab10542046c75c439b89ce0e6a0cdc1a5033611c430247cd8e0a1c0c1c887cc9113184c1d6488189c2016a43cc6210542046c13e47fb8eaa1fea43ac2d71dc521c65e0812a90d30ed41de8297069d219e1f58551093e066a431c471083501de2e7807707e1217e35783ac90b7172c22c484f9c16110c426c6070835211e1f588378c1212ea41ac573080d208e464841a903b169c02d480d854a2db2405c2a11d39201e15283849003153c15a47fb8282)) (q (ReplayFast.packedGroup 6 0x25b638b87cc8e43110c46485bb06ae2d24252896c815b110426680ac8dd30d1441642998d66185c26e82990e421ba24d0c9a110591b0e141870b0d85268622486230406120c4d0484f8ab638221f3c2cd147502b605686048463110c1f38231109d10ee31f84710876106a228c45106ad292e3f5813a948b089c4d44a3f8e36014a3bec44d05751aee40a846b044e1df436d44058f6a1aec20640618842050409084050b62018202fc12f00bd28f62ae83251c1128ee14c827c808b10c4022476583be1d9251cc4d3136528de0fe83c91c310d461538052825b15f41a8407780ee04b251ac57d0dcd1e8e3d1863294670a1c135498b84c2162a3cbc9cf13161e5a3f2c7e50169287e26980b4943b0a9c75d4a1b89d6030250cc2090a091c7e3aa871e942313042344a0f8d66279a2a6c56b0a99269e35289a680b30c840e5826f03be0162482c4c10a0e2412255c00509551c36310870c8f231a843c848a187a622824b7c96f07d104de22081368f8f0b3c3e348e98d5a23a23eec3b50fb9066e30c819a80ff190403f4a0b88720fb2114c22d045104662d581188b3716842cd43718afa0dc2266c43f0999281e323835092ab03744aa406f8c7a01ba126c4b3049925662a18a3a8b9b18545e440e38b9a038a488c25512b105be356891082a305bc0a847918c2a1e42131c61104c5281615e83730775280e2ae88149403159430649ff864a1f42249c5ed092515ae2f4856b0dd527f630c814893f70aac014477988421de21cbc3971b3d27de5b784c50a35228645086fd099236e24fac8531b5d27ce46a81d514ba014a4f7c57913d7057c09349e7885229ec3fb479f8c220ffc131434181ea0d043cf49e39c3e33da4ecc34b13b2225a42dc57f154e237409580e510b51aee09f86ba8d2f1244410465b869615fc34b8aa6827336844048d9e808f10ac0f6865b030a011c144813893bf13c446b49d98256276409249dd8696225c09581250af20e6449149d98af20fc24e1c1250af2270a3dfc0c10176114c27942f1884a0bc234bc6970f7d275672e8dd093a318641d640578a92015a4e6c1f700a50f9630c83e493971aa471c49c988560cd24dcc8091ba9250668488091a0d21ce30983fb1125151e1ec83dd07de13042a345cd8b02179c1a4887281c716042f3864301c61ac41a489410b9a1d424a0cee30692270c09640e38b023b8c1a480e3025924be6ab80d51a2124762218b4900d6013219ec6b10679205e3218a3c8ef30fbc3cd43c9879207622d7c44316921074309808307d1066e0db819a8b0f20242d744d18af6190c1a8430f8122368a0f4c30b05061de2055c549102901fe03f80ab0ac5071e0f0884882770c3c09d8d2f1a7a0024268413b8b0e26e440b86131a5e00146a2830f03d2071c47b87f11a4e099c5cc8b951a8e324c6a1859f1a1e350409d8cf08b0f205c6978d4503d2161c3098d390d5a0b5c70a89018f8e0b14709878b05020af419c8229120224722c3cd2f1a8a0c3c0f489b11a710b1630982c489a324bc4a0430f861e07a440b86a906331914515430f861e205c0f483190c8a02146a4827b851209ea18cc24f1a710c3e40b81e90c8a34a4169c6a9145507a640b8d2f1a8a349c4e48d3703d20b4c2548d470642184c6fc87f51a860afc162c6a10e2e0b12169cd47064234fc0e38df91a8507a64e48d451a5e07a469c8d3d1a8e155c2c341e99a72351440b8d2f05a634fa0d1c1a10a5d04ee6fc8edd016a017c0c1830f063207b40f484d10276068c72549c99a4e351440b8d2f1a6e1aa471c8d4103c600247248cce9383152470f42d385ae1ab416949b9801634ba4d9c28f0169205e40b8d3a9357155c20648179a5e26ac4d98d3d0012205c4a0c815199d161e35682d705021e2c4a08587096126ce6978d3d136635042138009081211ac66749b386c635124d6c6b11ca526ae69f8d3b1a8a26b469e88f70d5626aa4d8c2d70aa63bac4cb83390e3626be0298229036214ba4d6c9ad1a8a34bc69b89b10d3600244d749b19a6e0b5c7758009061626be36d8cce935b351469d8d3d0d56394c4d5ca7d1a81269616b8986933b130405a49998d4a29f21c0c6a5070122162298a148cc31aac27486890975169622683e8890f10dc3ad84f90ed6198441d41c78d56139c442883b07ee071c25e85a5090d265e35687cd05010b4e30987f111ca3bac3c582d2874b1aac28b83a491ef1aac3ab48ef8d52394245fc517117d093e1278986913b078c3b1c42714f21d8a39cc6111cba13ac3738739107520fe2108ec89017186441f47578c1e20fa1a3c4270ead093e3588347049e09fa3abc3dd081613042a488fc8e0b0ac414984f90ead1be6164817511ed14761908df8858b1c142e4800b113a1474162464f8d5a21e440542f382da13e421b83fb07ee3b2441d876b0b56198402d864f0a321e92169ca2b05a61c5c47742d38b920bca115c2a105a61be2055c22b03b901fe055833900fd23be38d82bc8cff19fc47780530d3a146a4cac3bd1c7903de07b885493271aac310860d0fe206bc1228ebd1336094415b49918542262245ec9cf117a3baa39ec4370e7a1e9245fc8bf139d263e00281af04a2235a255c1af0c6612ac0a542b38ed60acc242473f91ea217422f42f38e060e4439f82f31281262e2378ae29313239408d85629307) (q (ReplayFast.packedGroup 6 0x1a2c4dc80050c8a029c392827b14d6339c404804719c929ae20186450fd604ec44b821f010a328452fc46b11b128460428d209373338c0028c9f1372372c0db8dd503da268c0c284210ca218744b749b98c8a09ec6eb889513710e7e0428dd6850b1a2c1cf8d991b3a002c68a80d51a6e0a146cd83978b02179c09385cf0dd50a166d186a9050a36844048396873f19141cf8a1119be002c4ec8d3b04f637143f583171b7d284652f80d514d619941c18a1094d703144ec813a94bf297c1c1800b062e3482530c00b1955297e00586451a362764687827b1a42140c4048d1e873f191413d839f1bad284618b8d42923b0c5c6734871862e375a345c871123a07cc322827b1b9e1a2c72c465b8cb607cc09d42f795da0bda497c00b1a3524760f98d9a90e31abc44488710d5e366453e88531b3d21c6322897f10e2337c40a827b0a921b9c6e249058016348a438c82704f61b5a42bc7551199211631f88438d4a2c42023c9c9008d0626155818889b320246d8413d827a136240bc3210ea5201615f82c48fa7057c2c147a3869e0db44ca40cf81de033a3a7c7a30c69020635080808b3736646e483151b8502062cd80808e3b368c6d98de7062a377a38cc6110e3911a66d68ddb1b3a0c546ea43198bf61c641fd88428107020c18c846906ce353418c8d53010611a41af8d270012334c2688d5900161cd468844699a9a11a418c8a8919a6358c041874f1a4e1f4c5018d588fa71acc3878a070616002c2a481211a211d3e234831901061acc17782d71ac111a66a6800506322a246b18cf3010635346698c951aa6089c3a78d5908d214b4693474f902a35842a4800b107223f45088d1088d332542be800b139e23f44828d10863335342348d590632356c041800919a61d3c3f58d268e9f21d46b044698632020c6a68d5b19e61d3c6ab84c91ac2002c16b80051a223ae42348c948e9f0c6440b8082863335346ad8d6319e60c646ab84c90e9e3b6c6ac474f99e6356c18c8d570992358c004874f160a349a3a7c0830e9e22bc6b0474f99a6354c67986db06162f4c202c54902550c666ad8d630632215c6ac431981060c640028c950012356c5308cf28633354c0048cd30db60c2c61f8d6081073534002840501060c646ab8a890b63334c0f98d59036a109c4298d5c8633353420280830d5e0c6464a8d550106354c0048cd3121e349c2d88e48880b297c2024501851602d2202c0831aaa356c5448d4d192a334c67984051a4e1fac4878d591aa614042a48a3b0e23002c49745018b6e1402202c71106961d3c6ab86651ab211ac4df84051aba2c5c657474f8e22225c10f834b0e9e3564032c46b102a1524032474f8b0228ea388cd531c9216c46ab86c10d763562360c64310f614022d8c1df1aa6089c1cd8d5908d606d446c8063084216c4657439b8b0216740bf84430825020e52f8d4d0106358c6aa86c10012334c1cd8d570e9e356432387471a4e09ac53587108e9f11ac3a18409195e109c6ae8641105a0c2c1378711163635821cdc083192a002466986c11ac635541cd8d27064609ac38884e70d4a18743a785490aba28ec6ac439b810632540048cd30d8235543e98d59102a15241cd859f10e11f4e2be8a3a8d8335546b18d5300121b02057c3230ab62c14057811e810720146aa8d631ab6349c04187d3000624ba057c0af04d51f4e53a8b04810735546798d631ab6201469387d31abe325453b8a7b1aae187448e8cd30fd621146ac8caf112621940418a3a94f7156c5e9491d94ee35546798d631ab6201469387d31abe18744228caf02923564323891c94ef20146938d551aa62a244878cd2900b297c4024a758982290a52fc0051a99201652f880494df098c53383df04da0a0c42a80f900a1299e30e89c51076296e3b58772900b296c6ac8a67151233cc6ad8d57100a29ba539cd61086e357a537c64714db38ac60f8a3108f929ae21b8d6094cf296c64a8d5b19e62a24530ccd31476152432385b71abe18740a78d60947704d471584210886118c65789a31476236252fcd4d1ab6358c42bc557102a215a52dca891aaa358c489cd530d83204466942998d660d141778327122604942b984fc81a703bc06986c1016901fe4478a070ae2159c21d829900fd28161a2832717d22812427c4e9109e37da52cc54905711d1e323874690c710f443148f18c8e2682299c6ab045e136c0618e1d0ae623c4163c44d058d030e2898533018526862be82b8911f19044d043e582fe069422085670876136c1fd83e48e8f15f44478c1f0e8e11f252bc4210c2625ba529c6a71401152e229812904062c342a5804e949f17cc2f58582826f04dc1bb847c949b1c643834a3b843e077c47c49d7985238ac2bb889a81c3203423f80e1111522c647e89d7139d1cce192873280cb22c403245118afa1444093874501ca07bc1b848b58bd61baa312c63f0c4914ce1fb8532915b145c70e45cb849a14842e5812690e7012c0338124909f02f41818800888b0c843314249815a18140d2813706ee002423e40f3836e03ca0b3c8b502ce0fdc2228248908b0c8c427471d8e3a210a28ac4f91429133645a816707ee133402d84450a2a24f23cfc4e914291b0e70986c3132d084e309844313a621cc449872111920fdc109847311590fd630983ff0f3a1e7c422871907e9) (ReplayFast.packedGroup 6 0x3724120887b0c7e37820bec0f3023b28946f0408580ee24dc6fc407785120bca02bcd471a1a28d46ed401d800a0e9c408801d196a191c02b84371989015e323811c803b0074201804700ae32646ce80771b420e04425863f0ce20a146cc4077851237e451381850306002c185869b057e104c0d0857d0c7e067c03b841e80af191c02b8085086e0e046ec40858c8e09ec6eb8dc5010a23dc6f140578c8e184c1f080570702375464f81ed0cda061421082870eb6341200ec0470039015e30681a50c0a11f450583f706ee1b24318401d8952100c00e8c9900ae3664338884b10f6368421b8da280af015c0be8da0850b367c209866d030a1084143875b19ed05f66d18487058a1b4c67b4057851206141eb8412803b007418b864702fa10dc68582f30506015c6e3417d862e191c142827b05e637146038388810b37742188084803b184c32383e1086e0c5c685875b02da10841f78ca3134600740be82f287c3191c18b827b1a1206dc04283b1884225ba1d3c005008e331c1d38a451b490e9e3238ca5198e09ec6f283811bb60bcc53282831a1a0e9c02b8dc8874f1d6c0db84210cda378218bc28705e70e9c0c2405798060e22023c0571aaa015c66d83b11b4e0c5c6d580471b5a214c3f98dae808f011c02b83b11b4e0c5c6d583e11b5e183c17943e183c6109c6d98763145e36c218bc3e1062e36c422ec64310f50f860f98dac8763015c66d80470c261b346d782f3805e36ca169c1491a71015e169805719a635641d882f31ab6020c05586e685e7334c4048d5908d6020c6ae8d6107c212a401c84f902da001417987c71c6a02f21d8c0570762356c42980570762356c66982d31ab23574357808308d602ac70f83e087630ec43258057125a00bc6b043b180ae35741698d5919a611ac1d883e18eee355a1d8c0571aba334c1698d5908d6020c6b086a9095228ac00287c7117232bc00588011c79015e169804707620f84670805703c633a444e8cdf030a0a0c143848509f233221f0c0470762339c144818503c633a41b18ce487630b4c02383b107c21aec42d8dca87c30b4c023890f02750ec61d882d3008e0f843f5839a87c3089c37a83e0881f1b346e643e1901237321d8c04705a60ec435d804705a60ec409d831f0ab20e7e090839e8763373c144818503c63734394863d13a90e7e6fc83b087371aec09d42d3808e0b4c669891d0c8604f465381f319c60e6c43d8cde87370f5c2218ce50b3a135c66742d3808e0b4c18b86431abe07cc6ad839b10f6355a1cdc39b088616744878d2687370e6c0f98d5a87370e6c3608d56873732bc0e18005192a243c693859d07360f82169c31705a6011c002839f03e6375c32882ff1a7e1b545128dd4873f0e7c42986510cba32fa169c31705a5007603e801c85a70b4c02343e18842268a1d8c00b1a410e7e207839f0a4a350c33b8084873f135c2928ddc86bb37e46ee42d385a6243c3218227148a1bd41ae887b1a7632ec36a8dc286bb378c36b8aec85a7190c2d7890f03862914724839b195904f6144865c808f011c6cb82d31b4e04f46d681f31b561abc53e89f4827b369c66d835d1b560e7c09e8503101236ba1cfcdb1098e36ac1f0813c86bb369c322831706b721ec6d842f7800a326a09ec13d1a710b4e0238d970c8a0b4c6d94085998632843368ddc808f011c6a980851aae0bdc2d88d5a85ef02141ad8cd305ee35621adc1f30cca356c3888d2685ef1fac09d813d912e0d2c09cc21f00c9021632282d31ac1011e023808505ee336467b8d9b050e04f46cc800b000a345464c80b51472368c26486a9027229f46ce413d850e002c0028d15193202d42608613027a0fb217bc085008e190c67b82f71b3207cc4af8d9c85ef02140238cf7050e190c1eb85af0826061208ec27b1985021608e861312ca1914042827b1bc502de26580b6850b09ec684411d8c8a011c08e828503e6191417b895f04f621c217bc1f30cca0bda08ec0470c8a0474142ca651a010476023811d0c8a299208ec11d1a0633246548285065604ec58b87f31a0d0cae08882f780160ec2142c6450d5e09ec53e8940823b001417b8287023a0a146e58c9d099202d44974285850e0a1434b813a850b10a414386f71bfa0a14264880919c6327c3368dd4823b191432d811d07021bdc6e7411d8d5e0a1c6fe84c1097a152437b832b102a0472195c81519cd0bde6818cc9191e10a417b8d050cda0f742c38d0685ef214c4bf88271a0d0b062358ce2850b34246e28dcf1bae091e21489bc823b1abc6708a7d00af2024672404780ae011c142868b19b2367465a811d1b42187427c857507da366c09ec421036904760058d15023a366c32185ae823b0a245fe8bf90e4a09b46fc818503060b0c160835b048e3aac30987e702920caa02bc047050a1a2c00582f700ae338c6538ce713b218742ba8ccf0292338202bc11d0cca015c22e8cc280af15d443284431a86348423180570269047632283d3014e0e7c4dc89d902760f8445285590a46284408e81210b320d7409e439f8c8a0e7a17bc64504f5011e0238037050a33640028c991b461aa471c8d9f082622540c282f7051219ea023c645050a0014023827b0e5a1174673472d8c8a09ec00589b9036e199422e8d43194234846ee81410cda1cb43da49b99b9e00e46e84047850a)))) (q (q (ReplayFast.packedGroup 6 0x329c674807719be13245328a8701871904672407799c6152c03b8ce7058a0afc53740af8ece0bcc672407b803a191c674807b086e0c2c673817d101d01ee323843700af37e4673401d800a015c0578047003a01ec06180f7102220542a48da30dce1aac6d084bd051237e426082f48273002c68a40f780f6369435d8da50d361b6a061c07b018603dc09c881119ed03de03d8a030275030e6d28dd31a1a0a1c0c286db06161a6c0e28064815f015c00e80af01ee030c0f382b3033a0a0c1448109018213042758ddd150e37120f3c0c3102a06d42a4842103d6079c144827b1bf2182c3958aad097907ae2748e1f0c120fb20f3c8150a921b9c66187431b89030e0f3800b03d604ec09c8d0b0d5620540da88f70a92341c70e84bd084e030c68041e783ce002c0f5813b027232a4685889511ee341a09cc2870bca2e4413681a106160afc09c819e83d7157451987c319dd079e5688ad5191e322c143800b030a060c1368c9103ce07ac17382c30fd903de0578057008e329418b8241198e0acc6f080f714fa0c6c6e440f78c161a9407b431b8cc2379a120c8950482378218bc057008e3434143818503be09046f081ed198e19540da42418c82269c07bc27b1bc902be02b801d008e03dc057800b04820b7e35284eb097509066e783770b1605f60ef85248213094442740af803a011c6e9805701ee340c143800b146604ec2b580af1b7e2e44185882d02120e046e88081862e1c5c0408a5b08c104266e68d03193a346c0778dd30126373c3b6875509a6233449f8a2881f3143c46b40af9a06327468d80ef1ba60f4c128854b015e024c6e7876d0eaa23341e0810881ef32f407b817d1a0503de0e182871722061418581df03da212c0ed404f8396102c210831a806300c4027405781ee015c07c88111b3903e607b8047003a015c3ed807a81ef011c00e805700f636940da8a451c92108418d8cc680f7374c4088d9a80af0014023801d00ae01ec07c82410fb6341440a82b3033a152441582830ca2376409580f7018109063ed82410c96190413d87271bb2053c6eb40f9808e007402b8d0302fa03e4159c5510406162a07cc01d00ae340c023817d1ba2067414182891b9e12142d4885501f2176c3b9419d830a09bc0ef830b05be162a0becc9d1ba205f4320827b0ffe373a0beccbd1b9a05f433881851b7e0a242438dce80f7376c6868ca51ba60674663846b0fd620540da813b0a921084093804d027e01ea0cecdd3112a3784320827b1bca06d43a184210eb6372202bc00500ad02be6e6854b1b7d015e02b8287003a02bc1368183057e06845198b91033e04ec1858138815f015c00e8dcb015e04ec6e58287014e01dc6e7819d14ca1794136860b1ba2068415f87c711ae1e3c159419d850e09b44028dd080ef0a1c265826f152a12ba02bc077003a011c6e9886d1bb60a1c02b826d1bca0afc137830b105a37844df8dc9058a379a03bc00500ee00740ce82f38c8229920cec19d0483372c65f8c9f112a37520cec287030a1f6c0beccbd03da373203bc01d008e331c4368dd3050e09bc44a830b1bc219042358e3111b1015e2658287016a05f200ec00500ee0074023819d0482211402b86a505e613ac00584ba80af12a468680570dce24dc2a4800b02423492120c077003a21140238077003a0674120857d0e3a0c5e4568285880e1baa120c2870d3609ba0cec64707010076002819d00ee00740238241050a0e7c18b82f3001620441958da3030a077c028804b087a207c3d7851a86570a0c71e83c5077a08542c543179b4a379c41e86cd1bc10a1614382850c46152418b832b17a6220c6ce432b850e11dc13743179bb62f4c6e4428588d2166c26484af07b60f742a483ef084210641b5871c848303cc221861d07da13e4120828505e733dc18a8d06850b03cc30e844307da13e4120846909820a1c00586b91a3e0c5468a42419bc236942f08d0c833b0014023801d00ee02140ce828504820bca184c117025604942bb83f084830214184864700160c5c08e8491050602ec0608e3d020a090218bc64710510c26323800b023a124414180bb1c7a0c2417e8dc70742053a179c647086e342a142c647050a191c4af84371b8d090626085ad1192207400b8a30833b067418b832b0c8e0bcc1418241050b10dc6ec424198062c120cecddb1b9203540bec00b1a4901de023801d00ee05f40ce8285048218fc224848b06ba350a120c07704820d742be83ae87c3049c3a286ea875f291c6fc43a7888615f42f18371095a245c5f14285800a0074142839f8892232443e435d8a3a34da142c047003a05f40ce807704820a14023835d00160ddc2c58387842a157c4ca4377878a1a0c71e435d88d237e4185832119ee10142db42859a6e0c546a042419bba0c546d0419d82fa011c00e8937033a188c2a4839e833b0d7426b8df91b4105f6023801d00ee05f412087471a86191c6a286ab057215c41d78df90616045c40782df033a08b41008a3f0e050906323827b0646191c0058d21024229646f1417d803a00140be8651048105f6042817d05120906248811c82fb191c6e2895f1a12047424882830176030429f8386823b23cc47c40858886219400288c880ef379414480771b4a02146a3817d1bb615f4311811c82fb021403b8da50512317462d84a902fa) (ReplayFast.packedGroup 6 0x339408ec7550d85030e675801b05ae1ab467182ef0c26333c41880c282130b5c3568e39130e339435e8cd8816f17140b44081839a060c10f81a280cb019404080b70212376c6e58d9d0582194c1cd410980ca02dc040801b023a1ab400582d702120a0418587db023f1b6c6cd411d80ca020404240b7810208f4032801b016e372c1608dd90d5a002c16b8d1d113e0bbc09d80a91056226205bc08100ca006c04286ad05ae0bbc09d80b701861f6c6df40c385ae1ab4177882b0c26202c16281490502373c33a8dcc816f1fac6e940859bce1f6c6e8408180ca006c0428625023a02dc0408d9c816f006c0428065023a030c08e8625016e0b5c00586ad1456384c14082830616047c36d8d14823f100c44886db1a6e212c109862b1969047600586ad0c8e22bc5158d3b1b92370468c8961112102160428dc707ae368c3668dde810b371c002861307ae02146518cc51bbe0ec433641099b4a374c69287350d76351a061cda51b921b341eb8de080cb030c00d80651b7e37042358369023a04ec35d8d9880cb006c3588a2b1c72191408f80810016019468d87eb0212348a032c40f044e1b6c39a830b00ca04ea08fcd9d1b361fac09d88751b4504766df856106d204ea084c8750275030e321801b0d6226b45158771016f370c3668d9881031b346ea407b851602da02bc1310249011e38b86a50dc61dac27140418c2614ca01cc4410f3d0076303860b0759006e002801b1aaa011c6b189130036334c00e8d590072356c0418815036a152421081eb1aae10a42138caf0566357201cc01b008e334c00e8d590fb6358a00ec01b003a356c01c88f11ac100e600d801d1ab6191c66980471ac63554693800b1a220c8c0908a591ac10076323801b192a3554023801d1a4e002c01c8d5710f629ca01cc64719a6358c51d808507ae15242bb8d610072357c1f9830b03b6045c61d83f105d100766698d6300161f14688401b803a006c6cb8cdb008236ac35d801d00ae010600e8cdb00360104023807b1b2e089c36d869b0dea15f43118dae80f7007400d8cb71b2e0784027ce4919b5006e020801d19b6013c6d5801b00f600140408cb7056604246d78da714fa2a1c30586a50982180c049c0bd0f620302040c815036a1d0c2a4842103d6369a03dc01d009e015e6d58cdb008e015a00dc01d19b6013c6d58047008201ec6da801b000a2a3c11e8815036a152404082510a9612b46d880930b3e1db44708dae8103369c2138daf1b661aac0058e1d0ffe153425e401b996e33ec6d58a8f0016001468b8c9b01de01f445c87430812006c6d787791b4d01ee6d580579b6a280c69c404f8082007466d80470e8e191c6da8d39070236c40278daf0eaa002c68b8db30572152439786910d261f22027c8f71b650106023801d1b5a336c6da805700f6013c00e8047000a336c6cb80a71b5a305c6da8c9b0102369c0618111008232dc72486cd03be25746d7404180fa07844d487530cba30b44d180410442088c18982ed085e0542061cd971b6a34e434d855b160a00b43a9811f0e62131c0f181f08103336c0408d9680f70074023807b1b5636b466d87db1b6901ee027801d1b5a001400e864719b6326c03d8d390186369c0a78cb70c06002c08e8309039e07dc19f80530366067c1258e46829f191c3388daf10f636c458d8db28187336c0db80851b5e32dc52b866c80f7007464d80470c8e36d458284c100f6369c263835b0dba053c6d9407b99b606dc0428daf196e20fc336404f808e00746d68db519f6013c03d8dab0aae3b6c5e985b7081613046d38db108423a2a03dcd9719b636b40618da709920e2431f807a8187336c040c081148a32da040ccdb01e601ee3668dae809f00740238dad19b636d402780578fb636aa027c005003a326c67d8dad009e15243238bd30b6e369c6d880391b65013e00e80471b6a36b4027864719f6336c09a842100ae32dc30183ab010a111c3b98daf00f610dc6d9407b99f636b46d880930b3e132c18e85d680af19b44de8daf02fe369a027c01d19f6011c0278d970d361b6c66d404f9b5a36d40278dab0fb6336a027cdad1a720bdc3238db50ab6336c58284c91b4e021465b807d025e38244f28040803b001400e804719d6013c66c8817194e0c843fa81cd03960afc10f81df033e06c42c5404f800a013c02b800b00f613ac35f847e80f7007402b800b19ce0a2403d8ca706ee12442c5407b851218ac061827a80ef0a0c4854057800a00740238ceb009e01ec6648c8d00ae002c2b58ccb01de0a1c67486ab11ee19f403b825101020e0203bcce519d6339c049876d10ad015e519813a809f001400e8ce3008e33ac03b8cd90642015c6708557130233240ce804f194d06760f08c0d0fee102c2928ce519be108428a8ce681ef18740a44057808e0074675807719b2015c07b8ce880af0074023807719b233ac190805681ef20f418a8ce480ef011c00e807b00ee338c023801d19d6338407b8ca7056633940e28cdf150e130406082830339071600e804719d6002c0be83771db6162c26080c1017a0c0c72a417d89f205b406089fb017903de2ab80f70fee337a07bc0a70aae2cdc59d83d3001610343b384b11996119c232869119ca142445386411db6165c13d8e88815f184c0a4407799d63324519813b199233ac6708ce3015e)) (q (ReplayFast.packedGroup 6 0xfe20d6c43f08720fe40d641b183ea068e19f8052833b1e7449880491181046631781190c7506263108978830717ec38c41678d4606220a8c6150955053e2fa8450828b047c12141438d420f9a098c1091a9d047e0de8a1c813f027c00d401d82f60072084c0090035034650389670a9219d2062c5e90925030e0948453009a286402840ab86923b8c4e18a5081430ccc0504083887210fc040c2bb08f6016a032cd4d0037006c00e8cd28037020400e801b0106019405581431aa502ae00d80650d5a0b5c0ce82808107020400e801b0d662224041408180ca0074669801b05ae020400e8d5b0156354c4c289b08157006c16b801d0102059c6ad4081803a006c0328cd31aae0b5c35682810616020c36d816f100e354c6af8987028a0d142638d63160a04ea032cd61003b006c03280d105ae3bac41c80050aa602443598081003a0d7c05587cc803b034400d82d700ca1acc775801d0f9a20e42a98305018a14bc0d087ca803b006c068801d134a336400d806501860342069c6b31015034600e8ce8815715541828285096602aa062c38d04520d4a055c0bd0e2e0af2040c2d71dd617444e7401d8036019400e80d102a20204201846b0ca604ec48280910155007600e80d10102100c03280d30276031405586bb1b450076068801d0036047c032401d81a20074040840300ca006c0988109027504c635982ef14020b5c3208a7d1bbd042623586b314061f2453e8a0f043e37845868cc681a30194040840300360d7c09d824f01a204c40848e71029d034673880d110720b5c14181830342067c10f846b0f9103460a78da2803b0204032801b01a200740d186b3120a20e42a982d7132e094418282bd138220520a8cde70122349200ec0810806019400d80d1003a034c09d86bb02a102ae055828482a31acc6d181511b31034e23586ed1406369200ec6b303620bbc5008327057e0b5c1418dc7000a007465180d31a1506c6201813b140626c46f340d180ca020400d86b301a2093c09889050122346471c82270dea347a068c40306be04ec73880d1029e0b5c0b3c19d1dd5053e3c2814e81a31acc0b382d7000a269445e8c991b32141c40a80d10a92278a0b3c24f1b45053e3598227102a07342a4830b11fa158c3a587510dbe18f41984081803601940a78081125e059c2be800b050a348a0b3c11f026224140488d251a1e0c940d84131861e345208fc00b1362348a040c14f003601940408dd105ae3bac18589b1023d0206062814f0102019400d81310afa23f426082850eea0ea420c413182ce1acc0d98131018720e416b828301863baa098c1311a8906ce6d188390aa60b5c1418eeb03060d4c0d0838d0a5d059e50389670a9215f418581211a8a20e416b81b3132d053e00d806503e637444d281091b350206032801b0102053c49781670347371c0488d1882cf019400d81670272002c69281c51a1e09241928c231a3d059e3598647001628ac68c414f8102006c03284d1125d020600d80650d6602040a78dbf1ba2054641c855305ae265c128830511120af20a7c0c5003601940a88167038a053c0d141c5803615f4142857d11fa371c3ba87490831068e69d8d4505ae3bac124830b184635020b3cd991b4620e42a982d7132e094418281670579054650389670a920c2c0908a070afa191c3598a2b1a75053e35981318d7a2914376881b08c6331c43e8de08103020416b89a51dd607cc185811e810313446e840658102019467140858132012a040c0650102006c0428dd91b96376c16b86ad140634fc1c282ef05020a0c0618d9c810b0194040801b001637646e58d1d10ea053c09d87351b390196032801b02a20212032c0650036021435682d71c260a043c58cd9130e0ce44cb8305135d02166748065803601940988085034605446f385571db62f4c26084c71a1603041528de2834704c4040801b034621d452541a3803601940988085120a1ac439286bd0212377c4048c551bc6131c4ad83dd0a16142417841318102006c0428dd10d5a04c46e8414f849e006a042c081003602146d18d9b0d5a0b5c3ed87eb050236941a4813a810b020400d8085125e241435682d70fd60bbc09d40858102006c0a780850d5a0b5c14082ef061604ec4158120829f26942b08a4b1ba10206040814f19c5042616b8e6f02123ae20a7c0810036068c0a78dd90d5a0b5c140830b184618946ea414f9bb2053c6ce41b3860a05120d1c08100361dc46ce8dd905ae39bc0cec30b0db504c616b81308103019400d819d05ae068c04089968363308c3128d1e81030b5c35682810616384c141808105ae1ab41408e13060a051438581b10e2e36820d8c2d71c260a0c26386c4828b23fc323814483470b5c35682810616190c57689a50346308c43d86d6834721ec33d419d99d2019400d819d120a068c72486cd03c2377c6628005073d068e6f38da30c8e068c6a28a010d4e21ec6f141a3960a224443d84c90616378c2c28d0a833b006c358819d0d7a26b46ef419d8ee2368a0a8c2d70d5a04c20a7c2d70d5a23fc32389971c260a0418281458452051429741438d5a0b5c48081428263384c14081098506030e185808080cb019466f8ce3003633a408480c30262338466c801b021233ac16b86ad13560a0434a8952826333a400d810919d60b5c162862519ce) (q (ReplayFast.packedGroup 6 0x333422f81df005a335c4d389f71b650e9e2718992836706bc0ff819082ff15f412888d302fe0e9c0d943ad85e60bd21d0c6210252276c3d383ad07420ada1afc35f19be335400d896b19ca07cc0b88ce086bf335400d835f132633a21afccd50036188442f8cc90d5e39c41648a1706be262411781a9199e0a0c26082c51bfa329a271c2c905ae20e439f8eea891f123c6c144cd8c36133226bc303060e064a008c01110fe26ea063c5fb0bda226c06342358c3e284c11a82c489a31ee40c943d5919e08bc1ea879a83db36140f68cb0899b06a40ba89f0892f26dc53f8e6a8927032c06481df084237b2144c2b1090906060c083c91ad236140f18e49092506061e4828903020f246b48d8503c605f42928d8683030f240c082899ad236142f08cf48303125c6c283c91ad2078c0c2818105060a240d080c113be361a24bc3c90002125c66a44ad89d6184439c8046892f35a4243c6cd1b09107620e8aa9083511ee0f18d84879305ec0848212852305ec0844213808235d20dbc64104060f2402540418082360424381b70d52191421b8a2b1b0e35f41c181f31b0506de02084870426360447b883d1b06361c1c18d7d02fe06dc2a4847a842701042438d811b0a362c32384971afa10dc6c382911a5e0a2410984ac892f191c21b8d870706360c47882911a5d01062438041092e191447744978c8a1aa45158d851afa125c6be8d850c8a209c72e44979b06109c201817b0a0604ec41081df0ec6123e5178d868083121c02086410ffe09ee13d8d868083123c24384971b1601046c18613063213346c38edb0996130467a8a4306a913366c58d850ece32c453384ab89823b6a020cd8b1b0a100c0bd86ab111233d414384ab1b0e0a4409d8041095b18ac65844ab89ce18740234497891e121c6be8d851b16125c2ab8a870dc213046c38d8510761dac3b1877303be07b42d580511961125e6c186ab1afa361421381b519aa125c6c38a870982134c67a80010975125e6c284270c2229e4023448f890e125c24788f71b05123e24784979b16155c1f24493800e3352247cd851b16360c1d286891b0e130414489ec87cb001c0d2c81519a904de6c388091b1502b630281a5131a02b41f28136890f05ec0848d8888f733d42db8d8688e7125c26e890687c314442be83e085bf000400382de81f303e42b4439b88ce01440268099073511be03380971186049a234c2a51435119e2338297020202ea233c36511aa014c0ea8084873708542af8e6481c32534029408f89d60a94308888b01c2000422d808e82df05bc355857d07360d944e7840700a6143c04a846383de0132096c63f02590aa616e8708837b191c4c1418f8c3e0aa40de818e8727187c3d388510252118c1db871708ce247c1c9848e88cf1a84125896c88cb187c4fb819088c72a3430f8179058a06540dc8768861b1a944f342218c8e0c320d8c0cb03f6032432382210362226c0de8a0d07f618e2230c62103fa1e9c4ed870d03ae0adc70c8069014104a630586090ebd00c6045820f08a600c409444518046012a225c1e50856102432c868f138d0ebe3588aaa852b0d243658294872b187c3bd42ef8d620eaa14acee312920d240928295072a0b920e9c3450f6e182c1778be905ca074c0b988de862707f43db844b0c0e16340ec831311da0eba225c7b703fa1d7c4ed8b2d0c16012c13080530672247c1c98280802b0d141778be9002911061a2812a83a71ab40fa81d3179e014a21fc63f15f110e674f8278885f1324313441787d23acc1f642698c7e186c22081e703360fb44bb82690d19103e14d88e8880b185414a81bd03250fce3b281ca8217000c000810a87cf155c2db43c7918a160a1e0c29b18710ec6001810a875f0a5402943ab8c862aaa1d4c3f90b4a016a1d0c565068a1edc4ed82ef123e09541c98052873f20cc31a439b8d660e2e16a81be870b18544c482950f790e061c088bb0f2d0e0647e846f11610dae0298179122906fe19d8280821706fc498836107fe1e74521804902150d760cd84410e6e0fb427f89770bea231423e8416836715f40d982190e1a04aa1adc4710aee10621a9c2dd0e050cc631f8441018d02fe30f80be862f292452a8c28817f0c5c27582b110ee1a9440c810d017d0cae3558aaa86371aac4f3431789d60ac423f80df017d08ae150830f045638f212ac1f5032209540eb43138c2a1e9a187c2a71d6e064a0fcc1fd14ba1eec4ed81f8836305cc0ee81b103b10c26158879085ef0c844b9418d8542182413e827f07160d9405d80dd129a063471e42f5914604aa179c2ad1d510b06160887d00d62a92178c05301660b9e0ae8124858b05e40c842c38f76246c1fe8052858321f45528aaf0c45051608f8615071a0514488885d03210af632183c68567001c4f7828500020aec1194285889a1932135c20502f202cc124c1590249090e351862109f205b443b82b1156506b631081ac84831ac40e24233817a043c060422989d21e8411986210fe2001c0008161048208a43cc8a70848313a405e8241099a38d2114c847106e12741144241817a0c0c0604229906e304449e42238c26231a110c5eb08e6275a0f8c33f0176040402941eb850609aa0f3c44b07ee1e6a0e6c16d10ee18bc38241c5854221e413f41b3832a3af4494812a835b06b408a83ed09ea) (ReplayFast.packedGroup 6 0x14c1e1842102d209dc6bf8a2f1b2109de0f185291ae109ce15280c104fa13c4231425b824e15b40718001000e096c05d8e3d037e0bf4406425b824a0cec09385f1052e014c1e18a5d012a005c42e8078837f030427980ba81b706fc06080bb0a7e036c28484fb00ce111c02640db8d4e161413e812301b6012a0dfc297053a0a9413980bd04b6012c0288067088e13ec2f5853d0a7613f413b80530b1606fc01186090c6d09de12d804b04e602f41528051088e13ec29d853d0ad5096e13980bd054a0a740c6821501b60f0c12d825f0ada171413b84fa84e7063414e829701ae2564130821501b60edc12d825f02ca02dc00084cf0c71098606b804b0aa2019c2c58e33076e199a0b5c5490256049c197833b01b205ac025805104e6111c03380dd04fa0a5c1528053013209841328299017a035c45a8e32853313ec29e853b0c7109f606080bb04fa14fc4aa4277886614f431c427382d6012c02884a10a9204ac19780d90676049c22b85e90be6169c05e85610a4d05ae04e85531b02152406dc12b065e063410a825f04b60f1419d812714a2036c000815700e6057c71e841f0f060a9413b82730c0e16543a740db82560cbc0c68215078a077c06c833b0616049c528855301ba036c14182a51b0e05a60e58d6b1ae235b42ef8d6681b7154c05d850904fa035c06d844f0f4a0b9206ec6a704ee142206cc09d0aa606346c084430b35027604e855301571ab46c4409d8156027405d836511aa09f417e80528157027406080bb0a7e100c05586b3053213a447280d912aa049c2a489388157100c04e80ab0aaa1a9c05d86ad085a0f0c06083df01ba012c12d893a81bb0f0c06083df04c224ea055c09d04fa0f0c1e280c1017614fc4aa80dd00960434014825f127215240938403002a027406080d907c618d204ec403052e0a74055816911aa014c04e83c282d31ac413b8522813b0edc055809d080605ac2f580ff0a861514188816914ba096c44043118bd617cc76f894a82d7027405c816b024e0c44000815706a90c4614b809d0172100c0b581270622035c093812b06aa1bac26a84670df50c464ac8e7882d7152471340ab813a02e414e82970d6623f446a854900a6389c1e1409d853a0a5c05e80ab0d66137c46a80530786027410e83110ae6049a04ec29d052e02ac35988d500a60f0c05e84e509d213042a982830806063422b809d0096077c0c28d4b150e3542055c0bd053a0a5c201818d002a13bc0b58001000602ac291827706760e6c23380530b3202641ef804b04b600d2277c015053a0a5c0c684f50b4e155402883c311aa075410a416b817a0a7414b840302d613bc2aa89f30b3113be14e829709de0a1402d89ef02be148c093833b0b82014c04a8a5d04a601e22ccc2a5053a0a5c2aa84fb11aa17ec029858788ae0f0a0b5c403002a02f4152829d031a161c27d80c30b3205ac2cdc051078608520b5c0bd07c6113402d815b024a049c139816b01d516662a9800c8b2f3b6c6b84587880602f414e82970bf613bc29e853b06ae155422b88d503aa014c025856b84c2099431c45658be617ac2b1c5830dd5158606b81268a4f05a4000835481b309f405d82fd018214fc13f818d01b238cc00084d50736119c37d85268aab1ac4353852304ee0cec06080bb0a7e13ec2f485a10b4e049c520804c8a4704ac09285c50b0617cc2d085a3017a013406b802106a900562b08345088204942e285830b42168c05e80c100a20c0c14e81f7002a014c30587dd13f10a6635988d50a460a622a9c18d021105be26f857d07c214444e7816f0b950b7e06080bd06060b7c0498e5506da21ca1d6c61507591546010804a81f7024c06080bd07660db42a780fb016d15365c88321026d152e2298d7c85c31f8417082fd05f202ea29ac8c510c114ce6c285e11a9914be0f087c11c2514b61928d2e8a4b1ccc349852c8a470d941938345052e273443944d789ae38ca28ec22714bd09562ac87f6848718841a287e304aa005208cc6150486046228ac28f0cb90f6e3aa8a62871713241ed42798d5a0e2a0c6c2a1031a064c05d8195060e05e419d87e104f102de09580b70249143e2358d808757084c6a643958bf61c8c0a542818502006a151cce30a1e33ac1d58395054633821d5c01b0fae3322151c2a319ce2424667887519d10e5635883ab00350a8e11f8ce500360a8c4a88e77199e08d465389c9072a3382287cce30a2a006c30a850e8a2b145466f823f19ca006c14182a30bbe339a28ac23f19ca006c310801319ce1d5428782830542332426586c68a1f210400d4113822606bc16886f88a171ffc0d7867f05b6096216bc20f08bd08fe00d8ce90c360d8c0d98ceb19b20a0466d823f11050a0616482d70d5a384c39f8280899b186c7208175099a064211fc23f0035046643b82b109f20fb408c816c8a13030405d853f09f617a42b6812701ae1baa27fc6a110aa16a461c89490ee5050e0a1811305aa19fa273c6990b99138e0ef845e82a7054c66a848989c6006a0a9c153000a33520a9ccd50d66006c1648489035e2aac30a874f09ce052c29a84a30802054c49382d102ea2a62273ca2d0e261c8a244ccd50026006a07cc35f19aa139c07c8ced06be335407c848919a103e600281af04a203e2244c32319aa06bc24489b489cf33541af81af19ba))))) (q (q (q (ReplayFast.packedGroup 6 0x9840be87a10402024a042c0bd01820c0c034806d0036010c092812706960ccc19f8a4f00a60f0c0fb844d0a72012c2a88087103e0f444aa819f03b2182c038c7091b1101b6038801b008601a403685230666001c0be8285002a057c03382bb1c32024a038c007002a010c036801b001200040938a4f06aa03ec0348015001201441f181f9075501b644b834b00e20492034c01b0086027403480bd017602144ec889701ea2c5c1a5817302560494155856f00da13ec02685fb08ad021603480bb017a006c00a80850142068c199833f020a17cc2d385a109ee01441e1812711c6014c1828164820b006c03480bd0142068c19f83330176010c082804b00a2123452e845700a62c34155806d09f6293c0934105803601a405e80a103460cfc19980bb008607dc1018053055613ec2fd8a4f08ae049c080c067009902860428069017a027400d80430b1e028410180c50ac5028602180690176021405e858f003602742b284fb05620424028848d036e115a042c069017602f404e801b0086000400280a10a460cfc058856509f60aac02981f7010902c62f485a10dd501a600d8043016201a400085510202277405081690a4501a604e801b008601a4101810513b203143758583149e163c1aa410580d208040fb801b008605bc086810502d504360b7810d013a02c403481f709da116c00d804306aa059409385a10b0617b408b4165813a0d540af81648347010c09581250b421f4a0b7c10d013a02c403481f709da116c1a589ef06820494181810502ca03020b5ca4f00a60cfc095416580ce0134078892500b6048e24f8638822f116c0218a4f06aa100405c85a1125606fa034c09d0036012c028848d01e2115c586806907a1043604e801b03fa0334028848d0aa2115c078c5f30b4e0d52058c109001223440fe85510b15027604e800b0161027604e80030036010c05e80bb01e207dc100820300a60aac003858f096e13ea078c0bd0006006c0258051091a169c22b8b0d000e0f42058c09d003603f4058833300a60f0c0fb848d14ba06dc22b85a30ac102c606b8124813b0cfc124401b8c8e0274536809d0c8e02c409181dd0b262a741cc801b047502c62bb856d013a191c021801505d202c4005800310461c840f789470b7203fc0df80eb05f228dc15a40b1813a02c447c81fd0036003409282e9016223e40fb809d03fa01940ef87c103e100d60248433006902c6092833f06160ba42bb809d002a073c025805104ae108422181ef07a2014c2dc8005020607c414183050a8e09bc6b9409d8cca191c0218001000e208c04e8017016204940788069039e012a078c94f11f102c60388165022d027604e81268087005402181f30afa0f84288812b024e00041c787a3013b01cc7154043813a139426f804308de0134058815f043a05740258009002a001c00084eb01e203ee0fe83aa81e3005406f811f02f1037e1bb83868163027427284df008611bc026804b000e000400a812511ba049c3d98079039e0e343d14043813a13ac26f84e5002a216c02180df01f602c402683c30042026c01280230176016c1b98e550ae60c1417a82030d3e18e2058c0fb01be0194021800310b6027426f8015009202c41e4885b002a03c41b788b281e304ac05b857307660edc10e8214816313ac26f8015024a049c1b785730162087408681f703e202e407840fb81be010c001809d09d6137c2728015009615442468451004a02ec02d8573080e04ac2e5836d097e0ad430480e5860a18da06fc043013a139406f8051091a11443fc40df81be3604021885b013a137c272801503fa0eb42a4857300b6026c49c404381be027426f84e509d2003407d80c500b612340ef80e5040a07f41058d6902b2010c092415981ae05641a880ba81cb027426f84e509d2037c07d80c500b61234006885b09d600540b580bb1caa0be41da816f01ca0c143c1818d8e0e36220b7c97d024d05ae00a80fd01ae04941b7810d02d307dc0d1410d86de1b441a740fb801a216c27584df002a03ec101820f0422082417a8573096a12cc10e804d0f5e141408683b502b21f840e0812501d60e44384842d0c7104361048211002a014c07e80bb11c60c1431c40fb80a208742b9815b024d037e00d800501be133410783b70b15037e00580050036216c04e84eb09be13942748015018a016c24681fd041601ac1da87e11c7a238c06e409d802a027416f80fb017a11fc06f86e70d4a24cc08680c1060600a42df8b6f0a41027604e80c103fa386414982ad0252033402883a10bf214aa04ec0c1017a0c0c56f8015013a01442a8826108420494093884d0a920edc2c580e38012036e2058d80813b030405e8303002a027406d800905be001c2678903031600a431b40db818202f418180db0036061c0bc87e101bb1f740cf40db813a077c05e800d0d12035c092830b01b3072c6b7409d95be0054060837305ea152405e8005004224e46c0406b869e02da00ac553013a360400a857d02de23f200ac06b068a110400a81250b8a2ffc08b81f7040201c41f883990596014a035c09d0aa6360406c863f10fa1124026806b0936107206cc55301b603641d983bd053a17c419780bb01ae10e206dc09d0aa63604071816b0aa6063406d81250be2049c185833b0aee096c03280dd04e614246c38283052e) (ReplayFast.packedGroup 6 0x54311844910fa15b42bb804d1192126c010805b017a02ec2788e548007006c00a8029000602dc1b7834f072e00ac210802900d100ae01580290086005c0848015000602dc1b7801b069e0b8402683c306ae085402980210f0e02f405d80b1060a0aac27d85eb0b721bac3a0818c805700a402180170212005400180b706de006c1a785f50bda17ec375854900661cec2c08d810816108402683c3094e129404d82150cf21e6c1aa861709f5000e0148003005601242a7803c8093000c00b80290086042400d8057120601ac1e280fd060a0aac10a80bd0186163c27d85fb0a7601241ab406b802e015c0158029002a0ad402989470786056c0f7842100d3005c0848d8119aa143c20440358036010c00a803480af00ac01ec0d7017500d62c182f48057006c00b810903be049418581cb1ad100a6003803506e6000400b801b002a00a409287a313de00ac142817d0576024a015c029024e006c0008015024a1e8c2b78043006a00f400085fb012e0d5402684fb092a0aac0158078807b00a4093801b0002005409287a30ade27bc2c08017021200d4481837300b600f40ea8809060a024c29d89208053000401480f1020100a60af8043002e04240008035120600a4293805b050a025c27d804d0db2249409140298052015c00b8109002a000401a890306e617ec01e81d510120c14049853b020201263378638807b005c00d801501be157c0be85868053057c0218017002a00d41b9800100360bd42c1806700e6013443e81ef01be157c27882ab04be02f40148545186900d600080170036005406080bb06fa00d427b80071c7a116c1e283bd042a185c0b3834f024a068c0af843a806b001c00080170036010c00a80df042200d407887be806b030400d8015009a025c01a82bb00ce27bc3d64035809a0304021837d09f616840338126802f006c0218015006a000400b812b024e05740ab87a3056600f4102817905d60a9c05d837d1c7e26d427d80670b4e013201ec017025600d4093815d0036000400a81570f460cdc159804300a2297414980f100a60a9c0df4017802e00d42a4803d00a21084071403d807a1714092830b0af217ac00b80350002006c02181df0012001c6c083550982072c2cb8d6a807b00d4000803d0be616840038354807b00f4028803500d2025402480170086160c02d837d054e02cc1738178807b00d403480950092005c00080430b46393c01e858305e6278417840698092005c01a80010096013410785a3010a115a024c0350002010c2fa85fb050a025c0268007092a0d5402484fb017638fc43b4017806a01a42bb8017087a193200bc0690ada005c02d82ad06f901a601a801b002a049c1d6805780e6179a00bc0350012005400382e1000215b402d85b906fa0a9c00b804d00a2208c03381790c1604941c88070802f00d4004837d0b02005402182a70b72001c1708017009202540338053024a0e445268d888093012c01a82a702f205743ee8078806b006c021801500d201b4024804b009a083c10582f50b4601ac22b80570aee1ff40f781bf0206061c01a80bc80d7168c2f6843d0b05015e024804d00360054036804b04160bd42d18205041e01a422b857703de16e402b80ff02b202ec092824b01d5015e024804b00360054036820b001a01ac1da87e11c7a061c06e4049810e015c036801500360eb42d18049094201a40218a4f08ae1f3c04580bd0aa2207a043c05700920a4c250806d00d2006c02180150a120ab4043800b000a01ac1db80a2810f015c250808700060974051408780ae0124498800c80af01b400d8043002a01441e1820f04160bd402b80a30f5e17d42f685fb094a126c2c180870836002c30380990612362204cc069008606fc0c3863480af006c00a806d00a2082c17a83c300d2010c00180050ffa026c0108025004601ac17080bd017602c427d853d049a062c52780990e0e0e4402b40998d6a02641cf841a81331054306406d80da02640268023013902660368003013217a42d186ea8133108404c820500da1ff40028069008606fc15380b302561a14050c54901b5027604c806d00061ff403480430042009405e80bb016213ec29e818b0c6d026603680030096014424685510376008c04c80bd032202cc05886851c9d01b6034806d014217cc2fd8357013a1bac2c08457041e022c4c5804a813b02842fd83570be601b404e826b0096207c0c88e4f08fa179a050c06d010e02741358051091a016c2d385a3017a0984093409d81fa0a9c05d408780d2010c1aa86eb0b4213ec158887701760c1c71e406d80d2010c2f485eb0af2049c0ad85cf06aa179c27d8825018901a631082f300d201b40a780850bd615e409581270686056c26b80bb054e1ef2042c0850576016c05e80ff04650216226804d094a0452036c62105e60ff41b58343025615bc2bc83f907d61df41f440698c420bcc00d801505ea01a43908577035901a60ce80150c420bcc00d80430a460d3c17a83c70bda0d5c210838d0fc2152447a80da8037010c00d806900da021427a809d024a049c1a5833f010e160a04ec01500d2021404e815b057617fc0fe806d0792019204ec06d00d2006c02189d90a460cfc22c80878bda021c70c862112d20b0c40f408780da019400a83c8810b01a400a80bd01820c0c04280d712b2)) (q (ReplayFast.packedGroup 6 0x2b43cf8d8119ea1e7464b80731a26001c66a850f0ca636240378d2e80ff021c6c0808f00fe35f2047c559066a0da421184250b7a361c5ee8be1095e12c45e984c30b6a33d43f788130a1a03546ba82a51805021e0478d8301e6021c6be408f8c4615241608d4d0c7e15ec6c588431b0e223c6b482ff064a35d40388cd50242344c0488d88810f18fc43d8d87010b20f46c4407f895203cc30c81491b0101c6359807103e6362c03f8d850d7a35a43238a0701a2218c2b88d8708e6362203fc0071a2601c40f98d8b010e01fc31180031ad215242928d2e80e302146c080711b0e023c04a8d7d010e024c6c2409584a208c46c380711b01024e67a8093068e3602049c001192e1acc35e8a391ad2361c32384371b11021e0438d81011b18946c440878002325c67a80711b0e36241b185690e2e141c541899680e31adc00d8d6900e21adc00d8d6900021acc00388490d7a077c6c289d11afa12ec2f7805080e333d40008c970d66001c42486bd1a26077c6c28a390a96014200dcd8706263534038808506ce3354043801b011a362c359817b012a34bc6c3840301261d546c2882d06161f42046c7ab011a23f204ac0031409024e66a8d2f01ce050411e850f133d021e1b38d8b0d6609fc193830b1a5e01e43e88d1280e3000464b86b300e233d40438d7d000e344c4d984c10c2608ba043c07119ea000464b8a39010b344c03cc8bf1b1101c635982231afa0d1c3ab8d8480430eac0fe807100f235f431088511b1619540104079819a36140948a7c80e303346c281290006118453e8d7c80df1aac11787f119ea13040378c9700e2344c039c2511b0e26cc05a8d4d05060a2c4c48d7480df00040378cd480e322b42be8d810a92001c66a850f081901be41a84db09c21aac1fc83e907aa1d246c283a91962360428788b880d7134c26584c11afa360c6c486130d5608ba025c2d90a5d00ee02589ad007618f43078e5d1af500ee025806f0c1e00ec4d6863d02120b5c72e894500d6369c65c8db7116e36f2037c60f135a18f402588531cba36ea036c99b00cd01ae30781af000a00ec2ce80690cde0642025c04b008501a60d785cd0a8218ca025c04b021207fc0ef836311960a0c13682bf11ea087c0e48da280cf00240c98239076a0ada02bc1af11ea002c268404b88be0422024c1091a9900ee01d81091396362201dc96b0076010e1b18d88807718640178e390d46002422f81af0016079c103820d1d7a00ec1fd853500860fb4337821b1c821d3a021c3df016204ac20b8e41016500f60ba81a9032100d61858ac90e1900ce21888a8802f005c0198cf5196210c4254848f056222a2019c017085e32c200bc01719ea26f421080331ad207f40284033802e33d401989bd084216746c58d8712e235d4202801719ea00cc4de84210b3a362c2648d8712e235d430a81c30eaa12a41e9831d0c9600d466a823708f221ec504860b07821dba01accf5000e00046898107192e03bc46d8d89081e1dba019c01719ea00cc21089bc806706f46b480131aea187c2ce82f71b1500ae735828304de0c846b48161019636143b38d808053217c12886af08be2aac0d788530c8a3af44cd821907720adc163869f004b29a4319402399360fcc68b40218f2634ba00dc37306da0eea00accf5050e35d2001c0150036000c025848d0052008401180bb006615440928919014600941da8048804b008c00180bb0aa2012c019848d002a006c01481251232028c00387a2804700840148003091a0144025801b002a015c2d1805b0b8a0494434884d076e008c2a880490145008e01480150036015c001848d004201442d1805b0b8a049442683b7002e21a41b682b50aee042405e84f90db2115c0118001124a07044904023802a00a4001804b0042014402b848d0b46016c00d85c5024a213400b886906da0ad405e86d90aee13e422b83b70b1600940118920804300a40018051002e010c00a85f30bd60df402b8a4f088600f40108125006a02f427886830056248c2c5403580420494001803506f9008601e802900060df4025801700360054434836d109a0ad41db84f10b16008405e403d8052000c1be8057002e006c00a803d10e602f4434836d09e20ad202bc02900360054095836d05e900f62a1837d0172010c00b8015000600a40288a4f089221cc1b68183012500a600180510842005c08480290b020282014c127006604ac19b8003005200f400b800300a200cc00a84f907c60f7c15a830101c900ce001848d00a2012c06080bb06fa169c2a8805b02be056c05183c51c6500a60938003005200cc01ec0bd006b0c0c130403382560d0c19b812700061234028804b002e00542d3803300a60ad413284f100de016c22b85cf0bcd00ce00180510b4e010c1e282ab0b1613ec2f589228053049c00180670095000e00d801500060ecc014812b06860bd2014c017021200a42a480330842036a019c00300661714092830b0b7e170c2f585ed002e006c3f083b5002a013401a803d0176012401083568093000477d403d83be395436c870702120362019c0330be617d42d085a3006b02f4026802106aa001c1ab40338052005c00d800307660edc10a8035068618f4092815d073a030c01586a315e100ae1da83b3002e010c00a82b5037d00a600b801b00060ecc1db8215076a) (q (ReplayFast.packedGroup 6 0x6c6c180371a5e01860208d7d01ee008201bc03719ea1904010816114a635345328d7480ab005c05b4041806e33d4010801b1b06005c6c089bf1b0a01fc1238cb0806f006c6c180171b0200dc6be80410852109c65880931b09010600b8d81008234bc00d83351b05010602080371afa005c6c08003196210a4454404180420a9415883aa806f008400b816d0eb613e424e80370082000c6088127017a030415589588083006c6c180210eb6108400b80411b0100de00d8d8300421d6c21086b7002e360459281368043006c6c180171b02361c0108cb1116e35f401b84210856361402a803b1b16155c3a68a1480ab006c6c18d2f002e36046c38021196222dc6be8037085627f46c24037802e360400d8d83006e010619a8d2e806f006c6c18d87006e132c67a84c1008220841a58897024a02f4060839912ad010600b8d81003601046c14037802e360400d8d83006e01065928d8a806f006c6c180171b020cd4697834b151604aa010cd870036360c00b8d81004235f40138d2f000633d44de8427012a3612013c5bd1b01008600d8d831b0e005c6c080211aea093c6c585570b6e33d400180af1a5d00866c380e30036360c00b8d810c4207f44288d8b1db6132c67a80030109006e00b8d81004e094401b8cb10036008201bc027006e1acc0208621038a26241178cf505060a6c26082431bfa34ba020c0370d66005c6c0802700823614215805519ea2a1470f4055808236146a6802704a218046c34041804e034c01bcd75006e009c1288d870082182c30486af00c2353402a8cd5000208a40038c9719ea344c035807280c3009c128827a80ab015401380171b02036c0da88b908420ca46c24041804e018466a8001192e09446c38d75002e36040208d850856102c6c485491c3e12f44568cf5098214046894061802e360402a80411b0a036c45c40419016009e00b8d811afa009c6588041061a361a013c0611b0a009c6be80171b0226640104061804e005c6c0864100c232c4421802080c319040308041808233d46be84d3015501864218d86804f01e43598d7d002e36040138cd51a2629f46c28641140234bc5078cb106fe20b41018d8b061601843c9409b8fee15740214041813615246be8041196202ac2608a231b1102ae00b89351b01026e6be80411962005c0704041802e3604020802104261ea46a64041802e3604234801a804f35f400b80271b0a010404d80ab018e01c41e440c79b1636046c281ed0e3e361c2568d888157026c1e4807119ea005c6c08d8503da3b744cc8d86813736140208d8b002e36042138d4d013635d435987931a5e28043f1800711d6037a04dcd4d04ce005c6c08d890d56279c65883930041010600b81711b01009e47b8d88802f009c00b81f31b1601043238d8901360ae421b89670a92361c18585291b09026e00b80270c8e362419583aa802f005c0138d828083183c00b8027013601046bb86470155010600b80270136058402081308137183c013809b1c5902ae70a8d92802f009c00b402583560092013c0270211005e00b824f1b1602ac1a280c70c8e02246c384c7095e156c69740ab802e02ac38740c7802e35f43238613003338546c440179aea039c32380e30c2a1d7c0648cb1002e35f406580c703be07d40858c971346335434f81b11a5e124c67a8d891cba006200bc64701c603240738d85002e26f443d8cf51b0e251400c40e782c2038a064c421026a038c3238615019207fc340886703b2076c34e8481031e120a064c64701c618543af8421019235f4072ccb108623612071c0411a9903863fb8d8081bf00240e940dd8bc605fa06dc50f19a903660e6811881af184c18c40d182ee042204cc61f013103360048488818b186c0d940c382a60a8a05dc009050102e63538d86816f0cd46c040b39c16110c1bc85308163093c1e440ad807634ba050c99d19310266157847480c7089c2358e49036a16cc03140338eca3922013c8d10c2a191c0d9831708be06bc319814714d205da00cc1611b0a34bc6c58221010a32c40fa81fb013235d40f580190c4200cc6be4019832606841108cb101760c3c01380ed192e38f4003801919a9026615080bb01321f5411540998b1a0382042cd2f013236140428d81101e051447c409982c2186c6978d69013225e46ba409d8c7e026c57c40999322360c58284c10fbd02160428d8701320c2c191809c813302146c380bf1b060a4c0ef82b10c2a072c6b487a7139232c2042c55d0a52185419283231ad235d4443822a80eb360c03a80991ad101d66c18075126a360404283831b0d021604280759b06131c6c380751b06131c6c384c919ea19cc1d54085926a02146c04099813224d46c0863f071102762c28d74813313042638d87026e02646a6865d050612146c440998c1e004c04bc2f71ae9010e6c580431b0a100c04b8d6903ca10a420486870cb1025e6c084290816152404c80971b05026604c809b8d56362204ccd810eae10a46c2809914fa360a04cc40b0a92025e19a8b251a5e27a46c54095811e35f40498cf50992010c76d8d8a80ff0254374807e812b35d404b80951a99025e06681331ad20a0c02188831b1502566ba82131ad21adc049854d19e9024e001807f80fe34ba047c0431b16023c6c180f31b0212ac442408f9b16221426084530c32) (ReplayFast.packedGroup 6 0x329c0508017005632d401480c10062178c0f982f7198d00c60508017005632d44878cac805700a40608077010a099c00b82c1001207cc05b8031000602fc34d814d0eda00ac02e805512e6181c03185490bb212fa031c063017a3392031c1210161017600b8d9f19b2369469b87fb1b4101563048972805700ac0b18435015900c6060802900ee0014004803100aa15f402e848b06e2106430585c7097a11f423684dd131e148202ec02900aa01dc060800904ce00140f98085002e10f40318c9919b233dc07780d106162464051805d0cd2368202ec0050d4a08d44a1867d071a0e3c208805c80c700a402a857d148e0304014809d00ab00a403b800504ce0304004808503e60b0400b869b013601542a480630162048467280f9017b339c2948cea816302c46a3409b887a026a02ac02900ee0014060800900620d5c21080bd0982034c01480c100ee0014004803103e60f7402a8dc70c0e0ae2069c01707ba366205ec02900ee00140608009006202dc25e84b90c1609d429b8150816f00142b381970b1e12e204dc26703e6005c34d88c90832152402881df0396018e00b8cd9024234da018c443022a0d5c252804c805300a400b80770182018c6cc83a71b4500a603b80a10182018c1338031197600a40588cc6806301dc060809b001200c412883a701bd026e03b80c100c6002466f809b016e243c69d80d312e5026e031809b01b902de03b80090179018e00b80631b36005c03b80c1014232d40048cd9036a109c16b8d9e80c703040508063197a33143558a7d0dde330417b802f198d018e03b8009017a036c031835f016d036e03b80c10012034c27181ca81a70c8452385490afe10342358cea817b338436d890f102234f46e9857f148d02de060808504ce005c34d89730c12186c53e8de11a8227fc67240a18136028435780b701a6028403b80db017a03840c881df001239241af40e1835e01da05bc0a100ee036c08480b7017a03844ba87591b86112c6df40e180ee042405b8dc681bf008422f40db8136036c06ec6150c26355a06dc0a10d5e026c30a80d383e6279c6ac40c1821201da05ec0a1002e02f46cc807703e6366c21481b5044902f604d80171aa602de050807704ce00a2050c09b00ee021400b80bd1aa602dc0608cd901a609443108da101b633dc1458da30d5608bc00280a081b7026c00b80bd1aa602dc0608cd901a618843f88da281a7005c6cd87431b3103060048076816f005c05e80b71b3203046d1857d08062684511884b0197130431340c1802e02f405b8d990136354c1338d370d3609bc1418da30d5610fc6cf8627098212f42a48e09018233da05bc017017a026c6a9807704ce094406e8da10d36001405b866919ed02f605e80cb0136358c0698de10192379a069c1e50a3e072c6a3830b01a315f409540cb8136032c222892c819701dc17b8108817b01dc06580bd013601dc6b18de70d560e9c4f38dc88197374c04d8d59016201da04dc29100ef005c6b48077013607cc6c58321019635345c88cf5000634bc043847b0395032e00b8d6900ee07cc6c5861505ed02b62e78962813b178c4b9409b80ee32c400b8d6901360c840568d4d0396079404e8d84819318fc30d8b86815b005c6b487530642026e0f98d8a80ef03146c080771a9a02b404d40c7821635f204dc09b1a5e32c40638d8b00b235f418d8d88818f32c401d857f1b0a291c331409b9962062404d8d7c815b01dc6a680c51b0202b46c280c71a5e36243558a7d031235f2063c0771a9a03140018cf5018e362c19082f70cd2187c6c340c7818a360403b8d4d015a36143578a7d1afa18840378d88815b186c17b8d8b015a21bc0994077818a36240638d8b064237e45c8826f1b0e01dc67a40c784ce0d8c0c040c5802e35a205ec0b1021102de2748df7021e02f2042cd130212021468d80171a2a07cc69280b1835e185419640298c4200a2042cd13010a00246654085802e345411384550d76343a030c2170e9d015600b847712e501065078347196500de6a680711afa283c658402582a6336a00dc2cd0e36265a00bc017004a0584020808500360094020808503f6005c4688061006d010600b8041028e0092020c06100aa010400b802511a206544f0836d00a60ce415b4061802e00944688a1300aa018405880b700a608b447a40b780aa1d7401240b18496046a030c061002e0094509808501a207440098055035e067c15f8193050609b46d940ab82961314319408580aa009400b81910332075a03fc4070a2625ea03ccddf137e3742030c017004a234406281af16de146c251869e80ab18540124041802e00944658025054e0ab41588017004a234401bc053045a031422f88f505b60082015c795086a12fa012c109002d008600d8615035e1d3c26283951531006e30a802514d213140a5401780c234bc02a8d8b0036360c01080171b0200ac6a683c9068a1a9c1938be9053e00dc46f81730fb6335201bc283092100ae02a8d8b006e361400d8d83002e360401581fd0ece32c2015c021008235f473582af050618744f080131aea005c6c0801b1b0601546c58557005609bc658830b123e05cc0d24061802e360400d80611b05015602a80b11a99015632280371b0a006c6c18021002e36044c18cb108560154697834b150a04aa01bc0171b02)))) (q (q (ReplayFast.packedGroup 6 0xc7c6c18d7d004e25cc303861f10f6361a013c0031a5e005c6b480271b0e187c4bc4043802e35a40108d75001a35f40218d81008e0c2c190831f1b161a146974047800e00346be8075002e35a43318d848087001c0218d828043001c00680211b0235f46c180371962010e1a68042806f001c6c18d810006024c69785031b09009e0038d811afa360c45b8cb10006009c69740298c2a004c4468d871b1622dc2638b05006d00866c486ad002e35a44738d4d0c4a1af46c2400d801a00141ff816d1b0e008465880171ad200a46c48047027a35d2023c029004200340028cb1002e011c6b44029801a00146a6810b001b008400b800d0212232c14182a10096042400483d7047e117c0ef8029057e23d410f80511b3632d452f8c9880a300ac08440299c9200a2025c00d0212117c0ef800911960a8415682830042005c75a88f5057e00a472483cc805309b46cb400d8052003400b86131b122bb46c58d4d0c9e025c6b44029805235d40068d4d0c9e3622014c00d0052362c06280591a9900a601480171b120d8c6b48d8108963612006c021001a32c2014c0211961003600b8d691b1207843c6800d02f600a46c080af027635d43a9844b0642361401d8d8a801b184c6c48aed1b16014440b800d009635d2028c0070c262bb46c581e1033600b469780d700a23b241f484f507ee0d6c02d4051810615dc4f540478d5a071a014c0071b0500860108109000634bc01080470212184c16380291b02274c2218356808f008408480031a5e001c30980570bd617a40108109005236042218e0b08e210642608549095e360a014c0070c26008408481491b05008600180170c420bcc163811f0c5a0a3402b85e900520024465845f013e0ac44db85bb004206bc2f4862105b61e0447a873f073202ac11e80470d521d2c0748708808f001c32480a915561bc42e94029800e188402b85eb0bd2047c179828d0c5a0b1c00180d91b0e042c24b80551b16362432787810052224c0598e0b0c161304023800d08e20f2c380870b0c5e014475e4057858e020415d89c480ab3624085811f0c420bcc146862d058e000c354877f01ae01544e28081008e0d5202ac6a90efe0aec02380d909ea125c26082410216361c08f801700ae16fc3a58e4500aa172202bc6a90efe011c06c8d871d3601563858e3d00a30a0c36240478a320aa2014c007002e053405487d9005201646958d6d06460f6a014c0070fb202a400b8d65002e05340148a630eaa35e2020cd6919ee00f63eb81088073004c6c340379a5e000c658402986420c946964025859e1bcc37f401d877e082c2c54007800e007400580290212117c00481df1c92009200ec007007a005c05d8054800f005c6b48d890072005c01b8d75005222b40038041008e15f402e86490656104c0328e490039011e0208007006e00e400b869b1b0a198c6584041800e00dc6ba80290d1222b43558039002e010430982c714560dd43244041806e35d401480070d56145c34480470082005c1e780030d3609c415f807f006e35d401488ad0006001c34485a10b121aac28b804700b610f400b869b15920142023c5eb0a7a1e3c38082dd0f05001e01b8d75005222b42a4857b1b02001c40a835e808322b428b873d074900de01c82671b0a01046c380370026353403886cd004900de01c80411b0e09446be86111b0a099c65880e503ca39240128057006e0f746c084c103e6011a02bc8bf007209446be8d8501961b92020c8bf1a2600e46c2826700ae32c40f280411a9a18544738cf51c9200940008c9700d6189c0398d7c808300e46c28cb103ca017c6be804101ca36041ee84c111fa16442be8d8b0a5a072a02fc6ab1112145467a40578072361435580570d7a353202bc0391b0a18544c4829b070a055416a811d1b15007600e8cd4807b005c6d1403980ae00f402f8403007202ec359860f0016183403682c91322044c0d780610e9e197c493406d8212015a030c03910a60e0201ec10900721acc1e0861b0592235401e405f8072017c03080cd1ba10186096803880bf018402f8d3c80c3005c01c885300be366c6e9832500121b6c061405f8c7e0a44004803900ca1acc555405780ae35346c480171ad2214c6c5803900be32c403881530122344c0308d8113fe1aec69740619b1218fc4d080871a5d017e02b8d4d002e35a401c86b3038d015e6c480390c36264467a88bf1a2601846c081431b0e015c658886b1afa22ac0378989192e34bc141805e80af362430d80390286361c45f8d13132233d43168133105e35f4141805680c3023401c4057943e325a01cc061007235d401488ad0a920f9402b40618072362202bc60f00722e1c31f8d808073042400b803900ab01546cb403980aa36cc02a86ab0192002c0028dab1936015c6d88039099a0b6c01540398072369c68b8cfb13ce134c3f28cb680af1aac57c82450a1500e602b803910a6005c0308d8b1ad2023c40b8cb080c335d402bc291007301dc08483a7007201dc084862d0c32094400b81af08be23d40c9820700da0cc415380610f3d00e60428077021218b430c8251002e069c56b81af08be015c3a78039042e1e7a042c00b00ef186442980171aea3534031cd8b05ee35a202ec007005101560058028806319641f784e6805723d4367845e805301dc00480a10056) (q (ReplayFast.packedGroup 6 0xc41ec4005800e06bc000808b0016372c6ea8dc1084e1854004809f08be077c0028659009a1a64034400b800e003c0058d83035e004475e80571b59002e0078001001636040d780111d7a015c6d5400b801600546ba8013080a361c00d8d8b142e0a3419e8d8880370f9c017400b801e001400480110016005400d80188017002c00881af1d7a0a0c00780511a2d006e64d803319b500463168013008d003e00b8d69002a00f46cb4001802e003c00080130069000600a800f003a004c00d80110002369c1c583ef1b6606bc5b74001802a003c00e80130012336c0058d170806000464d80330035007600a800f002635d200dc015001a003c0098cfa8023001c008400f800e003c008cd83002a010a007c01b003a004400784030002005c00a80191b62365c69c84cb095e002c2a48a47004500760038021003600442018001002e003400a8db11b2e36bc6d386fd0012189c0d78cb7005636cc00e80248043004431f80151b620cc443d8da68033003400c401b80420046201800105de004430a80371b0e362447386250d5a09e46c283c10036014c0dc82c5002e35a46588cf50cc62a542db4037802e02ec0d7800b1bc6368c6518b3d1a46342c01582bf0b6e033c2a4813f024d00460078d2f01763512007c007001e004400980151b59004600781110806000400b80110042010401b8015001a1e2467d869b0016008a020c0110082011600a8da680830034008800f002a200c67d8a7b1b69006600a8cfa8023004c007c0110032001c008800f0082360a007c00f002201143b082ef1b150116007801108ba1d8405d8de6807b02ec6d14011800e011400783d3080600040068015063a22846d68d75193600f432b83ef035e027c0a585f7002100f600a80091ae9003e007803d008b00546d8403d801e00666c380bb1bc5003e003803d001a00646808dc1001e37243218015075e369a00cc4030002011400c80210012012c00a8c9b1b5e33ec66d800f1b6a0af465b81e5025e1262025c0171b2e01ec67b40198c4201140238cf5001e00646c540478176037a022c007002e360c6ce8d050bfa010e6d680418176376201ec00d000e186c08880411b820d7401e40418082010c003861b06b9010e020861b0c7e39746e34041822200f468084cb160a372201ec00704d100de00b8035802a365a017c00d19e9008600a8d74801f156c2db4001800e003c0028d811b0635f400a8d7500023534009861506c2361c3bd8283005e362c2ef8d84800300140008d81001a33d400b8d6919aa00546ba80211b0e00bc47d8d84805f00140464021802e35a4044863f090d003e00080051b020ec400b89d300ca00140078d6917ba2f840108cb08033190c00c401f9db628845924015802a04240d78615003e23d415f8a9a803f005400b8267001a007c0178109035e185400b845f1336094c033401f802a005c6d1805b02110056003801f001a33d46c18d7d099200546978035007636144df87e91b0100d601e8d8b006e35340068cf5051600d46c3403d9b16005c4418d68806f005c6b48321001a2e4467a40358c3e005c0314015800e003467a8d83003e35f42648859000e007c6be8d83001a33d41338035002a0a2c6a68d87100636044df88091b0900d600b83a31ad1007e0038d83003e361c0068cf5006a15242db4035803e099c00b8d69001a361c67a828b1106362c1d18d2f007614cc01a812a803f003467a8007018a00dc6c588090d4600346c485330e2e0fd404c8a8d192e119413181a103720fbc029801f0efe0d4c6894037818a00dc6a68315102e36140478cb0806f0164062402f821206bc0058259059e0b6c46582af05c6117a010cc2d0cba1d4c4d482ed06b20dec314400d800e012c010810902f6011c006803d1b5a1c544bc400d808e008402080090096010c01b800d00aa00f465b8c9b1b66336c03e802f008a36ba017c1090c3600bc41e8db50ec236c2006c04b008e0084084804302f6003418f804f197625cc331890c809f001c02580d50042011c18f8041021225cc303861f001617741c44047800e00840258017001a36746cc803d009e365a020c0070096008400b800d014e011c0208d971b3a3664027c0d50271011e003804b004204240bd8047007a36b438a831f035e2b32023c04700860084084804f00aa00f465b8db3116e24d46d884c10511013e0258043004200340278cbb01aa2982027c04b063e011c2ac8021021205ec0068c0d009e24344b9404f84aa012a023c007009600346df8dcb007a36ac06a80471a35012e0108043009e017408488cb05620ab4141845f002e09b40258007002e0424136826f057e23d40158eb51b3a368401d8a9f098e369439584ae80bb013c0108109002e00346cc805b9196015e1418051821209b415f802a807b00f401040438042042400188cb0542010c69c80510087008408488cb0506005c006804f07463664010810911960a0c027800b002e010c00380210212232c141804f0746005c6ce404f8042042400488cb0542005c22f81df009e365a02ac0210212232c150800d1b4d014600180210212232c141801704da012e15f802b1a6d011e0058020808703541d18d14806f0014010c017004200346be8d691aea010c65880031a5e011c6a68037010e11ec28f4047800e005c6b480031a5e) (ReplayFast.packedGroup 4 0x1476e8d86800b1a9c35e4001800a00040048015196d00260028001196202ec6624001800e000400a80090016003c6e58dad085206bc59e8d050cd6004c6eb400f8016004405d800f001a342a008c019001f002400784c9126a0022007c00b002a00046d580bb1ba1002e0038009002a00046c08d831aea22dc01c4009801200bc0038011001200540078d750026361c6c180011b02002c00d8d2f0ab228f42ea8e0903d2362a00dc29507ce362a005c0090016325c00780011b02147466a4011800e00240058c97002a35d46be80131b0e18846c180011b020bec4748cf50506132c05a8d13007e175469783490036362a005c0c700130054004800b0176371a005c0bb0592001400780170c42004c0d7845f0e9e3af412f80a505a200aa004c007001600046d68dab1b4e00241a68db48013001c0008dab1b5a002401d8d390b7a1362005c0070012186c00080151b5a36ac1698007000236ac6d680090076007c6da4009801600540008dab000a32dc2158d7500122a44204400b802a36ba002c0070002002c0028d811b0635f404a8d85137e33d401480271ae90016005800f000206bc22f808b000a004401586f300f2371a008c00100220034681401188be077c0d7808b003a00440068d06803b18540c9800b1a020a840224011884e))) (q (ReplayFast.packedGroup 2 0x1600081091b02000c6c580070c8600040848d83001a257c67a4003800204246c080151aea000c0468d848007000408480031afa00546ba80070002042400b8d690092078c3258d83001a33d42648edd160a361c6978d890f8213fa001c0010212005c6b480151aea01240478d8503c600b4697800319ea) (q (ReplayFast.packedGroup 1 0x1240018d83012a36140f18005801a005467a8d75030a212414780b8800700040848017009235a46c080031b1600146be808f0aea36146c388fb005d) (ReplayFast.packedGroup 0 0x80490212000c65880171ad207840024003800e000408480171ad2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37548 : (runProg 6 (evenMask 217) (s37548,get4 s37548 0) p37548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h78 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s37548 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3660,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1129,Z5561,Z1129,Z1129⟩,⟨(R Z1866 u99 99),Z6462,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u112 Z2484 112)⟩,⟨⟨Z357,Z4799,Z357,Z357⟩,⟨(R (R Z1306 u73 73) u81 81),Z5810,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z6686,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2785⟩,⟨⟨Z605,(R Z5071 u78 78),Z605,Z605⟩,⟨(R u96 Z1450 96),(R Z6052 u19 19),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2186,(R (R Z7248 u35 35) u99 99),Z2186,Z2186⟩,(R Z3046 u115 115)⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5258,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1577 32),(R Z6288 u59 59),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,(R (R (R Z7597 u19 19) u35 35) u99 99),Z2341,Z2341⟩,Z3256⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3761,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1151,Z5623,Z1151,Z1151⟩,⟨Z1924,Z6516,Z1924,Z1924⟩,(R u113 Z2558 113)⟩,⟨⟨Z403,Z4900,Z403,Z403⟩,⟨Z1341,Z5851,Z1341,Z1341⟩,⟨(R u112 Z2071 112),(R (R Z6853 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z5127 u78 78),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1484,Z6100,Z1484,Z1484⟩,⟨(R Z2240 u99 99),(R (R Z7367 u35 35) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3094⟩,⟨⟨Z989,Z5293,Z989,Z989⟩,⟨(R u32 Z1628 32),Z6322,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),(R (R Z7657 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3863,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1206 32),Z5697,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1956,(R (R Z6570 u35 35) u99 99),Z1956,Z1956⟩,(R u113 Z2714 113)⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z4955,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1363,Z5923,Z1363,Z1363⟩,⟨Z2136,(R (R Z7004 u35 35) u99 99),Z2136,Z2136⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z735,(R Z5167 u78 78),Z735,Z735⟩,⟨Z1507,Z6142,Z1507,Z1507⟩,⟨(R u112 Z2285 112),(R (R Z7456 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3147⟩,⟨⟨Z1036,Z5422,Z1036,Z1036⟩,⟨(R u96 Z1650 96),(R (R Z6368 u35 35) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),(R (R Z7734 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3455⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4737,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1244 96),Z5744,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1976,Z6602,Z1976,Z1976⟩,Z2768⟩,⟨⟨Z548,Z5055,Z548,Z548⟩,⟨Z1407,Z6018,Z1407,Z1407⟩,⟨Z2167,(R (R Z7137 u35 35) u99 99),Z2167,Z2167⟩,Z2992⟩,⟨⟨Z771,Z5217,Z771,Z771⟩,⟨(R u32 Z1530 32),Z6206,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2317,(R (R (R Z7537 u35 35) u59 59) u99 99),Z2317,Z2317⟩,Z3181⟩,⟨⟨Z1101,Z5486,Z1101,Z1101⟩,⟨Z1750,(R (R (R Z6415 u19 19) u35 35) u99 99),Z1750,Z1750⟩,⟨(R u48 Z2466 48),(R (R Z7790 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3679,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1137,Z5570,Z1137,Z1137⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6482,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2508 113)⟩,⟨⟨Z372,Z4817,Z372,Z372⟩,⟨Z1316,Z5828,Z1316,Z1316⟩,⟨(R u48 Z2041 48),(R Z6710 u59 59),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u55 (R u51 Z2794 51) 55)⟩,⟨⟨Z613,(R Z5089 u78 78),Z613,Z613⟩,⟨(R u96 Z1458 96),Z6062,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,(R (R Z7262 u35 35) u99 99),Z2193,Z2193⟩,(R Z3051 u115 115)⟩,⟨⟨Z922,Z5262,Z922,Z922⟩,⟨(R u32 Z1582 32),(R Z6298 u19 19),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,(R (R (R (R Z7603 u19 19) u35 35) u59 59) u99 99),Z2345,Z2345⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3826,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1175,Z5636,Z1175,Z1175⟩,⟨Z1931,Z6532,Z1931,Z1931⟩,(R u116 Z2671 116)⟩,⟨⟨Z471,(R Z4906 u78 78),Z471,Z471⟩,⟨Z1348,Z5864,Z1348,Z1348⟩,⟨Z2083,(R (R Z6908 u35 35) u99 99),Z2083,Z2083⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z5139 u78 78),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1489,Z6114,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R Z7409 u59 59),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3109⟩,⟨⟨Z1016,Z5304,Z1016,Z1016⟩,⟨(R u32 Z1636 32),Z6338,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z7690,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3394⟩⟩,⟨⟨⟨Z289,Z3875,Z289,Z289⟩,⟨(R u32 Z1215 32),Z5707,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1960,(R (R Z6582 u35 35) u99 99),Z1960,Z1960⟩,(R Z2731 u119 119)⟩,⟨⟨Z519,Z4984,Z519,Z519⟩,⟨Z1388,Z5956,Z1388,Z1388⟩,⟨Z2145,(R (R Z7044 u35 35) u99 99),Z2145,Z2145⟩,Z2975⟩,⟨⟨Z739,(R Z5182 u78 78),Z739,Z739⟩,⟨Z1511,Z6160,Z1511,Z1511⟩,⟨Z2295,(R Z7486 u59 59),Z2295,Z2295⟩,Z3153⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5436,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1654 96),Z6384,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R (R Z7740 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4751 u78 78),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1255,Z5748,Z1255,Z1255⟩,⟨Z1992,Z6620,Z1992,Z1992⟩,Z2773⟩,⟨⟨(R u67 Z558 67),(R Z5059 u78 78),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1419 32),Z6026,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,(R (R (R Z7143 u35 35) u59 59) u99 99),Z2171,Z2171⟩,Z2996⟩,⟨⟨Z775,Z5227,Z775,Z775⟩,⟨(R u32 Z1534 32),(R Z6226 u59 59),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R (R (R Z7569 u19 19) u35 35) u99 99),Z2327,Z2327⟩,Z3191⟩,⟨⟨Z1108,Z5499,Z1108,Z1108⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6432 u19 19),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2472 112),Z3614⟩⟩⟩,⟨⟨⟨⟨Z158,Z3715,Z158,Z158⟩,⟨Z1141,Z5582,Z1141,Z1141⟩,⟨Z1900,Z6492,Z1900,Z1900⟩,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z379,Z4848,Z379,Z379⟩,⟨Z1330,Z5833,Z1330,Z1330⟩,⟨(R u48 Z2048 48),(R (R Z6770 u35 35) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u55 (R u51 Z2804 51) 55)⟩,⟨⟨Z618,(R Z5097 u78 78),Z618,Z618⟩,⟨Z1474,Z6074,Z1474,Z1474⟩,⟨Z2219,(R (R Z7311 u35 35) u99 99),Z2219,Z2219⟩,(R Z3075 u59 59)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5266,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1602 96),Z6308,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),(R Z7613 u19 19),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,⟨Z1188,Z5649,Z1188,Z1188⟩,⟨Z1943,Z6542,Z1943,Z1943⟩,(R u116 (R Z2675 u115 115) 116)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4923,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1353,Z5870,Z1353,Z1353⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R Z6962 u19 19) u35 35) u99 99),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R u113 Z2937 113)⟩,⟨⟨Z677,(R Z5143 u78 78),Z677,Z677⟩,⟨Z1499,Z6126,Z1499,Z1499⟩,⟨(R u48 Z2261 48),(R Z7415 u19 19),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R u116 Z1022 116),Z5309,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u32 Z1642 32),Z6348,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R (R Z7702 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3433⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z3879,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u32 Z1221 32),Z5724,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1968,(R (R Z6591 u35 35) u99 99),Z1968,Z1968⟩,Z2750⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5007,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1397,(R (R Z5993 u35 35) u99 99),Z1397,Z1397⟩,⟨Z2155,(R Z7080 u59 59),Z2155,Z2155⟩,Z2982⟩,⟨⟨Z747,(R Z5186 u78 78),Z747,Z747⟩,⟨Z1515,(R Z6182 u19 19),Z1515,Z1515⟩,⟨Z2308,(R Z7496 u19 19),Z2308,Z2308⟩,Z3157⟩,⟨⟨Z1072,Z5459,Z1072,Z1072⟩,⟨(R u96 Z1658 96),Z6398,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7774 u35 35) u59 59) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z4761 u78 78),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5760,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2007,Z6642,Z2007,Z2007⟩,Z2777⟩,⟨⟨Z568,(R Z5063 u78 78),Z568,Z568⟩,⟨(R u32 Z1426 32),Z6036,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,(R (R Z7193 u35 35) u99 99),Z2178,Z2178⟩,Z3028⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5236,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1549 96),Z6246,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,(R Z7577 u19 19),Z2332,Z2332⟩,Z3207⟩,⟨⟨Z1119,Z5505,Z1119,Z1119⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6448 u19 19),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u112 Z2476 112),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3739,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1145,Z5592,Z1145,Z1145⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6500 u35 35) u99 99),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2554 113)⟩,⟨⟨Z391,Z4875,Z391,Z391⟩,⟨Z1337,Z5842,Z1337,Z1337⟩,⟨(R u112 Z2064 112),(R (R Z6820 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2840⟩,⟨⟨Z634,(R Z5107 u78 78),Z634,Z634⟩,⟨Z1479,Z6090,Z1479,Z1479⟩,⟨Z2234,(R (R Z7353 u35 35) u99 99),Z2234,Z2234⟩,(R u116 Z3086 116)⟩,⟨⟨(R u67 Z968 67),Z5280,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1606 96),(R (R Z6315 u35 35) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),(R (R Z7643 u35 35) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3331⟩⟩,⟨⟨⟨Z261,Z3859,Z261,Z261⟩,⟨(R Z1198 u119 119),Z5671,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1951,Z6560,Z1951,Z1951⟩,(R u116 (R Z2679 u115 115) 116)⟩,⟨⟨Z501,Z4929,Z501,Z501⟩,⟨Z1357,Z5887,Z1357,Z1357⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6990 u59 59),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2958⟩,⟨⟨Z694,(R Z5147 u78 78),Z694,Z694⟩,⟨Z1503,(R (R Z6134 u35 35) u99 99),Z1503,Z1503⟩,⟨(R u112 Z2275 112),(R (R Z7435 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3139⟩,⟨⟨(R u116 Z1028 116),Z5368,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1646 96),Z6356,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z7715,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3439⟩⟩,⟨⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R u96 Z1236 96),Z5731,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1972,(R (R (R Z6596 u35 35) u59 59) u99 99),Z1972,Z1972⟩,(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨⟨Z544,Z5028,Z544,Z544⟩,⟨Z1402,Z5998,Z1402,Z1402⟩,⟨Z2162,(R (R Z7109 u35 35) u99 99),Z2162,Z2162⟩,Z2988⟩,⟨⟨Z762,Z5203,Z762,Z762⟩,⟨(R u32 Z1520 32),Z6190,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,(R (R Z7531 u35 35) u99 99),Z2313,Z2313⟩,Z3176⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5473,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6410 u19 19),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2458 48),(R (R (R Z7780 u35 35) u59 59) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3533⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4775,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5795,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6650,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,Z2781⟩,⟨⟨Z591,(R Z5067 u78 78),Z591,Z591⟩,⟨(R u96 Z1440 96),Z6044,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,Z7238,Z2182,Z2182⟩,Z3035⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5246,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1573 32),(R (R Z6260 u35 35) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2337,(R Z7583 u19 19),Z2337,Z2337⟩,(R u55 Z3226 55)⟩,⟨⟨Z1125,Z5538,Z1125,Z1125⟩,⟨Z1857,(R (R Z6457 u35 35) u99 99),Z1857,Z1857⟩,(R u112 Z2480 112),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3672,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1131,Z5562,Z1131,Z1131⟩,⟨Z1871,Z6468,Z1871,Z1871⟩,(R u112 Z2485 112)⟩,⟨⟨Z359,Z4802,Z359,Z359⟩,⟨Z1307,Z5813,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z6688,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2786⟩,⟨⟨Z606,(R Z5072 u78 78),Z606,Z606⟩,⟨(R u96 Z1451 96),Z6054,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2187,(R (R Z7257 u35 35) u99 99),Z2187,Z2187⟩,(R Z3047 u115 115)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5259,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1578 32),Z6290,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,(R (R (R Z7598 u19 19) u35 35) u99 99),Z2342,Z2342⟩,(R Z3261 u119 119)⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3762,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1162,Z5624,Z1162,Z1162⟩,⟨Z1925,Z6524,Z1925,Z1925⟩,(R u116 Z2666 116)⟩,⟨⟨Z404,Z4902,Z404,Z404⟩,⟨Z1342,Z5859,Z1342,Z1342⟩,⟨(R u112 Z2073 112),(R (R (R Z6854 u35 35) u59 59) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u113 Z2924 113)⟩,⟨⟨Z660,(R Z5133 u78 78),Z660,Z660⟩,⟨Z1485,Z6102,Z1485,Z1485⟩,⟨(R u48 Z2243 48),(R (R (R Z7368 u35 35) u59 59) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3101⟩,⟨⟨Z1003,Z5297,Z1003,Z1003⟩,⟨(R u32 Z1629 32),Z6324,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7658 u35 35) u59 59) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3864,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),Z5701,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1957,(R (R Z6572 u35 35) u99 99),Z1957,Z1957⟩,(R u113 Z2724 113)⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z4957,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1372,Z5943,Z1372,Z1372⟩,⟨Z2138,(R (R Z7006 u35 35) u99 99),Z2138,Z2138⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z736,(R Z5173 u78 78),Z736,Z736⟩,⟨Z1508,Z6150,Z1508,Z1508⟩,⟨(R u112 Z2286 112),(R (R Z7458 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3150⟩,⟨⟨Z1042,Z5423,Z1042,Z1042⟩,⟨(R u96 Z1651 96),Z6370,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),(R (R Z7736 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3456⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4742,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1245 96),Z5745,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z6604,Z1977,Z1977⟩,Z2769⟩,⟨⟨(R u67 Z555 67),Z5056,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1409,Z6020,Z1409,Z1409⟩,⟨Z2168,(R (R Z7138 u35 35) u99 99),Z2168,Z2168⟩,Z2993⟩,⟨⟨Z772,Z5220,Z772,Z772⟩,⟨(R u32 Z1531 32),Z6214,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2318,(R (R Z7538 u35 35) u99 99),Z2318,Z2318⟩,Z3182⟩,⟨⟨Z1102,Z5487,Z1102,Z1102⟩,⟨Z1755,(R (R (R Z6416 u19 19) u35 35) u99 99),Z1755,Z1755⟩,⟨(R u48 Z2467 48),(R (R (R Z7794 u35 35) u59 59) u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3680,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1138,Z5577,Z1138,Z1138⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6484,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2515 113)⟩,⟨⟨Z374,Z4818,Z374,Z374⟩,⟨Z1317,Z5829,Z1317,Z1317⟩,⟨(R u48 Z2044 48),(R (R Z6722 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u55 Z2795 55)⟩,⟨⟨Z614,(R Z5091 u78 78),Z614,Z614⟩,⟨Z1466,(R (R Z6066 u35 35) u99 99),Z1466,Z1466⟩,⟨Z2202,(R (R (R Z7263 u35 35) u59 59) u99 99),Z2202,Z2202⟩,Z3052⟩,⟨⟨Z927,Z5263,Z927,Z927⟩,⟨(R u96 Z1599 96),Z6302,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2346,(R (R (R Z7604 u19 19) u35 35) u99 99),Z2346,Z2346⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3827,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1177,Z5637,Z1177,Z1177⟩,⟨Z1934,(R (R Z6534 u35 35) u99 99),Z1934,Z1934⟩,(R u116 Z2672 116)⟩,⟨⟨Z472,(R Z4910 u78 78),Z472,Z472⟩,⟨Z1349,Z5865,Z1349,Z1349⟩,⟨Z2084,(R (R Z6923 u35 35) u99 99),Z2084,Z2084⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R Z5140 u78 78),(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨Z1490,(R Z6118 u19 19),Z1490,Z1490⟩,⟨(R u48 Z2255 48),(R Z7411 u19 19),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3115⟩,⟨⟨Z1017,Z5305,Z1017,Z1017⟩,⟨(R u32 Z1638 32),Z6340,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),(R (R Z7697 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3395⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z3876,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R u32 Z1216 32),Z5712,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1962,(R (R Z6584 u35 35) u99 99),Z1962,Z1962⟩,Z2734⟩,⟨⟨Z522,Z4985,Z522,Z522⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨Z2146,(R (R Z7059 u35 35) u99 99),Z2146,Z2146⟩,Z2976⟩,⟨⟨Z740,(R Z5183 u78 78),Z740,Z740⟩,⟨Z1512,Z6166,Z1512,Z1512⟩,⟨Z2302,(R Z7491 u19 19),Z2302,Z2302⟩,Z3154⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5453,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1655 96),Z6390,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),(R (R Z7769 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4754 u78 78),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5749,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u55 Z1993 55),(R Z6622 u59 59),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2774⟩,⟨⟨(R Z561 u73 73),(R Z5060 u78 78),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1420 32),Z6030,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,(R (R Z7144 u35 35) u99 99),Z2172,Z2172⟩,Z2997⟩,⟨⟨Z777,Z5230,Z777,Z777⟩,⟨(R u32 Z1535 32),Z6230,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,(R Z7571 u19 19),Z2328,Z2328⟩,Z3202⟩,⟨⟨Z1112,Z5501,Z1112,Z1112⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6440 u19 19),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2473 112),Z3615⟩⟩⟩,⟨⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z1142,Z5583,Z1142,Z1142⟩,⟨Z1905,Z6494,Z1905,Z1905⟩,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z380,Z4854,Z380,Z380⟩,⟨Z1333,Z5834,Z1333,Z1333⟩,⟨(R u48 Z2050 48),(R (R Z6784 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u55 (R u51 Z2805 51) 55)⟩,⟨⟨Z621,(R Z5100 u78 78),Z621,Z621⟩,⟨Z1475,Z6076,Z1475,Z1475⟩,⟨Z2227,(R (R (R Z7323 u19 19) u35 35) u99 99),Z2227,Z2227⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5267,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1603 96),Z6310,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R (R Z7616 u19 19) u59 59),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z187,Z3831,Z187,Z187⟩,⟨Z1195,Z5658,Z1195,Z1195⟩,⟨Z1945,Z6550,Z1945,Z1945⟩,(R u116 (R Z2676 u115 115) 116)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4924,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1354,Z5871,Z1354,Z1354⟩,⟨Z2110,(R Z6966 u19 19),Z2110,Z2110⟩,(R u113 Z2939 113)⟩,⟨⟨Z678,(R Z5144 u78 78),Z678,Z678⟩,⟨Z1500,Z6128,Z1500,Z1500⟩,⟨(R u112 Z2269 112),(R Z7416 u19 19),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R u116 Z1024 116),Z5311,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1643 96),(R Z6350 u19 19),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7703 u35 35) u59 59) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z3880,(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,⟨(R u96 Z1229 96),Z5727,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1969,(R (R Z6592 u35 35) u99 99),Z1969,Z1969⟩,Z2754⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5014,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1398,(R (R Z5994 u35 35) u99 99),Z1398,Z1398⟩,⟨Z2156,(R (R Z7086 u35 35) u99 99),Z2156,Z2156⟩,Z2983⟩,⟨⟨Z748,(R Z5189 u78 78),Z748,Z748⟩,⟨Z1516,(R Z6184 u19 19),Z1516,Z1516⟩,⟨Z2310,(R (R Z7503 u35 35) u99 99),Z2310,Z2310⟩,Z3158⟩,⟨⟨Z1077,Z5460,Z1077,Z1077⟩,⟨Z1712,Z6400,Z1712,Z1712⟩,⟨Z2453,(R (R Z7775 u35 35) u99 99),Z2453,Z2453⟩,Z3515⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4763 u78 78),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1281,Z5785,Z1281,Z1281⟩,⟨Z2018,Z6644,Z2018,Z2018⟩,Z2778⟩,⟨⟨Z586,(R Z5064 u78 78),Z586,Z586⟩,⟨(R u32 Z1430 32),Z6038,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,(R (R Z7206 u35 35) u99 99),Z2179,Z2179⟩,Z3029⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5239,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1556 96),Z6248,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,(R Z7578 u19 19),Z2334,Z2334⟩,Z3208⟩,⟨⟨Z1121,Z5508,Z1121,Z1121⟩,⟨(R (R Z1843 u35 35) u52 52),Z6450,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,(R u112 Z2477 112),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3758,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1146,Z5597,Z1146,Z1146⟩,⟨(R (R Z1920 u69 69) u97 97),Z6502,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2555 113)⟩,⟨⟨Z392,Z4878,Z392,Z392⟩,⟨Z1338,Z5846,Z1338,Z1338⟩,⟨(R u112 Z2065 112),(R (R Z6830 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2866 u52 52)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R Z5110 u78 78),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1480,Z6092,Z1480,Z1480⟩,⟨(R Z2236 u99 99),(R (R Z7362 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u116 Z3087 116)⟩,⟨⟨(R u67 Z970 67),Z5284,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1607 96),(R (R Z6316 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R (R Z7652 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3333⟩⟩,⟨⟨⟨Z262,Z3860,Z262,Z262⟩,⟨(R Z1199 u119 119),Z5679,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1953,(R Z6564 u59 59),Z1953,Z1953⟩,(R u116 Z2680 116)⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z4932,(R (R (R Z506 u66 66) u73 73) u78 78),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1358,Z5907,Z1358,Z1358⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6992 u35 35) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2959⟩,⟨⟨Z695,(R Z5152 u78 78),Z695,Z695⟩,⟨Z1504,(R (R Z6135 u35 35) u99 99),Z1504,Z1504⟩,⟨(R u112 Z2279 112),(R (R Z7444 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3141⟩,⟨⟨Z1029,Z5375,Z1029,Z1029⟩,⟨(R u96 Z1647 96),Z6358,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R Z7716 u59 59),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3451⟩⟩,⟨⟨⟨Z310,(R Z4733 u78 78),Z310,Z310⟩,⟨(R u96 Z1238 96),Z5733,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1973,(R (R Z6597 u35 35) u99 99),Z1973,Z1973⟩,(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨⟨Z545,Z5040,Z545,Z545⟩,⟨Z1404,Z6002,Z1404,Z1404⟩,⟨Z2164,(R (R Z7119 u35 35) u99 99),Z2164,Z2164⟩,Z2989⟩,⟨⟨Z763,Z5207,Z763,Z763⟩,⟨(R u32 Z1521 32),Z6194,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R (R Z7532 u35 35) u99 99),Z2314,Z2314⟩,Z3177⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5476,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6412 u19 19),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2461 48),(R (R Z7781 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3534⟩⟩,⟨⟨⟨Z353,Z4779,Z353,Z353⟩,⟨(R Z1302 u81 81),Z5801,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2027 u119 119),Z6652,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2782⟩,⟨⟨Z593,(R Z5068 u78 78),Z593,Z593⟩,⟨(R u96 Z1444 96),Z6046,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,(R (R Z7239 u35 35) u99 99),Z2183,Z2183⟩,Z3037⟩,⟨⟨Z883,Z5247,Z883,Z883⟩,⟨(R u32 Z1574 32),Z6274,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R (R Z7586 u19 19) u59 59),Z2338,Z2338⟩,(R Z3234 u59 59)⟩,⟨⟨Z1126,Z5540,Z1126,Z1126⟩,⟨(R u116 Z1858 116),(R (R Z6458 u35 35) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u112 Z2481 112),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3675,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1133,Z5564,Z1133,Z1133⟩,⟨Z1873,Z6474,Z1873,Z1873⟩,(R u112 Z2487 112)⟩,⟨⟨Z360,Z4805,Z360,Z360⟩,⟨Z1309,Z5815,Z1309,Z1309⟩,⟨(R u48 Z2038 48),(R Z6704 u59 59),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u55 (R u51 Z2792 51) 55)⟩,⟨⟨Z607,(R Z5077 u78 78),Z607,Z607⟩,⟨(R u96 Z1452 96),Z6056,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2188,(R (R Z7258 u35 35) u99 99),Z2188,Z2188⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5260,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1579 32),Z6294,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,(R (R (R Z7600 u19 19) u35 35) u99 99),Z2343,Z2343⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3763,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u55 Z1163 55),Z5630,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z1929,(R Z6528 u59 59),Z1929,Z1929⟩,(R u116 Z2668 116)⟩,⟨⟨Z405,Z4903,Z405,Z405⟩,⟨Z1343,Z5861,Z1343,Z1343⟩,⟨(R u112 Z2074 112),(R (R Z6855 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R Z5137 u78 78),(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨Z1486,Z6104,Z1486,Z1486⟩,⟨(R u48 Z2248 48),(R (R Z7369 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3105⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5298,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u32 Z1632 32),Z6330,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R (R Z7659 u35 35) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3392⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3873,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1210 32),Z5704,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1958,(R (R Z6574 u35 35) u99 99),Z1958,Z1958⟩,(R u113 Z2725 113)⟩,⟨⟨Z512,Z4971,Z512,Z512⟩,⟨(R Z1383 u59 59),Z5951,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2141,(R (R (R Z7007 u35 35) u59 59) u99 99),Z2141,Z2141⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z737,(R Z5177 u78 78),Z737,Z737⟩,⟨Z1509,Z6152,Z1509,Z1509⟩,⟨(R u112 Z2287 112),(R (R (R Z7459 u35 35) u59 59) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3151⟩,⟨⟨Z1044,Z5427,Z1044,Z1044⟩,⟨(R u96 Z1652 96),Z6374,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),(R (R Z7738 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3458⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4743,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1247 96),Z5746,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u55 Z1980 55),Z6610,(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z2770⟩,⟨⟨(R u67 Z556 67),(R Z5057 u78 78),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1411,(R Z6022 u59 59),Z1411,Z1411⟩,⟨Z2169,(R (R Z7140 u35 35) u99 99),Z2169,Z2169⟩,Z2994⟩,⟨⟨Z773,Z5221,Z773,Z773⟩,⟨(R u32 Z1532 32),Z6222,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,(R Z7567 u19 19),Z2319,Z2319⟩,Z3184⟩,⟨⟨Z1105,Z5490,Z1105,Z1105⟩,⟨(R Z1759 u97 97),(R Z6418 u19 19),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2468 48),(R (R Z7795 u35 35) u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3708,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1139,Z5579,Z1139,Z1139⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6488 u59 59),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨⟨Z377,Z4821,Z377,Z377⟩,⟨Z1325,Z5830,Z1325,Z1325⟩,⟨(R u48 Z2045 48),(R (R Z6739 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u55 Z2796 55)⟩,⟨⟨Z616,(R Z5093 u78 78),Z616,Z616⟩,⟨Z1472,(R (R Z6068 u35 35) u99 99),Z1472,Z1472⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R Z7264 u35 35) u99 99),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,Z3068⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5264,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1600 96),Z6304,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2347,(R Z7605 u19 19),Z2347,Z2347⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z184,Z3828,Z184,Z184⟩,⟨Z1185,Z5646,Z1185,Z1185⟩,⟨Z1937,(R (R Z6536 u35 35) u99 99),Z1937,Z1937⟩,(R u116 Z2673 116)⟩,⟨⟨Z475,(R Z4912 u78 78),Z475,Z475⟩,⟨Z1350,Z5867,Z1350,Z1350⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6937 u35 35) u99 99),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5141 u78 78),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1497,(R Z6120 u19 19),Z1497,Z1497⟩,⟨(R u48 Z2259 48),(R Z7412 u19 19),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3121⟩,⟨⟨Z1018,Z5306,Z1018,Z1018⟩,⟨(R u32 Z1639 32),(R Z6342 u59 59),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2402 48),(R (R Z7698 u35 35) u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3397⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3877,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u32 Z1218 32),Z5720,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1963,(R (R Z6589 u35 35) u99 99),Z1963,Z1963⟩,Z2748⟩,⟨⟨Z531,Z4989,Z531,Z531⟩,⟨Z1390,Z5964,Z1390,Z1390⟩,⟨Z2151,Z7071,Z2151,Z2151⟩,Z2978⟩,⟨⟨Z741,(R Z5184 u78 78),Z741,Z741⟩,⟨Z1513,Z6174,Z1513,Z1513⟩,⟨Z2304,(R (R (R Z7492 u19 19) u35 35) u99 99),Z2304,Z2304⟩,Z3155⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5455,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1656 96),Z6392,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R (R Z7771 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3510⟩⟩,⟨⟨⟨Z334,(R Z4757 u78 78),Z334,Z334⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5750,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u55 Z1997 55),Z6626,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2775⟩,⟨⟨Z565,(R Z5061 u78 78),Z565,Z565⟩,⟨(R u32 Z1424 32),Z6032,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R Z7172 u59 59),Z2176,Z2176⟩,Z2998⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5234,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1546 96),Z6240,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,(R Z7573 u19 19),Z2330,Z2330⟩,Z3205⟩,⟨⟨Z1114,Z5502,Z1114,Z1114⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6444 u19 19) u59 59),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u112 Z2474 112),Z3616⟩⟩⟩,⟨⟨⟨⟨Z160,Z3733,Z160,Z160⟩,⟨Z1143,Z5585,Z1143,Z1143⟩,⟨Z1911,(R (R Z6498 u35 35) u99 99),Z1911,Z1911⟩,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z382,Z4861,Z382,Z382⟩,⟨Z1335,Z5836,Z1335,Z1335⟩,⟨(R u112 Z2058 112),(R (R Z6797 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u55 (R u51 Z2806 51) 55)⟩,⟨⟨Z622,(R Z5104 u78 78),Z622,Z622⟩,⟨Z1476,Z6082,Z1476,Z1476⟩,⟨Z2228,(R (R Z7334 u35 35) u99 99),Z2228,Z2228⟩,(R Z3078 u52 52)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5272,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1604 96),(R (R Z6313 u35 35) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R Z7617 u19 19),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3832,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1196 u119 119),Z5661,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1948,Z6552,Z1948,Z1948⟩,(R u116 (R Z2677 u115 115) 116)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4926,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1355,Z5875,Z1355,Z1355⟩,⟨Z2115,(R (R Z6973 u35 35) u99 99),Z2115,Z2115⟩,Z2942⟩,⟨⟨Z679,(R Z5145 u78 78),Z679,Z679⟩,⟨Z1501,Z6130,Z1501,Z1501⟩,⟨(R u112 Z2273 112),(R Z7422 u19 19),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3132⟩,⟨⟨(R u116 Z1025 116),Z5312,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1644 96),(R Z6352 u19 19),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R (R Z7704 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3436⟩⟩,⟨⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R u96 Z1232 96),Z5728,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1970,(R (R (R Z6593 u35 35) u59 59) u99 99),Z1970,Z1970⟩,(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5021,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1399,(R (R Z5995 u35 35) u99 99),Z1399,Z1399⟩,⟨Z2158,(R (R (R Z7098 u19 19) u35 35) u99 99),Z2158,Z2158⟩,Z2984⟩,⟨⟨Z749,(R Z5191 u78 78),Z749,Z749⟩,⟨Z1517,Z6186,Z1517,Z1517⟩,⟨Z2311,(R (R Z7513 u35 35) u99 99),Z2311,Z2311⟩,Z3163⟩,⟨⟨Z1083,Z5462,Z1083,Z1083⟩,⟨Z1723,(R Z6402 u19 19),Z1723,Z1723⟩,⟨(R u48 Z2456 48),(R (R Z7777 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4769,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1284,Z5792,Z1284,Z1284⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6646 u59 59),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z2779⟩,⟨⟨Z588,(R Z5065 u78 78),Z588,Z588⟩,⟨(R u32 Z1431 32),Z6040,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,(R (R (R Z7218 u19 19) u35 35) u99 99),Z2180,Z2180⟩,Z3031⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5241,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1558 96),Z6254,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R (R (R Z7579 u19 19) u35 35) u99 99),Z2335,Z2335⟩,Z3210⟩,⟨⟨Z1122,Z5531,Z1122,Z1122⟩,⟨(R Z1844 u52 52),Z6452,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u112 Z2478 112),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3759,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1147,Z5601,Z1147,Z1147⟩,⟨(R (R Z1922 u69 69) u97 97),Z6506,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2556 113)⟩,⟨⟨Z395,Z4882,Z395,Z395⟩,⟨Z1339,Z5848,Z1339,Z1339⟩,⟨(R u112 Z2067 112),(R (R Z6848 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u116 Z2879 116)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z5116 u78 78),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1482,(R Z6094 u59 59),Z1482,Z1482⟩,⟨(R Z2237 u99 99),(R (R Z7363 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u67 Z979 67),Z5287,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1608 96),Z6318,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R (R Z7653 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3335⟩⟩,⟨⟨⟨Z263,Z3861,Z263,Z263⟩,⟨(R Z1200 u119 119),Z5686,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1954,Z6566,Z1954,Z1954⟩,(R u113 Z2712 113)⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z4945,(R (R (R Z507 u66 66) u73 73) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1359,(R (R Z5918 u35 35) u99 99),Z1359,Z1359⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7001 u35 35) u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2962⟩,⟨⟨Z697,(R Z5160 u78 78),Z697,Z697⟩,⟨Z1505,(R (R Z6136 u35 35) u99 99),Z1505,Z1505⟩,⟨(R u112 Z2280 112),(R (R Z7453 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3145⟩,⟨⟨(R u116 Z1030 116),Z5389,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1648 96),Z6362,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),(R Z7730 u59 59),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3452⟩⟩,⟨⟨⟨Z320,Z4734,Z320,Z320⟩,⟨(R u96 Z1241 96),Z5737,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1974,(R (R Z6599 u35 35) u99 99),Z1974,Z1974⟩,Z2763⟩,⟨⟨(R u67 Z546 67),Z5041,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1405,Z6010,Z1405,Z1405⟩,⟨Z2165,Z7127,Z2165,Z2165⟩,Z2990⟩,⟨⟨Z764,Z5211,Z764,Z764⟩,⟨(R u32 Z1522 32),(R (R Z6198 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R (R Z7534 u35 35) u99 99),Z2315,Z2315⟩,Z3179⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5480,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R Z6413 u19 19) u35 35) u99 99),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2462 48),(R (R Z7788 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3564⟩⟩,⟨⟨⟨Z354,Z4783,Z354,Z354⟩,⟨(R (R Z1304 u73 73) u81 81),Z5807,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6680,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z2783⟩,⟨⟨Z594,(R Z5069 u78 78),Z594,Z594⟩,⟨(R u96 Z1445 96),Z6048,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,Z7241,Z2184,Z2184⟩,Z3041⟩,⟨⟨Z894,Z5253,Z894,Z894⟩,⟨(R u32 Z1575 32),Z6276,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,(R (R (R Z7588 u19 19) u35 35) u99 99),Z2339,Z2339⟩,Z3249⟩,⟨⟨Z1127,Z5541,Z1127,Z1127⟩,⟨Z1859,(R (R Z6459 u35 35) u99 99),Z1859,Z1859⟩,(R u112 Z2482 112),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3677,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1134,Z5565,Z1134,Z1134⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6476,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,(R u113 Z2507 113)⟩,⟨⟨Z366,Z4808,Z366,Z366⟩,⟨Z1315,Z5816,Z1315,Z1315⟩,⟨(R u48 Z2039 48),Z6708,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u55 (R u51 Z2793 51) 55)⟩,⟨⟨Z612,(R Z5083 u78 78),Z612,Z612⟩,⟨(R u96 Z1456 96),Z6058,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,(R (R Z7260 u35 35) u99 99),Z2189,Z2189⟩,(R Z3050 u115 115)⟩,⟨⟨Z920,Z5261,Z920,Z920⟩,⟨(R u32 Z1580 32),Z6296,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,(R (R (R Z7602 u19 19) u35 35) u99 99),Z2344,Z2344⟩,Z3264⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3764,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u55 Z1164 55),Z5631,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1930,Z6530,Z1930,Z1930⟩,(R u116 Z2670 116)⟩,⟨⟨Z459,(R Z4904 u78 78),Z459,Z459⟩,⟨Z1347,Z5862,Z1347,Z1347⟩,⟨(R u112 Z2076 112),(R (R Z6892 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R Z5138 u78 78),(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨Z1488,Z6110,Z1488,Z1488⟩,⟨(R u48 Z2249 48),(R (R Z7402 u35 35) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3108⟩,⟨⟨(R Z1015 u52 52),Z5303,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u32 Z1633 32),Z6332,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3393⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3874,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1212 32),Z5706,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1959,(R (R Z6576 u35 35) u99 99),Z1959,Z1959⟩,(R u113 Z2726 113)⟩,⟨⟨Z518,Z4979,Z518,Z518⟩,⟨(R (R Z1385 u19 19) u59 59),Z5954,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2144,(R (R Z7008 u35 35) u99 99),Z2144,Z2144⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z738,(R Z5178 u78 78),Z738,Z738⟩,⟨Z1510,Z6158,Z1510,Z1510⟩,⟨Z2292,(R (R Z7460 u35 35) u99 99),Z2292,Z2292⟩,Z3152⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5430,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1653 96),Z6382,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7739 u35 35) u59 59) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4744,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1254,Z5747,Z1254,Z1254⟩,⟨(R u55 Z1991 55),Z6618,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2771⟩,⟨⟨Z557,(R Z5058 u78 78),Z557,Z557⟩,⟨(R u32 Z1418 32),(R Z6024 u59 59),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,(R (R Z7142 u35 35) u99 99),Z2170,Z2170⟩,Z2995⟩,⟨⟨Z774,Z5226,Z774,Z774⟩,⟨(R u32 Z1533 32),Z6224,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R Z7568 u19 19),Z2326,Z2326⟩,Z3189⟩,⟨⟨Z1107,Z5493,Z1107,Z1107⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6422 u19 19),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),(R (R (R Z7796 u35 35) u59 59) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z1140,Z5580,Z1140,Z1140⟩,⟨Z1899,Z6490,Z1899,Z1899⟩,(R u116 (R u113 Z2549 113) 116)⟩,⟨⟨Z378,Z4837,Z378,Z378⟩,⟨Z1327,Z5831,Z1327,Z1327⟩,⟨(R u48 Z2047 48),(R (R Z6755 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u55 Z2797 55)⟩,⟨⟨Z617,(R Z5095 u78 78),Z617,Z617⟩,⟨Z1473,Z6070,Z1473,Z1473⟩,⟨Z2218,(R (R Z7298 u35 35) u99 99),Z2218,Z2218⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R Z931 u81 81),Z5265,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1601 96),Z6306,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),(R Z7611 u19 19),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z185,Z3829,Z185,Z185⟩,⟨Z1186,Z5648,Z1186,Z1186⟩,⟨Z1942,Z6538,Z1942,Z1942⟩,(R u116 Z2674 116)⟩,⟨⟨Z478,(R Z4916 u78 78),Z478,Z478⟩,⟨Z1351,Z5869,Z1351,Z1351⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6950 u35 35) u99 99),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R u113 Z2936 113)⟩,⟨⟨Z676,(R Z5142 u78 78),Z676,Z676⟩,⟨Z1498,Z6122,Z1498,Z1498⟩,⟨(R u48 Z2260 48),(R (R (R Z7414 u19 19) u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R u116 Z1019 116),Z5308,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u32 Z1640 32),Z6346,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2403 48),(R (R Z7700 u35 35) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3399⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3878,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1219 32),Z5721,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1966,(R (R Z6590 u35 35) u99 99),Z1966,Z1966⟩,Z2749⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5001,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1395,(R Z5980 u19 19),Z1395,Z1395⟩,⟨Z2154,(R (R Z7073 u35 35) u99 99),Z2154,Z2154⟩,Z2979⟩,⟨⟨Z743,(R Z5185 u78 78),Z743,Z743⟩,⟨Z1514,Z6178,Z1514,Z1514⟩,⟨Z2305,(R Z7494 u19 19),Z2305,Z2305⟩,Z3156⟩,⟨⟨Z1070,Z5456,Z1070,Z1070⟩,⟨(R u96 Z1657 96),(R Z6396 u59 59),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R (R Z7773 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3512⟩⟩,⟨⟨⟨Z335,(R Z4760 u78 78),Z335,Z335⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5751,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z1999 u35 35),Z6636,(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z2776⟩,⟨⟨Z567,(R Z5062 u78 78),Z567,Z567⟩,⟨(R u32 Z1425 32),Z6034,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,(R (R Z7179 u35 35) u99 99),Z2177,Z2177⟩,Z3026⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5235,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1547 96),(R Z6244 u19 19),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,(R (R Z7576 u19 19) u59 59),Z2331,Z2331⟩,Z3206⟩,⟨⟨Z1115,Z5504,Z1115,Z1115⟩,⟨Z1818,(R Z6446 u19 19),Z1818,Z1818⟩,(R u112 Z2475 112),Z3617⟩⟩⟩,⟨⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨Z1144,Z5586,Z1144,Z1144⟩,⟨(R Z1918 u97 97),(R (R Z6499 u35 35) u99 99),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2553 113)⟩,⟨⟨Z383,Z4868,Z383,Z383⟩,⟨Z1336,Z5837,Z1336,Z1336⟩,⟨(R u112 Z2061 112),(R (R (R Z6809 u19 19) u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u55 Z2807 55)⟩,⟨⟨Z628,(R Z5106 u78 78),Z628,Z628⟩,⟨Z1478,Z6084,Z1478,Z1478⟩,⟨Z2231,(R (R Z7344 u35 35) u99 99),Z2231,Z2231⟩,(R u116 Z3080 116)⟩,⟨⟨Z967,Z5277,Z967,Z967⟩,⟨(R u96 Z1605 96),(R (R Z6314 u35 35) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),(R (R Z7634 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R Z1197 u119 119),Z5662,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1950,Z6558,Z1950,Z1950⟩,(R u116 (R Z2678 u115 115) 116)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4928,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1356,Z5879,Z1356,Z1356⟩,⟨Z2121,(R (R Z6983 u35 35) u99 99),Z2121,Z2121⟩,Z2946⟩,⟨⟨Z680,(R Z5146 u78 78),Z680,Z680⟩,⟨Z1502,(R (R Z6133 u35 35) u99 99),Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R (R Z7425 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3133⟩,⟨⟨Z1027,Z5362,Z1027,Z1027⟩,⟨(R u96 Z1645 96),Z6354,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R Z7710 u59 59),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3437⟩⟩,⟨⟨⟨Z308,Z3885,Z308,Z308⟩,⟨(R u96 Z1235 96),Z5730,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1971,(R (R (R Z6594 u35 35) u59 59) u99 99),Z1971,Z1971⟩,(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨⟨(R u67 Z543 67),Z5024,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1401,(R (R Z5996 u35 35) u99 99),Z1401,Z1401⟩,⟨Z2159,Z7107,Z2159,Z2159⟩,Z2985⟩,⟨⟨Z761,Z5197,Z761,Z761⟩,⟨Z1518,Z6188,Z1518,Z1518⟩,⟨Z2312,(R (R Z7522 u35 35) u99 99),Z2312,Z2312⟩,Z3165⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5463,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z6404 u19 19),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2457 48),(R (R Z7779 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3531⟩⟩,⟨⟨⟨Z346,Z4773,Z346,Z346⟩,⟨Z1287,Z5794,Z1287,Z1287⟩,⟨(R Z2025 u99 99),(R Z6648 u59 59),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2780⟩,⟨⟨Z590,(R Z5066 u78 78),Z590,Z590⟩,⟨(R u32 Z1432 32),Z6042,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2181,(R (R Z7229 u35 35) u99 99),Z2181,Z2181⟩,Z3032⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5242,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1560 96),(R (R Z6258 u35 35) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2336,(R Z7581 u19 19),Z2336,Z2336⟩,(R u55 Z3225 55)⟩,⟨⟨Z1124,Z5534,Z1124,Z1124⟩,⟨(R u116 Z1856 116),Z6454,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u112 Z2479 112),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3760,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨(R (R Z1923 u69 69) u97 97),Z6508,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2557 113)⟩,⟨⟨Z401,Z4888,Z401,Z401⟩,⟨Z1340,Z5849,Z1340,Z1340⟩,⟨(R u112 Z2070 112),(R (R Z6849 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2890 u119 119)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z5122 u78 78),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1483,Z6098,Z1483,Z1483⟩,⟨Z2238,(R (R Z7365 u35 35) u99 99),Z2238,Z2238⟩,(R u116 Z3093 116)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5290,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1627 32),Z6320,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),(R (R Z7655 u35 35) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3337⟩⟩,⟨⟨⟨Z267,Z3862,Z267,Z267⟩,⟨(R u32 Z1203 32),Z5692,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,Z6568,Z1955,Z1955⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4953,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1360,(R (R Z5919 u35 35) u99 99),Z1360,Z1360⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7002 u35 35) u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2965⟩,⟨⟨Z724,(R Z5164 u78 78),Z724,Z724⟩,⟨Z1506,Z6138,Z1506,Z1506⟩,⟨(R u112 Z2281 112),(R (R Z7454 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3146⟩,⟨⟨(R u116 Z1031 116),Z5414,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 Z1649 96),(R (R Z6366 u35 35) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R (R Z7733 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3454⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4736,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1242 96),Z5743,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1975,(R (R Z6600 u35 35) u99 99),Z1975,Z1975⟩,Z2764⟩,⟨⟨(R u67 Z547 67),Z5053,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1406,Z6012,Z1406,Z1406⟩,⟨Z2166,(R (R Z7128 u35 35) u99 99),Z2166,Z2166⟩,Z2991⟩,⟨⟨Z765,Z5213,Z765,Z765⟩,⟨(R u32 Z1523 32),Z6202,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,(R (R Z7536 u35 35) u99 99),Z2316,Z2316⟩,Z3180⟩,⟨⟨Z1095,Z5484,Z1095,Z1095⟩,⟨Z1749,(R (R (R Z6414 u19 19) u35 35) u99 99),Z1749,Z1749⟩,⟨(R u48 Z2465 48),(R (R (R Z7789 u35 35) u59 59) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩⟩,⟨⟨⟨Z356,Z4792,Z356,Z356⟩,⟨(R (R Z1305 u73 73) u81 81),Z5809,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6684 u59 59),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z2784⟩,⟨⟨Z595,(R Z5070 u78 78),Z595,Z595⟩,⟨(R u96 Z1446 96),(R Z6050 u19 19),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2185,Z7245,Z2185,Z2185⟩,Z3044⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5257,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1576 32),Z6282,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,(R Z7592 u19 19),Z2340,Z2340⟩,Z3250⟩,⟨⟨Z1128,Z5558,Z1128,Z1128⟩,⟨(R u116 Z1860 116),(R (R Z6460 u35 35) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u112 Z2483 112),Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37548 ok37548)
