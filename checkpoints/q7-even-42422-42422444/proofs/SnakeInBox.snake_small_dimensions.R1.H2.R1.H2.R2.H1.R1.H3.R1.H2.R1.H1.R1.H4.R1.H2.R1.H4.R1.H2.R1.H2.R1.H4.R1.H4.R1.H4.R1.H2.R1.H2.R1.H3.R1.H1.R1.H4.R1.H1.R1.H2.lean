import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27809 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034107016) (lf 882794046778015752) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486246157188956235) (lf 8560054939110678544396) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16174915757) (lf 137452242026566) (lf 16174915757) (lf 16174915757))) (node (node (lf 42334217707533) (lf 7527172381168909221904) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 141301337702420) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9002920913168100835342) (lf 16174948559) (lf 16174948559)) (lf 136905775456441)) (node (node (lf 7674638256168252833928) (lf 7600977379558972555294) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532075) (lf 1157552660737228868) (lf 1532075) (lf 1532075)) (node (lf 8120901717) (lf 16509747220) (lf 8120901717) (lf 8120901717)) (lf 3326217)) (node (node (lf 270367) (lf 9371864822732938641460) (lf 270367) (lf 270367)) (node (lf 1728707) (lf 1125974681820758024) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 9002893906963499352106) (lf 778329) (lf 778329)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 927851487487967304) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 88520081440780) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 127552744914956) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255365235) (lf 127557442535506) (lf 8255365235) (lf 8255365235))) (node (node (lf 112711552835717) (lf 6420223625954293252120) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685058213) (lf 1157536165915082788) (lf 12685058213) (lf 12685058213)) (node (lf 981902380739748034) (lf 747687700647411732) (lf 981902380739748034) (lf 981902380739748034)) (lf 69827243499579)) (node (node (lf 14429708423) (lf 7822320299542938452008) (lf 14429708423) (lf 14429708423)) (node (lf 12685058221) (lf 945866983227408458) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 108862657576996) (lf 67626072694859) (lf 67626072694859)) (lf 3440925)) (node (node (lf 99517145063557) (lf 9150512912042392404040) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 7748515291257270468616) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 115460130095146) (lf 1777825) (lf 1777825)) (lf 3277139))) (node (node (node (lf 92918464454791) (lf 5829873768000938803216) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992653) (lf 17248124940) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 1107963581577723918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664330421) (lf 137455463252086) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387275) (lf 6346391615862070296604) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577388711) (lf 945847192018108454) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 909820588183601172) (lf 134705007206611) (lf 134705007206611)) (lf 16980599005)) (node (node (lf 972878685320454280) (lf 9372062974519473537064) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292335) (lf 17248878696) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 93469628776486) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 127004935774343) (lf 9372081006510169096264) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 9224416946743304585224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108013067185733798) (lf 8560181070686570725444) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3342691))) (node (node (node (lf 7379454317793297612932) (lf 8043537100045640073232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855780697969082510) (lf 1157552657113350158) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 936862535504150670) (lf 7305793436785970806798) (lf 936862535504150670) (lf 936862535504150670)) (lf 140204310192311)) (node (node (lf 44531361898509) (lf 7822320292945868685340) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622745) (lf 1044928582843695146) (lf 12416622745) (lf 12416622745)) (node (lf 14564384979) (lf 1107994367903711252) (lf 14564384979) (lf 14564384979)) (lf 2105597)) (node (node (lf 85837127663781805736230924) (lf 7600959373956556062766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 7231763262812585050120) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 8560235097389424853030) (lf 6376087639) (lf 6376087639)) (lf 3522871)) (node (node (lf 101716168335525) (lf 9298276037806919712880) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 909804095509004300) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621220008) (lf 134153572876356) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 900827138461597726) (lf 1597575) (lf 1597575)) (node (lf 1342130966160048171) (lf 909815644542287880) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 129207314784459) (lf 7748524300655548481548) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957100478636) (lf 8560235117180634153034) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 95117487743115) (lf 7600977371862391160848) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 2105364) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 9002956941965119864846) (lf 14027432081) (lf 14027432081)) (lf 9445854497302006923448)) (node (node (lf 5704458261) (lf 9372080983420424912926) (lf 5704458261) (lf 5704458261)) (node (lf 1548349) (lf 1157560357318737988) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 1126035154961088532) (lf 14564384981) (lf 14564384981)) (lf 3440913)) (node (node (lf 1319071) (lf 9371864823832450269238) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 7748380183268449107976) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 8560181056392919564330) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490121))) (node (node (node (lf 13355835527) (lf 927853686511222860) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 747686058225090572) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 137448349712396) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867123) (lf 134154512400466) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7527046280383705464964) (lf 7379481339386699038744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 11007172644) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 765703198936973332) (lf 1744981) (lf 1744981)) (lf 140204578791611)) (node (node (lf 117658348617862) (lf 9150485872852442087464) (lf 117658348617862) (lf 117658348617862)) (node (lf 16980091053) (lf 13557309514) (lf 16980091053) (lf 16980091053)) (node (lf 14832853195) (lf 9002920925262728740900) (lf 14832853195) (lf 14832853195)) (lf 3408159)) (node (node (lf 98967322140804) (lf 8043744296414825070664) (lf 98967322140804) (lf 98967322140804)) (node (lf 179226167328839) (lf 108860778528776) (lf 179226167328839) (lf 179226167328839)) (node (lf 942187) (lf 127554758180906) (lf 942187) (lf 942187)) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 7600761199080276983824) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841409253391) (lf 88520215658510) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104501263) (lf 7748380186566983991310) (lf 52232104501263) (lf 52232104501263)) (lf 136355885252788)) (node (node (lf 113810124972175) (lf 6420223628153316507676) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388711) (lf 1157559255793827878) (lf 16577388711) (lf 16577388711)) (node (lf 990910679573217476) (lf 1098971775351734292) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204578889919)) (node (node (lf 14698143883) (lf 7895990184446622285868) (lf 14698143883) (lf 14698143883)) (node (lf 17114325167) (lf 17248993398) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 7748515307749944885286) (lf 6241755165) (lf 6241755165)) (lf 3522857)) (node (node (lf 1035923583082487942) (lf 9372062994310682837068) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259986953) (lf 9224479997138087886856) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 9224263857341322543172) (lf 62129453998121) (lf 62129453998121)) (lf 3285391))) (node (node (node (lf 1155211) (lf 7895981161854204739600) (lf 1155211) (lf 1155211)) (node (lf 3288719377) (lf 1107974028549603342) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 9002893891570336563214) (lf 1712209) (lf 1712209)) (lf 1117028512710705334)) (node (node (lf 82209907356971112272592904) (lf 6346436652957855711262) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622809) (lf 17248370730) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 13556596756) (lf 122609976631495) (lf 122609976631495)) (lf 3219847)) (node (node (lf 990895282853224588) (lf 7822347324439237607470) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 78074452492296) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 9224317884044176670758) (lf 6375989279) (lf 6375989279)) (lf 3473729)) (node (node (lf 101716168335497) (lf 10805583892) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 1098955282677137420) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 9224480030123436720196) (lf 7181262891) (lf 7181262891)) (lf 3506553)))) (node (node (node (node (lf 11074084997) (lf 900827139535339566) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664843) (lf 1157552656710696968) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634058124478226456770) (lf 9224263826554996965388) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161131920359472) (lf 9224317903835385970762) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552835723) (lf 9150512881256066826256) (lf 112711552835723) (lf 112711552835723)) (node (lf 1523892) (lf 137449758998548) (lf 1523892) (lf 1523892)) (node (lf 1728595) (lf 9003056021156922195982) (lf 1728595) (lf 1728595)) (lf 69827377979499)) (node (node (lf 46731190542357) (lf 7379481348182792060968) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 1044943976006484038) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 9076545771971115532324) (lf 14564368585) (lf 14564368585)) (lf 3391763)) (node (node (lf 1351717) (lf 9371927874227233570870) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7305676339897124077576) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 9224263843047671382058) (lf 2105567) (lf 2105567)) (lf 3244363))) (node (node (node (lf 1122313) (lf 1144046259834699888) (lf 1122313) (lf 1122313)) (node (lf 12684992683) (lf 1157532865769537548) (lf 12684992683) (lf 12684992683)) (node (lf 13758980237) (lf 765690004797292558) (lf 13758980237) (lf 13758980237)) (node (lf 66528305913909) (lf 9224471030620763357266) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 7600959361861928157208) (lf 1171471) (lf 1171471)) (node (lf 12416639143) (lf 1125990077601628196) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158293) (lf 945847186716147732) (lf 64327135158293) (lf 64327135158293)) (lf 1144052860663316666)) (node (node (lf 1253401) (lf 8855364989270316662824) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 1157562556744679498) (lf 4228341791) (lf 4228341791)) (node (lf 14967070931) (lf 135250937036836) (lf 14967070931) (lf 14967070931)) (lf 3178789)) (node (node (lf 1324087980348211239) (lf 9371909869724328706120) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023060679) (lf 111059801817096) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 134151828045866) (lf 1925315) (lf 1925315)) (lf 3473761))) (node (node (node (lf 110512261111941) (lf 6420178585559972954128) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318524477583) (lf 765700456868823054) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 7305676343195658960910) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511223)) (node (node (lf 7600770206283894702214) (lf 7379481341585722294300) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825541145) (lf 1157532867782803498) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854716100) (lf 909834881834975252) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445881521099733975230)) (node (node (lf 119857371906186) (lf 9371873825534146887724) (lf 119857371906186) (lf 119857371906186)) (node (lf 516145) (lf 1157562559697469558) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 9224254833649393369126) (lf 16980353243) (lf 16980353243)) (lf 3309867)) (node (node (lf 22542605918217) (lf 9372062995410194464846) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 8559928838321111941132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 9076707919149887209540) (lf 132506789404873) (lf 132506789404873)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 7527055287578597376016) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 141298384551956) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 8560181040999756775438) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445950943320)) (node (node (lf 79724190736521) (lf 7379481342685233922078) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873339) (lf 1157562554597195818) (lf 16845873339) (lf 16845873339)) (node (lf 14430134471) (lf 1044950569250865172) (lf 14430134471) (lf 14430134471)) (lf 3416479)) (node (node (lf 1288081174635479071) (lf 9150512897748741242926) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 2105529) (lf 738665108095533064) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 137450094542886) (lf 17114587355) (lf 17114587355)) (lf 3178821)) (node (node (lf 128104984289445) (lf 1157502079175065608) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 7748380185467472363532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250187) (lf 8560235114981610897478) (lf 16846250187) (lf 16846250187)) (lf 3277179)))) (node (node (node (node (lf 13221798021) (lf 1116999921649516590) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064430763) (lf 1157559253780561928) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634058124478159274122) (lf 115458116829196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011328954544) (lf 137452510462026) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 112710479126669) (lf 7379400274593406222360) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 882795697723179044) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7718232147) (lf 137448483930126) (lf 7718232147) (lf 7718232147)) (lf 68727732068411)) (node (node (lf 14429708441) (lf 9150368779262130241576) (lf 14429708441) (lf 14429708441)) (node (lf 12685107381) (lf 1157559257941311558) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 93469494558756) (lf 14564270233) (lf 14564270233)) (lf 3490073)) (node (node (lf 160532187643941) (lf 9298059835337991585850) (lf 160532187643941) (lf 160532187643941)) (node (lf 918844288368394372) (lf 93467615510536) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105565) (lf 9002920928561263624234) (lf 2105565) (lf 2105565)) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 6420151563962208682000) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 945844441829752844) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 945833992576466958) (lf 14832738501) (lf 14832738501)) (node (lf 13724936101522781667380) (lf 9224471042715391262824) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 43433863667727) (lf 9371864807339775852568) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292327) (lf 882796797234806822) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632852) (lf 1107976775717404692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 114852675792889672658288700)) (node (node (lf 10330573028833030774792) (lf 9150566937645734903848) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 17248698450) (lf 12819325111) (lf 12819325111)) (node (lf 16846119123) (lf 7305676356389798494246) (lf 16846119123) (lf 16846119123)) (lf 3326245)) (node (node (lf 161631833538599) (lf 9298239987019668127816) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466157489772093634) (lf 115457848393736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 9224471008630530801706) (lf 15638257831) (lf 15638257831)) (lf 3195235))) (node (node (node (lf 110512261243017) (lf 6346436645261274316816) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105872015) (lf 945833992576573454) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 93468018163726) (lf 122609439694991) (lf 122609439694991)) (lf 140204444672215)) (node (node (lf 7600842271574514024582) (lf 7379508363183486566428) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639145) (lf 1157536166317735978) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822162) (lf 945864778902454292) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1056893)) (node (node (lf 10478020867438799912972) (lf 7600869301964008489006) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 96718788214909369626001440) (lf 7748263089678137262088) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 7748542329347709157414) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 89462576903014139050622984) (lf 9150666042126304673878) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 110514274869385) (lf 9224011624975863758860) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465800) (lf 9002956971651933814852) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309941))) (node (node (node (lf 13624500363) (lf 9371729694952907980816) (lf 13624500363) (lf 13624500363)) (node (lf 11879702697) (lf 141300398063636) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 9224263827654508593166) (lf 5436416017) (lf 5436416017)) (lf 113643749955257345633878072)) (node (node (lf 6493974569610265067656) (lf 7600959365160463040542) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1564859) (lf 1157536168062566468) (lf 1564859) (lf 1564859)) (node (lf 16577650887) (lf 15570108436) (lf 16577650887) (lf 16577650887)) (lf 3547567)) (node (node (lf 1826975) (lf 9372026949020989390894) (lf 1826975) (lf 1826975)) (node (lf 9445588753034933305504) (lf 909801896485748744) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 7305793452179133595690) (lf 14967038111) (lf 14967038111)) (lf 3342661)) (node (node (lf 128104984289417) (lf 738678858701897736) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663051) (lf 9224119711366920847372) (lf 1663051) (lf 1663051)) (node (lf 16980467917) (lf 9224317901636362715206) (lf 16980467917) (lf 16980467917)) (lf 3416479))))) (node (node (node (node (node (lf 1138821) (lf 927848735286345744) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1157532865501102088) (lf 1400875) (lf 1400875)) (node (lf 1486246157188972619) (lf 93467883945996) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980222125) (lf 9076897071433748742214) (lf 16980222125) (lf 16980222125))) (node (node (lf 42334217805837) (lf 7600959357463881646096) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 127554154201108) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 9076707889463073259534) (lf 14027448465) (lf 14027448465)) (lf 136905641238745)) (node (node (lf 679957) (lf 9150512888952648220702) (lf 679957) (lf 679957)) (node (lf 16845856939) (lf 13154656324) (lf 16845856939) (lf 16845856939)) (node (lf 5973385241) (lf 16778215444) (lf 5973385241) (lf 5973385241)) (lf 3293453)) (node (node (lf 270365) (lf 9372026952319524274228) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 90169080578056) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 9224254835848416624682) (lf 761945) (lf 761945)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 954873085252239432) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 141296639574028) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493409292) (lf 9003056020057410568204) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7986896979) (lf 9003056058540317540434) (lf 7986896979) (lf 7986896979))) (node (node (lf 112711552966797) (lf 7379454317788934766616) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443220149) (lf 945846092506480676) (lf 16443220149) (lf 16443220149)) (node (lf 117661972979906) (lf 909817289648668692) (lf 117661972979906) (lf 117661972979906)) (lf 114248065300118170422165562)) (node (node (lf 14429905055) (lf 7896107275837910876200) (lf 14429905055) (lf 14429905055)) (node (lf 12685058205) (lf 1157540566511796298) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 9076689887159191650340) (lf 121510733439179) (lf 121510733439179)) (lf 3473693)) (node (node (lf 99517413499013) (lf 9371873840927309676616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762757857351) (lf 107761266884616) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 9002956957358282653738) (lf 2105553) (lf 2105553)) (lf 3293523))) (node (node (node (lf 110510650499207) (lf 6198808649475800924176) (lf 110510650499207) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 1098966829160628236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1125977980355641358) (lf 1695823) (lf 1695823)) (node (lf 138555110105300) (lf 9224480056511715786868) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 113809185431691) (lf 7379409283991684235292) (lf 113809185431691) (lf 113809185431691)) (node (lf 2023607) (lf 1044926383820439590) (lf 2023607) (lf 2023607)) (node (lf 134704470319301) (lf 945849385739436052) (lf 134704470319301) (lf 134704470319301)) (lf 16980598973)) (node (node (lf 12550660253) (lf 9372080988917983051816) (lf 12550660253) (lf 12550660253)) (node (lf 12819292319) (lf 1157559260223012968) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 9076563787469136674854) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 127005875364007) (lf 9371873843126332932172) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 137448081276936) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 108864805060676) (lf 1908841) (lf 1908841)) (lf 3178857))) (node (node (node (lf 7379454317793767399558) (lf 6420241635954756255760) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 855780697969049742) (lf 10805690382) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378728590) (lf 7748515294555805351950) (lf 999913480378728590) (lf 999913480378728590)) (lf 1144050661371723990)) (node (node (lf 26939175854089) (lf 9371864809538799108124) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 1157552658992398378) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 1126008766681628692) (lf 135804250415303) (lf 135804250415303)) (lf 2105593)) (node (node (lf 12684861581) (lf 8855337970971087274030) (lf 12684861581) (lf 12684861581)) (node (lf 2105535) (lf 7305550239107557474312) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 115459861659686) (lf 6376087583) (lf 6376087583)) (lf 3350935)) (node (node (lf 92919941079177) (lf 9372063014101892137072) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 945832893064839180) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 137452107808836) (lf 1925227) (lf 1925227)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 927848736225869854) (lf 1597579) (lf 1597579)) (node (lf 1342130966965354539) (lf 1157536164036034568) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410282221707) (lf 108861046964236) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554170245292) (lf 115462277578826) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 112709673787531) (lf 7896125277042280857616) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550856885) (lf 141303619682324) (lf 12550856885) (lf 12550856885)) (node (lf 16174948553) (lf 9076743918260092289038) (lf 16174948553) (lf 16174948553)) (lf 9445854496202495295672)) (node (node (lf 3557007381) (lf 6420241649148895789096) (lf 3557007381) (lf 3557007381)) (node (lf 8389107771) (lf 1157562556342026308) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 7453232293481722200100) (lf 14564384969) (lf 14564384969)) (lf 3457297)) (node (node (lf 1319069) (lf 9371873831031705026614) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 8560036922513145774088) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 108863060230186) (lf 1827037) (lf 1827037)) (lf 3539273))) (node (node (node (lf 1368199) (lf 954875284275494988) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 1157516373094875148) (lf 11879686315) (lf 11879686315)) (node (lf 13758980293) (lf 9076897039547911536652) (lf 13758980293) (lf 13758980293)) (node (lf 64329148440629) (lf 135254024044626) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7527046286980976582794) (lf 7600842268271616311320) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1098981675520925860) (lf 17248321572) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48933972369477) (lf 882796790993436692) (lf 48933972369477) (lf 48933972369477)) (lf 140204578660539)) (node (node (lf 117659959279768) (lf 9298059825442386935848) (lf 117659959279768) (lf 117659959279768)) (node (lf 16980091037) (lf 17248632906) (lf 16980091037) (lf 16980091037)) (node (lf 16846135515) (lf 115459727441956) (lf 16846135515) (lf 16846135515)) (lf 3440927)) (node (node (lf 98967590576260) (lf 8855401035659521736776) (lf 98967590576260) (lf 98967590576260)) (node (lf 118211393167559) (lf 9224263824355973709832) (lf 118211393167559) (lf 118211393167559)) (node (lf 23757471850) (lf 9003056036550084984874) (lf 23757471850) (lf 23757471850)) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 7895909104260166680592) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637770711055) (lf 141296773791758) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423588720623630) (lf 91268994875406) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 138554908508340)) (node (node (lf 113811198697611) (lf 7379454319987958022172) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639543) (lf 1107976778603741222) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716114) (lf 1107978974740693012) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 140204578693311)) (node (node (lf 14698373279) (lf 9371765739143089799212) (lf 14698373279) (lf 14698373279)) (node (lf 17114325151) (lf 17249026170) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 107763280150566) (lf 8389369885) (lf 8389369885)) (lf 3162411)) (node (node (lf 1035927981128999046) (lf 9372081008709192351820) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57730333745221) (lf 639588114242846732) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 7748542345840383574084) (lf 66527500509225) (lf 66527500509225)) (lf 3408241))) (node (node (node (lf 11476770955) (lf 6715398548333900709904) (lf 11476770955) (lf 11476770955)) (node (lf 7583703087) (lf 90170758299668) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 9076680867865308987406) (lf 5436465229) (lf 5436465229)) (lf 1144050110474928310)) (node (node (lf 82209907429036952849072140) (lf 7379454321087469649950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 1157559256062263338) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 1098989367538040852) (lf 135804653068499) (lf 135804653068499)) (lf 3252619)) (node (node (lf 1302559) (lf 7896134300734210031662) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9002650693891923230728) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 127554489745446) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 128105521160359) (lf 93469293944874) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 1125976880844013580) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056427) (lf 7748542346939895201862) (lf 2056427) (lf 2056427)) (lf 3187075)))) (node (node (node (node (lf 13221568645) (lf 927848737299611694) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 10805641224) (lf 102815948431499) (lf 102815948431499)) (node (lf 8043708269824413548682) (lf 7748542315054057996300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161131920359472) (lf 127556905664586) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 86321394720901) (lf 9371873810140984098832) (lf 86321394720901) (lf 86321394720901)) (node (lf 1523894) (lf 747687708901818404) (lf 1523894) (lf 1523894)) (node (lf 6107603027) (lf 9076842997451894620174) (lf 6107603027) (lf 6107603027)) (lf 69827377979483)) (node (node (lf 46732801155093) (lf 7600842277067709333544) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 1157552660871446598) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 9224119724561060380708) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 1315079681447624741) (lf 9372026953419035902006) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111478853765) (lf 7453250292487068925960) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 7748542331546732412970) (lf 1826977) (lf 1826977)) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 1144052856904466556) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234445) (lf 891801246301208588) (lf 11611234445) (lf 11611234445)) (node (lf 14027432133) (lf 882783596853755918) (lf 14027432133) (lf 14027432133)) (node (lf 68727329169461) (lf 9224480037820018114642) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603766799) (lf 7822320290746845429784) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515703) (lf 1157562554194542628) (lf 1515703) (lf 1515703)) (node (lf 48933972254741) (lf 1044926379994693652) (lf 48933972254741) (lf 48933972254741)) (lf 1135045110511911098)) (node (node (lf 31337759285257) (lf 9150512894450206359592) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 1044950573076250706) (lf 4228309023) (lf 4228309023)) (node (lf 16846151899) (lf 137449960325156) (lf 16846151899) (lf 16846151899)) (lf 3195173)) (node (node (lf 1324087980348211239) (lf 9150566955237920948296) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007083520135) (lf 9076707886164538376200) (lf 127007083520135) (lf 127007083520135)) (node (lf 15705358530) (lf 135251339690026) (lf 15705358530) (lf 15705358530)) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 7379409277394614468624) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105904807) (lf 882794047180668942) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858267791) (lf 7453250295785603809294) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023)) (node (node (lf 7600842263877932630150) (lf 7527055294175667142684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639529) (lf 891806195512819754) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 13153894420) (lf 1761367) (lf 1761367)) (lf 1153061709118423230)) (node (node (lf 119859250970780) (lf 9372026947921477763116) (lf 119859250970780) (lf 119859250970780)) (node (lf 499769) (lf 5239505895649074839560) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 7453376409769309945894) (lf 14832853149) (lf 14832853149)) (lf 3326251)) (node (node (lf 57727112241189) (lf 9372081009808703979598) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 78074720927756) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 9224281871739832057924) (lf 132506789404841) (lf 132506789404841)) (lf 3506545))) (node (node (node (lf 13624270987) (lf 7600842263873569800208) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 93469293232148) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 108861181181966) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445950943288)) (node (node (lf 114908697059469) (lf 7895990176750040891422) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107371) (lf 891820489163980868) (lf 12685107371) (lf 12685107371)) (node (lf 16577650899) (lf 14093533204) (lf 16577650899) (lf 16577650899)) (lf 3449251)) (node (node (lf 10551960982613844549646) (lf 9298086850338686091310) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 747672307484491784) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 9076897053841562697766) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 101716168319113) (lf 725157614459142152) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 8560036924712169029644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 115462009143366) (lf 16846250155) (lf 16846250155)) (lf 3309947)))) (node (node (node (node (lf 882795696314450053) (lf 1144021519950659638) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1053937981860438154) (lf 1125988426656464904) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 9002956940865608237068) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 9076897073632771997770) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552868493) (lf 7379409281792660979736) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136852) (lf 1157532867380150308) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7718264915) (lf 9076897040647423164430) (lf 7718264915) (lf 7718264915)) (lf 68727731871803)) (node (node (lf 14429659271) (lf 7379508369780556333096) (lf 14429659271) (lf 14429659271)) (node (lf 12685107373) (lf 1157560357452955718) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 9002776810074652622884) (lf 16711884953) (lf 16711884953)) (lf 3522841)) (node (node (lf 160532187676709) (lf 9371846811632964010042) (lf 160532187676709) (lf 160532187676709)) (node (lf 954873085387358340) (lf 9002776794681489833992) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1810593) (lf 9076707904856236048426) (lf 1810593) (lf 1810593)) (lf 3490125))) (node (node (node (lf 1188989885655154697) (lf 7379382255796850196496) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 103915460010125) (lf 1157540562351046668) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1044913185855012878) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028053) (lf 9224480049914646020200) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1215997190170869775) (lf 7896134288639582126104) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1564855) (lf 1157532867514368038) (lf 1564855) (lf 1564855)) (node (lf 119311307530437) (lf 1125991174495322132) (lf 119311307530437) (lf 119311307530437)) (lf 14020102025498824769596)) (node (node (lf 84628054252200188107194376) (lf 9298239969427482083368) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 1157560358258262098) (lf 12819325103) (lf 12819325103)) (node (lf 16846119115) (lf 7453250308979743342630) (lf 16846119115) (lf 16846119115)) (lf 3162407)) (node (node (lf 100617059377319) (lf 9372026963314640552008) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 9002956938666584981512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 9224480015829785559082) (lf 16577781959) (lf 16577781959)) (lf 3228003))) (node (node (node (lf 6198790635083801870468) (lf 6420223621556246741008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7010555477762724118670) (lf 945844441963970574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 9002776797980024717326) (lf 122609439662223) (lf 122609439662223)) (lf 140204444672183)) (node (node (lf 1187857) (lf 9371765730346996776988) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 945849391041364010) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822150) (lf 1044943972181000212) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1056889)) (node (node (lf 10478164982626875768844) (lf 7600878309163263246382) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564861) (lf 8559919828922833928200) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 8560199068592405823526) (lf 16980353229) (lf 16980353229)) (lf 3391797)) (node (node (lf 89464347826477860678582280) (lf 9372026971011221946454) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614601) (lf 747674506507747340) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621465768) (lf 9076743947946906239044) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211639))) (node (node (node (lf 1155085) (lf 7379508356586416799760) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 141300532297748) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 7748542316153569624078) (lf 7583965201) (lf 7583965201)) (lf 136905775554793)) (node (node (lf 7674566190327676371080) (lf 7822320294045380313118) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845889723) (lf 945863684692525124) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571270) (lf 1099005860212703252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 14966579343) (lf 9372080992216517935150) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 945830694041583624) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 7453367404769078444074) (lf 17114587343) (lf 17114587343)) (lf 3162439)) (node (node (lf 6789194545579406164104) (lf 747686057956655112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328519692063703115) (lf 7231889365801174908940) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16980467885) (lf 127556637229126) (lf 16980467885) (lf 16980467885)) (lf 3473789))))) (node (node (node (node (node (lf 1597573) (lf 954870333587488792) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 891801246032773128) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 107761535320076) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573144268) (lf 9224471024023693590598) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 1207006484530069517) (lf 7822320286348798918672) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879653521) (lf 141302814277652) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 8560235084195285319694) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812360888)) (node (node (lf 18388500500) (lf 9371873817837565493278) (lf 18388500500) (lf 18388500500)) (node (lf 2056379) (lf 17248583748) (lf 2056379) (lf 2056379)) (node (lf 8120901705) (lf 1108019656671526932) (lf 8120901705) (lf 8120901705)) (lf 3244303)) (node (node (lf 270361) (lf 9372080995515052818484) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 9224110701968642834440) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 7453376411968333201450) (lf 761937) (lf 761937)) (lf 3375433))) (node (node (node (lf 1171591) (lf 1080973874818842696) (lf 1171591) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 738678858970333196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082885) (lf 134149814779916) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255332435) (lf 9076843034835289964626) (lf 8255332435) (lf 8255332435))) (node (node (lf 6346382602072256233604) (lf 6420241640352802766872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16443154597) (lf 1044925284308811812) (lf 16443154597) (lf 16443154597)) (node (lf 119860996235458) (lf 1044925280483049492) (lf 119860996235458) (lf 119860996235458)) (lf 114248139087094465260372026)) (node (node (lf 14429905031) (lf 8043681228427855724584) (lf 14429905031) (lf 14429905031)) (node (lf 16980091061) (lf 1044946175029739594) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 9224263839749136498724) (lf 138003542139091) (lf 138003542139091)) (lf 3490077)) (node (node (lf 98967590600869) (lf 9150539933640156676168) (lf 98967590600869) (lf 98967590600869)) (node (lf 179225630408775) (lf 9224254817156718952456) (lf 179225630408775) (lf 179225630408775)) (node (lf 1712289) (lf 9076743933653255077930) (lf 1712289) (lf 1712289)) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 6420169578360718196752) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 1157559254048997388) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 7748371179367729233934) (lf 52232104534087) (lf 52232104534087)) (lf 138555110105268)) (node (node (lf 96216999387271) (lf 7600770212876601507868) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819292327) (lf 11141390374) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771141) (lf 1044928579017981972) (lf 134704738771141) (lf 134704738771141)) (lf 9445872513900345000124)) (node (node (lf 14698373277) (lf 7527055302971760164908) (lf 14698373277) (lf 14698373277)) (node (lf 17114325175) (lf 1157562558757945448) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 9224137740059081523238) (lf 6241820701) (lf 6241820701)) (lf 3424553)) (node (node (lf 819750800968704134) (lf 9371900864724097204300) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259987013) (lf 9076897037348888281096) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9002902928456405270596) (lf 66528037642313) (lf 66528037642313)) (lf 3211625))) (node (node (node (lf 7379454317793767399556) (lf 7379472327789397770256) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 855780147877691534) (lf 17248141326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999913480378695822) (lf 8560172033800502018062) (lf 999913480378695822) (lf 999913480378695822)) (lf 1144050661371723958)) (node (node (lf 44531361898505) (lf 9372026939125384740892) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416524441) (lf 11408850977) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 945866977925742612) (lf 14564384967) (lf 14564384967)) (lf 2105585)) (node (node (lf 14832345229) (lf 9150485876150976970798) (lf 14832345229) (lf 14832345229)) (node (lf 1548473) (lf 7748272096877392019464) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 9002956955159259398182) (lf 6376054863) (lf 6376054863)) (lf 3408193)) (node (node (lf 128104447402149) (lf 9372081028500401651824) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 1044912086343385100) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255266891) (lf 9076897070334237114436) (lf 8255266891) (lf 8255266891)) (lf 3449251)))) (node (node (node (node (lf 106661890015364) (lf 954870334661230632) (lf 106661890015364) (lf 106661890015364)) (node (lf 1342130966965370923) (lf 945844441561317384) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 129207314800843) (lf 9002902897670079692812) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554572898476) (lf 9002956974950468698186) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 95118293049483) (lf 9371864802941729341456) (lf 95118293049483) (lf 95118293049483)) (node (lf 12483739828) (lf 135250735710228) (lf 12483739828) (lf 12483739828)) (node (lf 14027399313) (lf 9224317870850037137422) (lf 14027399313) (lf 14027399313)) (lf 2056315)) (node (node (lf 5704687637) (lf 7527046293573482151976) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 909835987185123398) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 7748380198661611896868) (lf 16711885015) (lf 16711885015)) (lf 3490065)) (node (node (lf 1319065) (lf 9371900852629469298742) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 91268592222216) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 9002902914162754109482) (lf 1827033) (lf 1827033)) (lf 3162443))) (node (node (node (lf 1630343) (lf 954876383787122766) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 765700456734605324) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9224470992137856385036) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867093) (lf 137453047332946) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7527046286980775231620) (lf 7379508360984463310872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 1157559255659610148) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 891803990382395412) (lf 64327135158341) (lf 64327135158341)) (lf 1144052860663447770)) (node (node (lf 117659959230598) (lf 9371846801737359360040) (lf 117659959230598) (lf 117659959230598)) (node (lf 4228341815) (lf 1157559258209747018) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 127554355527716) (lf 122610245066955) (lf 122610245066955)) (lf 3473695)) (node (node (lf 1368103) (lf 9150548940839411433544) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 7748542312855034740744) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 9076843012845057409066) (lf 1925351) (lf 1925351)) (lf 3408225))) (node (node (node (lf 92919001325701) (lf 6198817656675055681552) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524510375) (lf 738678859104550926) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322848423588720590862) (lf 9002758783581515202574) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2023543)) (node (node (lf 113811198828687) (lf 6420241642551826022428) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 1157562554328760358) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070630109380) (lf 1125993373518610452) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1153061709118619870)) (node (node (lf 14698373259) (lf 7527172396562072010796) (lf 14698373259) (lf 14698373259)) (node (lf 516157) (lf 1157560360539963508) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 9002893904764476096550) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 1035927981531652230) (lf 9150666037728258162766) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 7305550241306580729868) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551554600) (lf 111063828348996) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3441009))) (node (node (node (lf 13624254603) (lf 6862972500923845558288) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 141298250317844) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 9224254820455253835790) (lf 5436465225) (lf 5436465225)) (lf 2039929)) (node (node (lf 82209907429036952849072136) (lf 6420241643651337650206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107371) (lf 1107978977626996778) (lf 12685107371) (lf 12685107371)) (node (lf 14967038163) (lf 1107996566926999572) (lf 14967038163) (lf 14967038163)) (lf 3318163)) (node (node (lf 1288063580436160526) (lf 8043708253324154880046) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1515697) (lf 9076437670186895654920) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 134151559610406) (lf 14967070935) (lf 14967070935)) (lf 3522881)) (node (node (lf 128104447402121) (lf 141302814277665) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 90169349013516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925323) (lf 111063962566726) (lf 1925323) (lf 1925323)) (lf 3219847)))) (node (node (node (node (lf 11074117765) (lf 954870335063883822) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 17248092168) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 111060070252556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145169) (lf 134153975529546) (lf 16175145169) (lf 16175145169))) (node (node (lf 95117487743109) (lf 9372026932528314974224) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 765702107411333156) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 134149948997646) (lf 7718215763) (lf 7718215763)) (lf 69827377979451)) (node (node (lf 46732801187861) (lf 7822203205952626606120) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 13288874054) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 7305676355290286866468) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 1315079681447624741) (lf 9372062982216054931510) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 7748398197666958622728) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810649) (lf 8560199070791429079082) (lf 1810649) (lf 1810649)) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 6198790635077291409424) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 909815644810723340) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 891790796242714638) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724936103172250681396) (lf 135255500439656) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 43432789811215) (lf 9298059816646293913624) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577405111) (lf 765703206922960934) (lf 16577405111) (lf 16577405111)) (node (lf 64327672045637) (lf 11140382740) (lf 64327672045637) (lf 64327672045637)) (lf 1144052309766652090)) (node (node (lf 48932092846089) (lf 8855401018067335692328) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228243487) (lf 1157552661676752978) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 9224471005331995918372) (lf 138003407855819) (lf 138003407855819)) (lf 3227941)) (node (node (lf 161631296618535) (lf 9298140907827865796680) (lf 161631296618535) (lf 161631296618535)) (node (lf 127008023109831) (lf 9224281838754483224584) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 137450362978346) (lf 16577798375) (lf 16577798375)) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 7526983229984559317008) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218744414351) (lf 891801246435426318) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 7748398200965493506062) (lf 122609439695047) (lf 122609439695047)) (lf 13798705064518622036022)) (node (node (lf 7600842271574581174410) (lf 7600842270470639566876) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639513) (lf 1157533967294447658) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907539) (lf 1126007667169984532) (lf 65427317907539) (lf 65427317907539)) (lf 1153061708849987774)) (node (node (lf 119859250954378) (lf 9372080991117006307372) (lf 119859250954378) (lf 119859250954378)) (node (lf 499761) (lf 6272523563778688778248) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 7748524314949199642662) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 57727112241161) (lf 9372026969911710318676) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 9002650696090946486284) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915945) (lf 8560235113882099269700) (lf 136904835915945) (lf 136904835915945)) (lf 3539313))) (node (node (node (lf 1400971) (lf 7822203192758487072784) (lf 1400971) (lf 1400971)) (node (lf 7583703057) (lf 141298653020180) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 9002902898769591320590) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445950812216)) (node (node (lf 114908697059465) (lf 7379508364282998194206) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845873339) (lf 1157533969039278148) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068487) (lf 1098993765584617492) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 1302671) (lf 9371873826633658515502) (lf 1302671) (lf 1302671)) (node (lf 2105521) (lf 765686706262409224) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 9224471006431507546150) (lf 14967038159) (lf 14967038159)) (lf 3227973)) (node (node (lf 128105521160357) (lf 88519813005320) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 91268860657676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 9002956972751445442630) (lf 15772246187) (lf 15772246187)) (lf 3342715)))) (node (node (node (node (lf 9597689991) (lf 900827140340645946) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578930204810) (lf 725157614727577612) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535388921925) (lf 9076743917160580661260) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255348851) (lf 9224471026222716846154) (lf 8255348851) (lf 8255348851))) (node (node (lf 95118293049477) (lf 7895918115857467949080) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622757) (lf 891802896977936420) (lf 12416622757) (lf 12416622757)) (node (lf 12470512453668972429395) (lf 9224470993237368012814) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 69827243696219)) (node (node (lf 14429905049) (lf 9371765736944066543656) (lf 14429905049) (lf 14429905049)) (node (lf 12685107357) (lf 1126008769299300422) (lf 12685107357) (lf 12685107357)) (node (lf 9150562459341049888920) (lf 7305793448880598712356) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3375389)) (node (node (lf 99517413531813) (lf 9372026955618059157562) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284410613892) (lf 9224137723566407106568) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1777873) (lf 9224281857446180896810) (lf 1777873) (lf 1777873)) (lf 3457359))) (node (node (node (lf 1188989886728896521) (lf 7600743184681767469072) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 1157552656979132428) (lf 12684992677) (lf 12684992677)) (node (lf 13758931085) (lf 9529622542) (lf 13758931085) (lf 13758931085)) (node (lf 139104933028021) (lf 135256305746036) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1216014783430656015) (lf 9372026936926361485336) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16577454263) (lf 891803996489564198) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771155) (lf 882798990016725012) (lf 134704738771155) (lf 134704738771155)) (lf 16980599029)) (node (node (lf 14563877001) (lf 9372026945722454507560) (lf 14563877001) (lf 14563877001)) (node (lf 12819325087) (lf 1157562557281550418) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 7748398214159633039398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559)) (node (node (lf 96218610196615) (lf 9298276015816687157320) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 9076743914961557405704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 7453376426261984362564) (lf 16577781927) (lf 16577781927)) (lf 3260771))) (node (node (node (lf 7379382255801213173892) (lf 7379454313390888255504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855780697969082534) (lf 945833995731091470) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 999913480378728646) (lf 9076563774274997141518) (lf 999913480378728646) (lf 999913480378728646)) (lf 136905775308983)) (node (node (lf 9346855575561) (lf 7896044218846057807900) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 945849388893880362) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 13288128532) (lf 119311441748167) (lf 119311441748167)) (lf 1056881)) (node (node (lf 10478164998020239958036) (lf 9371765740242601426990) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564857) (lf 76974940848136) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 111061815083046) (lf 14832738461) (lf 14832738461)) (lf 3473717)) (node (node (lf 89464347826477860678565896) (lf 9372081014206750490710) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906183) (lf 765688905285664780) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110232232) (lf 9224317900536851087428) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 9371765723749927010320) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 111061479538708) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 8560199055398266290190) (lf 14027448525) (lf 14027448525)) (lf 136905775554777)) (node (node (lf 7674638256168252850316) (lf 9150485867354883948574) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325099) (lf 1157540566109143108) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 1126027458379579412) (lf 5973401673) (lf 5973401673)) (lf 3211529)) (node (node (lf 12819095695) (lf 9371765743541136310324) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 1044909887320129544) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 7748515309948968140842) (lf 14966972575) (lf 14966972575)) (lf 3211591)) (node (node (lf 8560118009301034123428) (lf 765700456466169864) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486237360290627659) (lf 7305676342096147333132) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15772262573) (lf 134153707094086) (lf 15772262573) (lf 15772262573)) (lf 3506557))))) (node (node (node (node (node (lf 1138823) (lf 954870333855924252) (lf 1138823) (lf 1138823)) (node (lf 10994736881380318609451) (lf 1157533965012746248) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 113813212455051) (lf 7453376395475658784780) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554573144236) (lf 9224480031222948347974) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1207006484530167821) (lf 9371846788543219826704) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686377) (lf 1318932) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 115458251046926) (lf 16174948557) (lf 16174948557)) (lf 9445854497302812229816)) (node (node (lf 1946361877) (lf 9372026940224896368670) (lf 1946361877) (lf 1946361877)) (node (lf 16845856939) (lf 1157559257807093828) (lf 16845856939) (lf 16845856939)) (node (lf 8120901657) (lf 1126034055449444372) (lf 8120901657) (lf 8120901657)) (lf 3408145)) (node (node (lf 270353) (lf 9371846809433940754486) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 6272640657369000624136) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729169) (lf 7748524317148222898218) (lf 729169) (lf 729169)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 1144024269602144328) (lf 11208351879) (lf 11208351879)) (node (lf 11068316686594672459788) (lf 1157515273583230988) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432139) (lf 135249326424076) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 9224416987425234813010) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 7895981166252251250712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 1157552658589745188) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130453186) (lf 11006148628) (lf 119861130453186) (lf 119861130453186)) (lf 139105067032763)) (node (node (lf 100066162573446) (lf 8855337967672552390696) (lf 100066162573446) (lf 100066162573446)) (node (lf 12684992669) (lf 1157552661139882058) (lf 12684992669) (lf 12684992669)) (node (lf 14832853203) (lf 111061680865316) (lf 14832853203) (lf 14832853203)) (lf 3359007)) (node (node (lf 94569275629700) (lf 9371900862525073948744) (lf 94569275629700) (lf 94569275629700)) (node (lf 179226167279687) (lf 7748524298456525225992) (lf 179226167279687) (lf 179226167279687)) (node (lf 9445732885817342951584) (lf 9224317886243199926314) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 7379400270195359711248) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637770743847) (lf 1157562552583929868) (lf 34637770743847) (lf 34637770743847)) (node (lf 43435743043599) (lf 90169483231246) (lf 43435743043599) (lf 43435743043599)) (lf 1135043461982617780)) (node (node (lf 113809185431687) (lf 6346436651858344083484) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505322663) (lf 17248337958) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 11408850964) (lf 134705007206597) (lf 134705007206597)) (lf 140204578889951)) (node (node (lf 12550660235) (lf 7822203208151649861676) (lf 12550660235) (lf 12550660235)) (node (lf 12819226783) (lf 17248977012) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 7453367402570055188518) (lf 8389369933) (lf 8389369933)) (lf 3457321)) (node (node (lf 1035927981531660455) (lf 9372026965513663807564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 9224470989938833129480) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 9076689904751377694788) (lf 66528037642281) (lf 66528037642281)) (lf 3309929))) (node (node (node (lf 9597722763) (lf 7600833256674315042832) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 1157559254183215118) (lf 3288719405) (lf 3288719405)) (node (lf 999912930287337614) (lf 107761669537806) (lf 999912930287337614) (lf 999912930287337614)) (lf 1144050661371592886)) (node (node (lf 82208726765350394861289480) (lf 9372080982320913285148) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622825) (lf 11409825834) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 1044946171204288532) (lf 16577667287) (lf 16577667287)) (lf 3187075)) (node (node (lf 14832607389) (lf 9371864819434403758126) (lf 14832607389) (lf 14832607389)) (node (lf 1548465) (lf 8559928836122088685576) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 9076743931454231822374) (lf 6376054815) (lf 6376054815)) (lf 3440961)) (node (node (lf 97318121824393) (lf 9372081032898448162936) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502109321) (lf 9395404812) (lf 119310502109321) (lf 119310502109321)) (node (lf 8255266859) (lf 9224471022924181962820) (lf 8255266859) (lf 8255266859)) (lf 3473785)))) (node (node (node (node (lf 9463472261) (lf 954870334929666092) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 1044923633363648520) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439435) (lf 9076689873965052117004) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200477232) (lf 9076743951245441122378) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 112710479093899) (lf 7896134284241535614992) (lf 112710479093899) (lf 112710479093899)) (node (lf 1491124) (lf 141303753916436) (lf 1491124) (lf 1491124)) (node (lf 16174948497) (lf 127552879132686) (lf 16174948497) (lf 16174948497)) (lf 69827377979507)) (node (node (lf 29139004497941) (lf 8043555127638289121320) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 1157536168196784198) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 91270471270436) (lf 14564384921) (lf 14564384921)) (lf 3522833)) (node (node (lf 1319057) (lf 9371909859828724056118) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 9224119709167897591816) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 9076689890457726533674) (lf 1827025) (lf 1827025)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 1117009268907638868) (lf 13356032135) (lf 13356032135)) (node (lf 11611234469) (lf 882794047046451212) (lf 11611234469) (lf 11611234469)) (node (lf 14832738507) (lf 9224479999337111142412) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867061) (lf 9076897078030818508882) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7527046286980976582788) (lf 9371765728147973521432) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1396180759832100919) (lf 1157560355171254308) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 46734814781461) (lf 909818389160312852) (lf 46734814781461) (lf 46734814781461)) (lf 1144052860663447738)) (node (node (lf 117659959279750) (lf 9371864816135868874792) (lf 117659959279750) (lf 117659959279750)) (node (lf 4228341807) (lf 1157560357721391178) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 134151425392676) (lf 138003676356819) (lf 138003676356819)) (lf 3490079)) (node (node (lf 30239724216359) (lf 9298122893429356281928) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 8560199052099731406856) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892547) (lf 9224416965435002257450) (lf 1892547) (lf 1892547)) (lf 3440993))) (node (node (node (lf 110511187370117) (lf 6346391609265000529936) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524510351) (lf 747686058359308302) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 7231889366900686536718) (lf 114912858300615) (lf 114912858300615)) (lf 69827109511255)) (node (node (lf 6420178585566483398790) (lf 7379472334386467536924) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 882798996258062378) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269653364932) (lf 891820483057057812) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153061709118619838)) (node (node (lf 102265185861770) (lf 9298086849239174463532) (lf 102265185861770) (lf 102265185861770)) (node (lf 516153) (lf 1157562559563251828) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 9076680881059448520742) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 1384489) (lf 9372026966613175435342) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 7748272099076415275020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361843598065704) (lf 9002920942854914785348) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457393))) (node (node (node (lf 1171595) (lf 7379481334988652527632) (lf 1171595) (lf 1171595)) (node (lf 7583703085) (lf 91270269943828) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 7748524301755060109326) (lf 7583965263) (lf 7583965263)) (lf 66528440393833)) (node (node (lf 82209907429036952849055752) (lf 6715398556030482104350) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548475) (lf 1157560355573907498) (lf 1548475) (lf 1548475)) (node (lf 135804116164807) (lf 1126010965704917012) (lf 135804116164807) (lf 135804116164807)) (lf 3350935)) (node (node (lf 1288081172622204942) (lf 8855364992568851546158) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 1515681) (lf 9224011622776840503304) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 135251071254566) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 97318121808009) (lf 725156514947497992) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 6272640659568023879692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925291) (lf 9224281872839343685702) (lf 1925291) (lf 1925291)) (lf 3244411)))) (node (node (node (node (lf 13221601413) (lf 1080971124630487086) (lf 13221601413) (lf 13221601413)) (node (lf 837765199746654346) (lf 1098966828892192776) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058123378647646346) (lf 8560235083095773691916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175145137) (lf 135253487173706) (lf 16175145137) (lf 16175145137))) (node (node (lf 95118293082253) (lf 9372080975723843518480) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 1157518573728776228) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107619411) (lf 135249460641806) (lf 6107619411) (lf 6107619411)) (lf 68727732068443)) (node (node (lf 12282224793) (lf 8855220874082240544808) (lf 12282224793) (lf 12282224793)) (node (lf 8389107741) (lf 17248600134) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 7453250307880231714852) (lf 16711885001) (lf 16711885001)) (lf 3473689)) (node (node (lf 160531650773029) (lf 9372080996614564446262) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284611965122) (lf 8560054936911655288840) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1810641) (lf 111062083518506) (lf 1810641) (lf 1810641)) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 6346364587667236257808) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 1157536164304470028) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 909805195020632078) (lf 14027432077) (lf 14027432077)) (node (lf 13724918087124272185396) (lf 137454523727976) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 43433863553039) (lf 9371846792941266337816) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 1157518573862993958) (lf 12416639143) (lf 12416639143)) (node (lf 64327135043605) (lf 1098969576328445972) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 10330573028833030774804) (lf 9150548923247225389096) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341855) (lf 14094180434) (lf 8523341855) (lf 8523341855)) (node (lf 14698569931) (lf 7231889380094826070054) (lf 14698569931) (lf 14698569931)) (lf 3309861)) (node (node (lf 161631833489447) (lf 9371927884122838220872) (lf 161631833489447) (lf 161631833489447)) (node (lf 127007486173319) (lf 8560235080896750436360) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257863) (lf 9076897056040585953322) (lf 15638257863) (lf 15638257863)) (lf 3162467))) (node (node (node (lf 110512261177481) (lf 7895918111459421437968) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105904783) (lf 909815644944941070) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 8560054940210190172174) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672231)) (node (node (lf 7600842271574581174406) (lf 7895990175650529263644) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639157) (lf 909820594022334506) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 909835981346619412) (lf 65426781003847) (lf 65426781003847)) (lf 2105473)) (node (node (lf 119859250970762) (lf 7379508373079091216430) (lf 119859250970762) (lf 119859250970762)) (node (lf 466993) (lf 7305541231908302716936) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 108862791794726) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 57727112224777) (lf 9372081013107238862932) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 9076437672385918910476) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 115461874925636) (lf 132506789159081) (lf 132506789159081)) (lf 3178869))) (node (node (node (lf 1663115) (lf 7895990169053459496976) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 107762944606228) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 9076689875064563744782) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445145505848)) (node (node (lf 97316510998665) (lf 9371765731446508404766) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325099) (lf 909834887673495620) (lf 12819325099) (lf 12819325099)) (node (lf 16577716439) (lf 1126015363751493652) (lf 16577716439) (lf 16577716439)) (lf 3514795)) (node (node (lf 1564831) (lf 9150666020136072118318) (lf 1564831) (lf 1564831)) (node (lf 2105505) (lf 891787497707831304) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 9224480013630762303526) (lf 17114587351) (lf 17114587351)) (lf 3293509)) (node (node (lf 128104447385737) (lf 141296371138568) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 9076545758776975998988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175161517) (lf 9076743949046417866822) (lf 16175161517) (lf 16175161517)) (lf 3391869)))) (node (node (node (node (lf 1122439) (lf 954870335869190202) (lf 1122439) (lf 1122439)) (node (lf 1053944579064422538) (lf 1157503178955145228) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132458688581) (lf 9224317869750525509644) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679251) (lf 9224480033421971603530) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093893) (lf 6346436649659320827928) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443187381) (lf 909817295487451172) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 9224480000436622770190) (lf 120410953392339) (lf 120410953392339)) (lf 69827243696187)) (node (node (lf 12282224775) (lf 7600959370658021179432) (lf 12282224775) (lf 12282224775)) (node (lf 16980091067) (lf 1157562556476244038) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 107763145932836) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 95119098552453) (lf 8855365006862502707272) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 8560235099588448108586) (lf 2105561) (lf 2105561)) (lf 3539279))) (node (node (node (lf 1188989886728962057) (lf 7895891089861657165840) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611185293) (lf 10805673996) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 1098956382188765198) (lf 14832738445) (lf 14832738445)) (node (lf 136905641074869) (lf 137455329034356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1216014783430770703) (lf 9372080980121890029592) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1499303) (lf 909818394999078950) (lf 1499303) (lf 1499303)) (node (lf 121510330785989) (lf 891806189405683732) (lf 121510330785989) (lf 121510330785989)) (lf 139105067245789)) (node (node (lf 14564139161) (lf 9298275998224501112872) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 15570575464) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 8560054953404329705510) (lf 8389369947) (lf 8389369947)) (lf 3227943)) (node (node (lf 127005875314855) (lf 9372062992111659581512) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 9224317867551502254088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 7748524331441874059332) (lf 15503777959) (lf 15503777959)) (lf 3309923))) (node (node (node (lf 7379454313395251101828) (lf 7527028265980833103888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 792729753094504590) (lf 1044923633766301710) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8191291231262545068174) (lf 9224137726864941989902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204310323383)) (node (node (lf 26939175854093) (lf 7527172387765978988572) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622761) (lf 1157540564364312618) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 1098987168514752532) (lf 135804250415315) (lf 135804250415315)) (lf 2105599)) (node (node (lf 10478164998020239958028) (lf 7600896323561772761134) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 639585915219591176) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 9224281855247157641254) (lf 16980353181) (lf 16980353181)) (lf 3506487)) (node (node (lf 97318121824421) (lf 9372026973210245202010) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 891789696731086860) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129196200) (lf 127556503011396) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277175))) (node (node (node (lf 42333143965709) (lf 7896044212248988041232) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 115459526115348) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 111060204470286) (lf 14027448521) (lf 14027448521)) (lf 136905775456473)) (node (node (lf 7674638256168252850312) (lf 9298059819944828796958) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845889723) (lf 1044942876494856260) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 16375513108) (lf 8120901719) (lf 8120901719)) (lf 3293449)) (node (node (lf 1318945) (lf 7822320306140008218676) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 9126969352) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 107763548586026) (lf 17114587295) (lf 17114587295)) (lf 3227975)) (node (node (lf 8560118009301034123400) (lf 1157518571849728008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486246156383649867) (lf 7748398199865981878284) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16980517037) (lf 135253218738246) (lf 16980517037) (lf 16980517037)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p27809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b840a186430c4e16b436f86e50b3e16645a085db0bb214fc264843d0c1a02344c4453f80f6189c36f881b09860a4c034853f008a0144006453f8dbe1b8c4ca86e1132e1b5c2d1859f06ee0dc40a083ef115e061416a85070cf21f843f186f10de61c7c3fb87cd0a7e051446d854b062e057a29fc6df0dca264c370899710361b5c4c884a70a7e0eac35d898b06aa0c56237861284df1b8c37085ef0bd6089c0a186430bda1b7c4ca86e51326168c2cc859106ea0dac1218ac90c1a110478184c3130e14f42e28991168a2c9c2908b34844f1b7c37189950dc2265c13783150c4e18b4113898d0a8e150c5a047b180de39ba2a1c6df0dc2265c3718995062a18b44c68627044e09bc2f686e51326168c2e385c5123a150c4c34757951e19bc54245478bda16b437286e30dc2168c2ed85d90a870674781860c862b0c547498226862b3a4c4ae426f8dbe1b8c4ca86e1132e25f4322862f12ba089e03d86df0dc6265437289930dc2265c36b859f0b32050c0c8823f129618341378315044e10f43ab84d10dea26343fd862d0a861aea0a1c37106d60aac147408d8dbe1b944c984730dc2265c2a3807b0dc6265440d86d71e86236c04b808d013a21f40c38275052600340a281431e76264447b88af0ac6141c2c487b10dea1f3c3074f438a8e1b5c0c18f41862e1aec3fe86f70e4a057a79fc5ab0ee23a863f587b695931b7c37189950dc2265c37285a30b320dd41b582430c0e18342d685ed0bb211041c88643131a18b45644a678dca1b842d185990032181c30685ed0881257636f836b0b320ddc0b488db1036168c2c88a8b1e7a2b247508f3f12ba003458c806f00ee299c22f8b2d088e262a79fca8b0dbe0dac2cc837702d2236c79d8107115d3cf618082929e77167c1bb8371003e05024aec6df103616641bb837106d62a2c0b488db12ba003475082ab15923cde180828c9d431b7c2cf837706e23a84008898d028204444574ac995d6291436f837506d62b24556495d948a1b7c2d1837706ea0dac4ae807500de16fc07e8f37039621f40f1807d0486252a79cc07500192b2612182231295257656486df06ea0d8c03a806f15d6299c12d824912b93cde53386df0b460ddc1ba8a1901fe037443e4f35860a0a4a799c6210b553cc603781569e5f0c140a74f2d82ea0542795c06900193ca62d1859f002e003c1fb4f278e761bee3f586fa9e4b000c2cc837706d60544766c09302d11d0e3a18ecd074d3c8e1ba8363005e00a412d4f2189e20f0278fc02d07813c76037800c9e370a5c0cd4f199512040c59c4f1786061aba78ac6e50dc217bc3024f138db613fc2b0858887830df41e04f118b221192787c06901513c3628884ca91f30dec23f856f14da23e42d384050a220e72518ca2f14620de2781c3910aaa1102536c54d0a9e0e72535ca6d14d60de2727c5ab1c9e082247cc47f1e06169a478c8f9016e02d447848f991f202cc4b04f0b83f60804784c5b903993c1e1bd839a9e0b06741004f0387aa117a780c37d075e003277fc06901492ade37c87b48f372adc0ac47598a8e089c21187590f661e6a77ec1ff005e0fd277dc5eb0c153be617d8ef785720a4a77ac5eb0c11289e13f8321033a28965138a2506f13bce13f8321033a090a558cab115660de2778c5b90b653bbe190827f06f12ade39283590dee1daa538ca6f14e20de255acab5156e0de2745c02f001929d65398a7506f11cfe1ff8e8b04151cf62d5873d036902fe05f873f0e0b1f743824eed8606087a1dcc37d07713b163fc871e8ed318441ac87cf0fa21da23f7c7dd0fdd397676283a48f031eac3c046eb8dd63972775c24504193ba6124820c9dcf06d4772c1991dc73a7439d49a58dc6167c2cc862709a212dc4d24ee180ce3a9a4ecc6e50dc62762377c6ef0ea53b7e3a9838b1dbb1bbc3bc4edb801a00441214ed98bd23b5e2018ed59d160832769ce7f07493b4637787429d9f1d0c1d48ecd8dde1e0a765c4f1005a04ba764c011034d3b1e37286e30bb2176c1e181cf074a06d4762c7810f561d02761c013001927662e485cb13b13b060098e689d233a442d54ebf8fba1e4275ec6ef0e713aee2f585b29d730dfc00b842d07393ade12186069d6b066c759ce9d0e953abe37286e11d5d3ac600f800c8f471eac3d147a18f921e82757c22f0c0d3ab61eb85d89d5716ac39ec73d0fda1ee2754c1d303313a9e00b800c9d4b044c5454ea38dca1b8c2d1859f0b6e0fbc2f04ea18b3e166400c84d09d3f130c3214e9d8fd61cc274dc6e90801393672687909d33010c07f4e9781e2007403380d29d2b082c11086069d271b8c37082a50c893a463df8e8f9d12100a746c7bb1cc93a2e3a88e898f561e52374c7950b561bb43df41b38dd21cf40d94e87870216ca742ce7305253a0e033802900193a061d48e7f8efa1e3a73ec4011cf70e3c3c68e798fd61dc273bc6e30dbe13bc3314e759cca2d22739c2ad037139c63a686e90e7a06d2737c025001939b600785b11cd7019c734c01d0019399e033800c9ccb186c2d54e639c960832730c5ab0752397e3dc877d8fda1df272ec74f0415396e2d58e4f041939663ee874e9caf1eec2d54e558dc61b844ac89710c5e25ca729c4f1094d39462d58e4f8e9e39363ee87ba9c971d34724c7ed0e79391e2de86649c8b11dc13985c90c21) (q (ReplayFast.packedGroup 6 0x6f413140e78dbe1b9444a800700021d8445e818500f624f40198271003e39a437386f30e1203bc07384710162273c7808f528dcf00cc36f86e30dca278c16a8507030a1b9a7a9c6df0dca168c1ba837701fe22542cf859108e211e423a89cf1376084c22f842d07dd1d8679d8f528df31be43b04f539e2e1b9436f88311e553c5e2cf837706e2003c0a04efd8b46166403b8440960f1fa43d98718943328641e38b0692cf01cc4b34ea58b923bf257ac2c90cc911ae37286df08e611ac4e742278c5e089a4c3cea5130e2bd41e48b00925b1b9436f892d0b8a3c5a496c6e50dbe24b44dd4f0586ea0dc478249c98b8e27227a8c6e50dc61b842ec8f4f8b5a181a7a6c5ad0bb11bd637a870a9e971ffc3934f49827622e40b047db8fda1f6a7a3c1e303513d1637186df09f2198a044c08900193a964c383cd1d493d0e036800c9e83064c47b838c9e2f172c49e492d8b8e24b277ec03714213b7637086df0dc6279c37289e50b46167c1fb89c10b8a00d45084ea5878e2c4a734c6e50dc6178436f89e3117a24f44dd85cb00722842728c6e50dc6168c2cf837506e207ec1f785b90bb139363178ea4968b00ac0064ac9940e0e2a55dc3e907312a3e1c78a0791ee0662501c6e50dc616e40f685da939300cc50849c7801e00324e2ce5f0b55270e01280fe932b168c1bb8375015e02b403380fe9323168c2cf837506e2011477e498d8b460ddc1ba80570201262e37286e30b7207942ed49818dc21b7c78b492f89fe19e22a1c5ab1c9a0ffa109c6e50dc20dd41b5860d0426150c78a85479d26090a2a1c2130dc21b94306837506d626044c586df0dc6272437089cb0c5a27142a182130dca18344e3819d125e18142e38547168126062a182130dc21b9430686df0dc627244e388e3033a24bc30285c70b5a176c5a145438dc21b7c37189c91396260437b854292cf009c00648e38dc21b944c6860c911b0e2c3fdc8f7032d1bde37186e10c89084e03d86e10dca183411f82130062259c36f89c70dae1fec4718097111a061c13a847b01de1c3437b87d30c1d259e37186df13921b844e5837106d6189c31782ab130122e638f87f90e25084e37186df13921b844e582130c5e26444c042138dc21b94306823f0dbe0dd41b888b90402084c49748b98dc21b94306823300f61b7c4e386d70b4616441ba83630b8618142f687fb11c6025c446818704ea11ec30987d30dee1c3407580b104c2118c4b380b713851fee36f86e113961b5c0c1854b1e81084e37086e50c1a1b8c36f89c91396271c36b82d304e6171c45c809711c6152c18b82130d76161c3fd861313271bd43e748b98dc61b7c4e486e5138e171c13982d30dae167c1bb8371111a11ec30987cd0de61f8c33c8507028222e24c8c6e106e21b94306823f06d6263e31382aa931b0dd41b5898b9e2a090a4c4c6e50dc62d0c55681f70bc1261e5038a03078a28423c3c67907a21f9c3e8878692fb08fc303495d802a00324a5c37506e207f40ff80111cd124760fb81a691b73cec00648af8dc61b84321487d9dc203fa40dc4c90f9713c4096477780ee00323a2c0ef0e121bcc373c715027118a61d38501871a065673c877a811b167c1bb83710281014604686df0dc6265437286e10b3e1664302819500a21404282898d130e0e44264435784ea0c4623d8612844f0c4435d4051832a1b94370808d0c0a181c36f859906ee0dac113805111b6028c0b4405180a21b7c37189950dca264c37089970dae167c1bb83710a960c5c35d82130fee0d5c16982d50de2247445787cb0282184c02c8477130d089e36f86e3132a1b844cb859f0b32189c31684cb1319084e18b854b0cf21aec3f087f90fed065637286e1011a181430380510dbe1b8c4ca8993132e1b5c2cc837706d6065448e82d304e618a410986790fc21f8c37886f30fee1f34309858508f61aec43e83170136089a109c6e703221b94370808d0c0a181c36f86e3132a206c2d1859f06ee0dc427f85010a0a141c4c7898d130e22bc1c881411e76013c278800d07da0244149821315911b9e31486df0dca264c0ca891d04e61b8c4ca82d300a21b5c2cf837706e21b9c33c85870a0e184c45787cd02821bcc018874503b918a60ca808d0dca1b8430382210c0a014436f86e3132a265c2cf859906e20dac313862d0c5218bc4c6897d09a20aac215839105263abc2f082eb15c62c9c2f48e5104151b9e36f86e5132609cc371899505a61b8404686050c0e014436b85a306ee0dd43f187e70de61bd43e687470c26077423d803110fa026c080426f871e1de475e819a832b1b94370808d0c0a106c303822100a21b7c40d86e3039e09bc32186450b6612a42618295033a06542dc86e715551bb677181b68dcf064c39887370dce1bb439d8777071e06dc55d48f78e6e1ce63d5877684df1b7c37286e1011a181c1b8836b11ee09bc4be4195954e2c040ca87391dba0e3a47bc6df0dc6265437089970a8718bc5a3453f8b7e16ca028c6df0dca264c37189950b8a261c2e3891d0b86023440d8293051e1b94370837506e2181c302819d04020114028800d04260244779426f833a0aaa113c16911b5050e1c88642811b1b7c37189950dca264c1ba837106c616b42f7822704de02342e185c70b8a24744c3820103fa01140e68e6d04c1023613782270dc6) (ReplayFast.packedGroup 6 0x239208dcf151de50466008800c81d31dc41c740e3893e1322070c36b06ea090c06dc6e50dc21832028c6e10dbe1b944f283170a961b8c4f186d706e20dac02886f10fee036c11386bb131e260a06dc0510de21fdc3cc86e10dbe1b944f283170a96025441886e313c61b5c2d1859f0b3216441bb837501b6004407086bb0c4e18b44ea80e3042618142f684d107060f6422e846b084601fc44a80fd00863c72071c6e50dbe1b844f286e313c60c5c02886f10fee152c36b86bb0c5a275407080db0022025441883911dfa3ac2070c19100a21bc43ad86e10dbe1b944f283170dc6278c07180e1130618bc167829881c7036c00880950dca1b7c41885a306ee0dd400f805f1e3a03f2070c0db0322014437887550dbe1b940ce81e303ee254c07086e50dbe20c4037894a81c31b8436f86e513ca0c5c04a85a306ee0dd407e889500fa09b45158225143e080c37340df80e6003206dc0510de21b7c37280e90c4e037c07186df0dca014437880e101b6275206fc6e50dbe03844ea85a306ea0ddc04a8101112a1e6437089e50a96167c2cc80df09a20e0c1c8821300fe11d421140e98dca1b7c02886f10fee1b844f283170a961b5c35d40df8dbe1b941bb83710b3e050445e810f1306168c1ba8095020222544dd8e6901be067403e895281c726ec36f86e50b460dd41bb8095020222542cf8371028227dc01a88bc81c31b7c37287f70dc2279418b854b0dc6278c36b862d0d75037e36f86e50b460dd41bb8095020222542cf837113e200d40a088bc81b71b7c37285a306ea0ddc04a8101112a0144378871f0dc2279418b854b0306036c1c8821300fe057a06dc59f0b323a4c26840518dc21b7c37289e5062e060c04a86e313c61b5c2d1859f0b320ddc1ba87130fc2037c4c18051117a141c16a8139026e00c4088810113aa22540198035127a26ec0708191033a254c03e80e307ee036c26840e384da0e0c1c8821308ea1d62070c6d706ea0dc41b582ab0402036e31385c30cf101463f080950dbe1b8c37289e30dae168c1bb837501c6276c27f8051112a040458c805300aa24f42f082d3147a038433b40518dbe1b8c37289e301c6276c02882d3023224f2028c6df0dca037c4c180e313b61d940c186e10dbe1b944f283170dae1f8437189e309fe03a41ac87ad0b3e0ddc1b8836b0282046402880110f960aac313867880a33cec1bb83710b3e050406d86df0dca20c402f800d0dbe1b8c37289e309fe1b844f2854b0306025436b85a30b2201444838567066a16244bc847508e2084c4e78efd0196101c1ec845e80a31b9436f811700a20cb40a3899c82330ddc1b8859f02823cec36f86e30dca278c27f87ad0dc227942a5818310621b5c02c804d137611e42c48f130ace277c4838149001903a604a86e50dbe20c42cf837706e209c41368269127a254c4bc8ef30422050402688da81c71b7c37287650dc2279418b81830dc6278c36b8119023a046c483805105960ccc1ac86df0dca037c4c18729030602542d1859f06ee0dd41b8814101c6225407e80b102d9038e04a86e50dbe20c4138826d04d224f44a98979009a3bcc108800c81bf1d9439487130dc21b7c37289e5062e060c04a86e313c61b5c2d1837706ea0b3c3b388bd01d2160427f89db02320474483805106660d640b980b101fa225407186e50dbe0d4406f81730232241a071c6df0dca1b8c4f180e90a0a26ec27f89db0b021c4c3b388bd059e1d9439486e113ca0c5c0c180950dae046408e890700a20ccc1ac817304e2038c49e805913e103a636f86e50dc6278c3898767117a0b3c37089e50c5e0a543f08707030620c436b859f06ee0dc433c8af5022a050479d89d500621f2c006816f1632225472680e901dd393604a86e50dbe11d423c821313760e4477e40e98062025437286df06ea0dac1b1827104da09a449e895312f2016410889bb048611e47a380e90162096a58cc05300aa24b20b7c3770dbe1b9437189e30e261d9c45e82cf0dc2279431786d70fc219d43b28729062e060c04a85a306ea03844ed8119023a241c028833302da0d6405880df163103863d687290dc21b7c37289e50a96060c04a86e313c61b5c2d1837706ea194c0288117120e159c2c4816f0162038458cc0fd11292bd636f86e30dca278c37089e50c5e0a5437b8a8a8f97013c026892c8ecf0b3c0c18507021e04da3abc75715151d1e37186df0b7a2bd20ecc1d90e2e1f443a34761830a3d22379c6e30dc23a7a185c35902721d9c073c7e50e29025603480e70dbe1b94418800d002e00543b088bd0dc2279437189e30b3e16641b8836b1c9a1bdc749862701ce1b7c37186e513c61d8445e82d50a0e1b8436b859f0b320dd41b8800f002e2c6410085c30cf2190c72887e309921bcc3b387cb1eaa1b7c37186e513c61d8445e82d5030a1b844f286d7051606ec4ce897906160cbc1ac826904ce225404a89529633005c00787610dca1b8c2d1859f1ea5286650c8b188c8f13243234f5581ce1b9436f88311e561b943b086e30b46167c1ba8371002a003c00b81fb1ea739a479483ef1e2316dc2ed4e4d89a20aac4ea8e4d13051b9e37286df06ea0d8c058824904b625e2073c0e7004a168c1bb8375003e03fa073c025005a168c78880e70dbe1b9444a89cf0dce25e4780c0b714c91b9e1ba8363037b))) (q (q (ReplayFast.packedGroup 6 0xddc2cc836b011e00c40a1816911ce060c07088bf05aa141c31740e18dc21b7c1b5859906ee050c0b488e70306024c04780e1023600c42e186e31066168c1ba8055112e190c006847500fa01fc4aa89cb1e0601e42a3447580a211ec13a86d708e913563d987d306ad050e049808f01c200c42e186e10dbe014436b807b028622fc02a8897030e09d423d847581de1c343d987d30c21050e37086df0dc6279c28382d5011e00c40c286270126170c33940e18236024c0478a030b86189c37086df0dc6279c02886d706ea0d8c4e084770a0a03840a188bf00ba0b54078867904c61f8c4bd87e504d6159a0a1c6e10dbe20cc03488da81c30dac049808f0dca1b8c2f081f70dc2046c36f883306ea038445f88db1ea201d412140e18126023c37286e30bc207dc37086df1382046c018862713ce20cc02886d706ee168c2cc837502620b5402e853f01fa0e0c006807100e61104070411b811e024c2e186270dc21b7c37189e700a21b9436b814313821784282804d009222fc44b82d50235050e37086df0126170c31386e313ce014436b804f009622fc44b82d50a0e046e33c87e30fca02563e68356811f024c37086e306ee168c2cf859906ea0dc40a08143011e0fbc04a82cf044e00540fd82bf1036190a047c6e10dbe1b8c4f3837706e2167c0a088bf0a0e0b5431380930b861b5c33c87e90f661c640c281390286168c2cc837506d611d40478391044e05a408088e7112e1d9c01989851286046c06d42278dc21b7c4198f2a811f1b8436f8833028611d436b86270126170c1bb83710b3e050445f86e313ce108c2cc836b13ae0e7408888e702d2023c1134475872622ba0a1c6e306e2024c37283750bc217642dc8e9303f5045e045800c81271b8436f86e313ce20cc02883770b3e16641b8836b022e05a4034814308ea050445f84d5138217145088035112e024c00644d58dc21b7c1bb814306d6166408b816900d220cc794800c88eb050c1b5859906ee045c0b480690dc21b7c41989c68287007c36f86e11e7622fc37189e700a20ddc2d1859f06ea13544e0899107ea250c01489c901fe225a08bc6e10dbe1b8c4f3805106ee168c1ba81171e7622fc23a84d5028627040808991112e27244a14475803e045a0a1c6df0dc2045c79d88bf0002001c1bb85a30b3e0dd423a84d513820fd40a1802901fe029a26ac6df0dc23cec45f847507061b8c4f382d50c4e014436b83770b460dd429f80351386225a23ac6e10dbe0ddc2d1859f06ea0fdc76e89c1112e261c01480fe822f1b7c37084ff130a1b8c4f3883300a20ddc2d1859f06ea0dc408b847502820fdc45f89c11dba17144c388971422025407f803900ce250c10081a1001911d608b86df0dc2239c0c186e313ce01442d1859f006211d416a850709aa17142e389c112860fb402b8095112e01ec13a847b0e89135637086df0dc6279c23a850705aa00c433b88e688eb00c408b86e10dbe239c0c186270dc6279c02886d70b46167c45f84d507da015402c8095112e250c03d827508f6171c16980ef08ea1c3427887b313ba1fa449744d58dbe1b8427f88e70c4e1b8c4f380510dae270423b85c50a0a13544a1827305a619e43f187e50acf1f3430944d58dbe1b8445f898510660134029800d112e1b8436f806900ea28f4779807d12a911d637086df0b3e1664264847513ad045e36f86e111ce060c31386e313ce014436b83830de6159c4e084770b8a141459a8675006214fc1e8834f05960b543c28789132e22fc3ff87b30e4e1fa408e81170ce2277448484d502e119d602886e10dbe1b8c4f385c510660ddc2d1859f06ea0dc40a08a11117e00d444b887d0201159e36f86e109fe261447386e313ce20cc02883770b46167c1b8856702820fd445f8095002e050c4ca8f0512862724044889682871b8c37081428acf1b8436f86e313ce159c316c2d305aa250c02c88be8acf0f6401886f30c4e1b8436f86e313ce014436b862d117e141c37385c71286015c44b827508f61bc433a870713960e444eb81111502159c53d4707830601fc3a246f180a211ec13a86e10dbe1b8c4f3850703061f8c3f487e50f661c2438c80ef027601fc08889cb0722275a373c6e10dbe1b8c4f3862d117e141c01886778306189c339c6d70c5f19e43f487b30e3204e2316c3d900621bcc0c186270dc21b7c37189e700a21b5c02a8059112e250c13a847b0b8e2cd458985670ce61f8c32187e507221c244e5807f01dd159e37086df0b3e164432684d709f6277229fc4770b8a14143c344ff8dc61b8423cc2950c8911d65428b01095e2cd2138c5b50b65084e75289c0812b09c404a837d0dca1b84109860c88e313c409442138426089e37186e1044e190a14cc37d00260f641cc42138b46166422085ed042509c604a837d06ea0dac1388299048511ae25486428847061416a8507026e2c1c33c432d8f661c92167c6e50dc63c42138c09506fa09c414cc00d03461bda138c36b0b320ddc0b4837d11c617f429f837506c60c040a78269843e05d41314227872a0032112c37d1ca5084e37286e10c0d05be37286e10bde181a0afc37d0a7d025604a8e9311c5025603b80750b4601bc37286e1115e3c0c0af80950c0d057e1be85a30b2216b423183bc812b0dd41b5854680a31b9436f859906ee0dac04a805102d2) (ReplayFast.packedGroup 6 0x167c2cc837106d60aac0a0814309a2261445f80e11515026604780430112010437086df0dc6279c028859f0b320dd41b8836b055602644c285c7128608040fe83d900b2031426888bf01c3044c4eb408f80861b8436f86e313ce01444e085c5011e02660208b43154e1b8436f837106d609ca047c6e301121b940de40438322022402180410dc21b7c37189e71066014437283770b460dd4047889701fe03f40088099138217144c4811701c206f62db85d8822f045c1cc409980821b8436f86e313ce01441ec83df00ae03844a185c71685023e04480410dc21b7c37189e700a20ddc2cf859906d6023c008809902d2239c0de83d907be134407089d716862a2c52281150b8e01f44c28943033a25520dec6e10dbe023c018805108f602241cf86e313ce1b5c4e085c50a0a0f3c26a878881c31b8436f86e313ce01042cf859909a2275c07084b106222bf4580866f161203be2dd8e7681c32a2c53c8757095a16ec73b8a80811f010c37086df1066023c06dc0151e5502660218226811f1b7c370837706e2167c0a088bf0322022402080510b320dac0b481bd11ce044408789d7130a1344047807d00fe25544e5819d0722250c1678212811f0e0c37086df0dc6279c028837106c627c407780331382250c1c88a2701b5022637086df06ee168c2cf837506e2022407f889701c2050445f81bd0132076c04783f483b7038436f86e10b460dd41bb808901fe225c37189e700a227042e281db14c2284406e8a3c83b71b7c37085a306ea0ddc04480ff112e023e4c5808e837b288c4fb80dd149504e6216806d014d038637086df01c2239c03d85a306ea0ddc04480ff112e1b8c4f380510b3e0dc40a088bf037a076c1c180ef13820774019894302722a220eec089142903be283847b04ea061c2e2803501de0f44387876f0f15076e36f86e106ee0dc42cf8141117e01042d1859907de13444e089d7006a04444fb41bd80821b8436f85a30b3e005c00a83ef028628644e040e180861b8436f883300d2003404f809d03ba2552044c6e10dbe1b8c4f38051006202242e285c71382250c0de805900ae22fc44b818505aa141c23d80e10e8904e602086e10dbe0dc41b588e70222043c4eb898507220aac0ce80ae81c31b7c37080510dc6279c04485c51382171c4a18057112e03840f1808e81c301ec02886df0dc21b8c4f380890b8a27042e3894300b222fc2e1837506e207f404c80c580821b8436f86e313ce1d1c3ab409980821b8436f83770b320dc41b581690556239c087898481131b8436f86e313ce038431680e1037a04e41f480990dbe1b8404488970062076c3ea876f0e921f3c3e887e70dc6279c36b80c5128601640fb88bf0a0e050c33c41db80a21b5c30940c583b606b4047408981c2010c37086df10660ddc2d18375009603f406281dd011225520eec6e10dca088430640c58dc21b7c4198116813300c402086e10dbe1b8c4f3805106ee168c2cf859906ea161c2c2847b08e6225c4e580fd00ae015404d809900f6250c45f895511ce0b4c18987610222031209cc0e1037a014437086df0dae0ddc2d1859f0b220dd41f681390c2211ec2378473112e274c4e580fd085a117a09cc0e100822d0c0de80310dc21b7c37189e706e20dac3e787d50fa21dbc3a48139117e01644a182d303ba0644139ca8505560a5c4c241398e2e27b437086df0dc6279c16a8507027106f602886e10dbe09cc13a894300ae225a070c03100821b8436f86e313ce014436b89c108ee141407088bf037a2d0c542831107a21e243d987d30c22391413a894300a6225a188c0410dc21b7c2cf8599070612dc06241bd8dbe1b8407088bf0dc61b942f081ed00a6225c047c5a30b220dd41b1808e81c31b8436f86e313ce2704282805108ee00c437286d7030a0b5409c87190e361ecc3b787e90f1619e41e8838301c217840fb814380821b8436f86e313ce167c2cc837106d60aac26889850c62275a070c6e10dbe1b8c4f386d705aa27042828031030a04e402884770e361dbc3c583cf0f6a168c2c88a6101c21624224846513a5038602886e10dbe270423b80310dc6279c282818505aa04e438d876f0f160f441c186d70e321ecc3f486790082167c2cc84b50189010e00f8042818b13444eb408f88ca0382021c02d00a21b8436f86e313ce010c4e085c50b4616440628a611626023c593845f088e274a062c6df0dc2168c1ba837701fe225c02186e50dc616441b185e108ca06f4062408f8dbe1b842d1837506ee03fc44b80510dc6279c02189c10b8a00044198a611422261c06e8399085a28f2021c0430dbe1b84047889706ea0d8c01580e184c6031637086df13a63c044bd40938fa61ecc386408f86ee168c1ba8e9880831b8436f86e313ce014436b86270126170c0478f3b117e0b5428386790fc61f943e680c500820d5c44b40438b4616441d7846480831b9437183770b460dd407f804300821782062c0e100f61b8436f86e313ce189c0478f3b117e0b5404985c30dae141c33c87e30fca1f34384818500a202c408d8897018a031c4bd89d304d60c5208dc27508f603aa070c0510dbe1b8404780e1112e09d436b86e313ce189c79d88bf05aa024c2e185070cf21f8c3f287cd062103861bb85a306ea040400e80fc811f024c2e186270dc21b7c37189e70dae)) (q (ReplayFast.packedGroup 6 0x16bc2d686e50dc61b842d1859906e20dac10e8291004a00341bb81a30c0a11041ca86788e3f1fac39881968e3739243b947199e7e0e3a38bc20f0c0d0dde2d78315001a0dd41b88ee1001e00540fd8ea282d33c5c1bb859906d605a2384c6e50dc61c22383c0250e0d1c5627986668d430afc350470d8dca1c32350c5af062a003437186e10b3e16641ba837106d60a3c0e281a10d411c4e15f812e809316bc0138315001a0dd41b880d3057e0a3c0e281a100923c2a0e1c6df0b5a1b840e1862d860a1aba27fc6e50dc61b8427f41c38c5a0afc0e1470f8f020ea2386c93513b226aa0e1c62d0b7a16fc0e183150b5e2994013800d0e1a1c1a1e7c6e30dbe014449683cf0b9226fa386c3770b3e16642c8836b09f614dc0ba812702a23c5c0b446a19e16004c26486798c860aaa316c1c306ea0d8c12e867914ca0c542d785ad08ae00a431684188cf31a8453282c306ea0d8c12e86788e17171c2e489648e1325dc48b85cb12c51a861ba836304ba070c18a85af06ee168c2cf859114ca05d40128059001a1c2427d86a102511c2629b8f248cf30c540ba80250cf20162383c175025d04661618292808b07f40ff804502311bc615f82928d4b1d4c35287630fe91b9e3de85aa8d433c5c02381008d37004c75846999d5606da0e1c1c315d119e62d78315001a0ddc2cf8371024e011c0a041c383862caa33bc2eb0525070e18a85a30b220dd41b181c30b7a16ec12e845d091e299233ac5e90dc21b7c4ba89730ce31a543498ed687a324c449985c5123d0f3e37186df125a25020e1c5e914ca0f441e78671169219d40e1829305d608343a787dd0f763ccc5a54675879e0c5424746738dca1b8c4b8896f0b8a2582338c315048a123a1e8ca65062a168c2c8837506c609741e885b708ba123e012817501b10f462e0802916962d241ba836304ba17a42d686e50dc20f443ee874f0f2219c424784b48ce3147c3168443080518be76781b88c5b0c5406c814b0a7d184e2e289368c232d3459d86f3161114fe18a85af06ee16641b5802502ea003429f80d08b0b3aac0dc45678f8216aa2a3c7b90b5514fe766814e8a0b134c1d444ff93c224ec2e589b889ab1a8434d8040896b0c540ba8156891f0bac74a4477802a069a23ac69f0d320102237c00f1d61112620d840087e716bc00b839887e317a439f4315862a01dc59543d18c42395a18ac5ad0dca1b84303806900ea0c5457485e90b5a1b94370837506d60884121860508360f441ff87910f2a1f743d587bb0ea208241248ac71d260fc21e8c06900ea0dd41b5824304420c5457485e9088e0f4458b82490b7608245a4874f0fba1eec7498e65168d0fc65a385bd1ce90f462238ac70b7e2c5a1e7c5a30b2216fc22e4391878a0e2a1abc1e3034d0c560378a64862321c444480b910a90b4e2d58e5f07490196478888280c70194000806284e715c436a426b8aee13ea113c48f051203fa109c3f10b3a0fca0eec4850a9e169a0edc48d01f9050e135860e823719042ab86c481db062c0b440e186f20a7412140c58b6a3aea04ac01315750236285857508fe169a02cc025019d015e0c1831300fa0582021c06d082501061b583710b32167c1bb86df0dc220cc020804303b6015c0388059011a22fc26880c5012a275c0b488e7022a2614155801111b5023604680958086016400e805700e2076c02086e10dbe20cc545800d0022050a046c1db00821b8436f83770b3e16641b584d1018a025202cc1db00821b8436f86e313ce0ddc2d1859f0b320dd41b580c50202225c0c3808d117e0b5428380590fca1c5409b84d1012b05a407040598dbe1b842d1837506ee0314080889703b63b742e180510dae025202bc043004a015c02c8226818b1b7c3708059008620cc0128f2a80b3076c00780150189015e0ed80410dc21b7c1ba836b0236015c0088243028625545568a4504462baa02bc5990b46076c02b8441008601cc08d801d0dc21b7c419800c80af014436f86e1139611cc08d86e313ce1b941ba836b0c1a090c30285ad0bda016444b80ed00ae07dc4e085c5168103b60ed86e10dbe1b8c4f380510dca250c2ed85c70425016608d8031008602c437086df0dc6279c02886d706ee16641b5818704ea03b4386870b0f661f443e9871706ae17142e389c11286016477988bf130a0b54283813b021e05a4473411b83b61b8436f86e313ce014437285a30b3e07744e5811b07ee18144e085ed0b8a084e5938b01084228f208dc5c30dbe1b840ee89cb0b460dd41bb8101112e061c0ed80430162014437286d706ae18143e985ed0f661c3408d8b0508422caa0eec5a306ea0ddc08081db00861b8436f88330dca167c2cc836b06c6110403985ed03ba00a422b80d304ba16fc1de83f713163ada0eec0510dbe1b842d1837506ee040444b847b04ea061c0ed804301621b8c4f386d70b3e0fbc4e085c506ae1f4c3d9870d160a2c5c1e380ec83b7010c0ee806f03b5077602086e10dbe1b8c4f383770b46167c2cc837506e20dac0098017003205a408082ab0282239c44b8985117e043c54589f70c6200d44eb83931381076e02186e10dbe20cc73741bd8e8606da08bc255043d03864eb811111cd026637286e30b6e3ab2047c7fb0719022612184410c19010e0218089011e02641ef83d7018b010437086df06ee) (ReplayFast.packedGroup 6 0x1bc0ba846101a2094408047d79cb23a743eb47e380d23a9a3f0c1cd039609140e782090fbf3acc0cb46bf8d7e1aca3eec2bf1e691f5e0cb8209039e09140e447d580d2005c3e9c37b00191f4615287c48f9f00641ce47cd805a0df406d47cb820632823e4c44307fd1f1618282908f8700640d547c187fe0f0c20d83988f7b0df43de47bf87b2008c02e47ab84160bac3d547b39cae396410586a105d61eca3dec02d1e551ece14a82908f570a4414a819a8f37111c1d440e1864203820c1c1830f351d8e0228ec68eaf01dc3ab437784d20dda0a1c6dd02851b6616f8eee82bb060c0ae4159830605620adc18302b505860c1816081d7061c075413b830a04ea09bc185026d1ae636c86b88d771b6435d460f8dba183a397c7b30e5d1c063b187008e071eac38146ff8f561bfa3d3c7e50f4d1e963f287a4820b1fe408247af8fda1f1237ec7ed0df91eb63f587d68ed71fac3e145ab8f7e16aa2c4c7af0b111c463d6858886b31dac1ac41058e2204120c0c37b1dc105c60c0817082db06040b64173830205ca139c6df04e5046e370811a83b7063c0ed4139802e04e21cdc0190735010e1bf80428f77005453347b9805a3c823dbc0451e891ed61bd8a6c8203063c08040fb831e03ea07cc18f01f103fe0c780fe87330dec1cc40fd831e03f220ac37f082918663728618873b0dec1ce44a38702128a250c38109411ea62f48400872f0dec1cb43bf86fa0efa1ddc37d07750ef61be83bc894b0e04252441186fe104220cc37f083105060c6814088270dfc209441786fe105a345c6e30d151b5636f86d48d131b8c34446878dc61a1a342c6e30d091b4e36f86d28da31b7c36846cf8dbe1b3a366c6df0d991b1637086c48edf01ac3b74227831e089a04ac37b01291e761348ad48edb0d642c48ab70ed91e660ba80d0891f019c07880a888cf074c0db446180de123a132c4670b1e118212fc25f06be09923cac98b008a1b9437185db140639423c8c3a50f171df43994789965e135c59147878a7e065a3c2c7b70b55045e03881168e9f01d43a747678dd2100c28f8767094d1c4e015871280a31b8c36f805113a217144d1476f8bde08cc10e476789a639823b2c51f094f0e042534753857e1d4a134c2690e8a2b1a3adce7f08051d56015812e8ea7095401381cc8e8b0afc79e40e98fd603a2280c50107491cfe0ca838a8e631794595471586fe1c22024c0450dc61b7c02442698bde09a41c0870884d317bc0d6870900160dfc2cc859106ea0d8c4c0853d060209a40ab4709808a16ca36bc1751e61172e0078f2a88470f141c9c4ad07190c561bf85b2817f02fc0dc404985861992022c393062a16bc2d686e50dc20dd41b8836b008a16e40e081bf001a0a3c0d08201001e3adc1c98045037e3cf2022c393062a16bc1ba8371008a16dc39840459e32012405883150b5e16b42d1859108ca1d9402485cb076a16442d180b108ca0d8c1ba82631e320e4c18a85af0b5a0dc43ab86d70846170c02286728daf16b437086df0c5919e648280b31125194648180b311210e4e1c985b916820e4c78c87530b7e16442d180490162119418a85af0b5a1d9a1c9c3930ca216dc5a0465187261dbc78c804901620c542d785ad0dc21b7c2d1859108ca1d5c21185390d59108e2c885a3009202c4232837506c6096c1da8169168216d42118b2f16a219d457744238b22168c02480b108ca1b8c4b88f190dc21b5c3aa86510e7e19e44b5828b023a19143848e5512b222ac24f8423022625a233cc6e10dbe25d44b9895f0e7e1a54566862f163d0ece156867687270e4c3ad85c30e290e4e32685c306ea0d8c3b780490162096c78c83150b5e16b437286e10b46167c1b583b50b8219e41d983b1001a128c79483930e891dc637186e1137a1a4c4d9476f8b9616e45a085cb0ea6012405885ad0b5e0c5478c85cb0b7e16442d184650ecf0f443b2c75702d11d4e2df85b9062a16bc2d1859f07da0fd40108ec28b970124058836306ea098c3a945c78f3a1f443d443d18dca0f443b285cb0b8e267a3b2c6e50dc627342e489a08eb716ec5a447158e2a0b0c2e0475983aa06da38acf190dc61b7c38a85c08eaf14dc20c475592b6194637186df12ea19444b84753862a16b43a7c301043d1d263e487de8e8f1f243f8474587ee004475b47438dca1b8c48989710b8e25ba39fc6e30dbe25d432789708e6307f40ff801100460032393c02100191c3605b80b910ad19e6371867887a31b9437183d086ef0ddc577470b839e1cf2384c5910b4601240588465062a16bc2d686e10dbe10640b4897512e625b472a8693169d05a60b48b168cf31c2438589190b8a2442309c9390b8a24921dacac704922ba21bbcadf09ae2b520e1c6e3076a1b8c38689d90c2505a62238b2a809329940b485bf0386168c2c882550092117433c8376876b1c344d685c712450dde2d181690b2216fc0e18255062a16b4024845d0b5e0ddc013800d094a105c254839508360afc14781c51d5e0a540e783b48d43066c29fc5ab1d421cc21dacaab151e2c121bbca6502d2070c12a80270d4105a60e1837714ca16bc18a8029001a16b4180821f0a7e0ed4066812902d2053a1bbc1c314ca0ddc18081188e4b1b8436f89b113521a4c4d744b59cba06e21bbc5c1060214fc25a83770cf3101478a4377862a)))) (q (q (q (ReplayFast.packedGroup 6 0xdf437286e10b32290422080890842183411083f105d601bc4f3800c859f0b3c020804511050b3e32a87b7076a2994020804500520ef41be806f059e253c00647b795d22cac39880410f6e2d2431089ed0dca1b842d585671d121bbc3d486738ce608224f6cb490c42135472d49e783460a42339c2210ce5276e0ba80ce929f1b9437085a30b3e16642208089129e1832025c04b02010b3e1be837506e201a40068f29002a003c0fd82ce932b12a442bcf3f07191d2674787508cab010404c8b410dc6011436f86550cca01044e9837d0b6617ac2f18b2b15d22d2c5a48ac70c4226545a3866f0ace151c4c886ef0f5e110c3a483bd00520a4c42b8a648e9302641e183d913b6173a32ac0410f6e0ab4020837d008a16cc2f585e301322cac5748b4116962d243108995168e19bc4c886e708861d2432a84d31e3d26563798f18932316ac74485670dde1b9437085430806106c26a89950c1926367448e5908061354105495180ea3bb24a7c19f00220b3c1fb4883857e274a3a1c2cf168105a6376819681a7151c3d785ce8083034c0208715162e2b1c0b48a650b46164438fc45d08c105a613481690e85034e38a86e30dca011402085db0bb2168c2c8845d0e3e05a453280271106263403780d291071c5438f816914ca010434b87948e3f01044c58aab0f2a1c5459586e30dca01142ed81cf04d20dd41b5871f048600ac3ea471f84d22ba42f486e50dc2183420d843d07fe29043c682230e3d1d8e76983fe8e870ed43b14697804e060233ac22104110f4614581aa80831c545958b4104d201041bd85a30b221c5422e804507a2000c003899114ca05a444187e30cea277c1da87428ceb290438a816904d22ba42f485a30b22117402286e10dbe0dd41b58697169619d41da81e31556090c11187d7129e1a3c4a8499180de0f42339c41b0c190f461e8802500022d0402085a30b221c5422e826914ca05a44418021076a19cc4c88742910729945a08b170b46167c1ba83f5142a03fc1cc83c9087a220c06e8a4087a32d04020837b0b46164438a845d0b3e0dd41b889e714ca05a4006801300320fd410083d093cf01042d185910e2a11742cf89e71d2e005c21e83f50731279e2d185910e2a1174069837b06ea3b0c080469d83c6277a34bc37b008a3aea235c6e50dc217ac30286070836088423582088c572c9c58783c515f111ae37086df0ea23a243d4851f0d59010638a826915d22c145958b1716820f142358aab0c560e2c2f486e10dbe1dd439c8ebf0b561ea428f8041169617ac35640418d2e1a74020462b8dca1b8420d84210c1a08fc520446b960a2c5c1e2826915d21c5459585e90dc61b843158b4713c611e439b873908d60e3223cc6e30dc211e40cc49e3808a278a315c0450c561ce42d5861f0c3a2ce45a589e587023aea315c6e50dc20e2c1c6841b095212b43068b390442128c26989250e6e16ac315819a81131b9437085a30b320dd41b5808893c7074c0eb81cf158e277c50a49e18bda01b421884148e2b17b438a49df804207224eec2230f0d1cfe1e2873f0749276e50a8b4103aa2b1a4ecc5ed0829275e16e868893ab00641cc49d3805e07324e8c25f04c200bc13c81ca8773144428483b8939f036406889cd84f60402336c66d0ca9272e26b83a893930afc0e249c39d120ffa4e0c50f028126ee15f81ca92c312a44b0470b84921c2a4dcc4d3136712a425149b18a72129a4d7c3811e5526b61c08f1c93570c8413b8378935328ec51c83789347040c5f349a18cde173a31cc4ad0c7118d633786348e171c2c0d382211c9d267e2568cb6933b0d04149455f8542157a4cbce570b563afc3c087c0930316e44c049958442082a4c7c44707fd236e46d83a89313040c61d498589ae0e9a4c1c103186926060f281c892f70b7c0ff49798886134c1dd4977854a0a3a4b8c10319a525be0818cac92db0a9c0d4496b802a399a4b4c1031969245e48b8796920b0fa448240af89521292055c0af000602aa4b2c6b30d5e0d14139496385ba1a1a4b0c51f0949257e1e181cf11191f0622387c08dd71bac39a47c18f820e924acc4ed094d239e12488e71dd1255672b85ab1d7e1ce420089538a3e12944a5c4a9071d250e1eb8398928314e425247c987861f2249ec4d309451d96269876492770d1414949398aee129a297c5250a5e169a49bc50b094524d600b8398926712fc25249318aae1aca497c4c3094520ce72b85ab1d7e1ce441941eb8b7207aa496c5ab0e1f111c38741eb83d60adc0e549258f020e9a491c151031605942d349198d0e17823ebce570fae1e1248bc6ef0411244e00983d91e0d1db616a876c92130f4c1de490783a2065a482c0131e0d240e23e8398915716dc45548e785d63a1242ace571cb2215410648e58e5e0d6246dc44308c122fe28f8402917b09240dc48ab87ae0efa44bc9c5074d0b9e2ee85d905ce2256286868691270dec2d9489183aa1cf2444ce5704923964104487d878a0e9a42bc2eb1dd121561d9858490670e3c249840090630924104481b87920e9a3ffc66f0c6d1fee0c6818902511fe62238e8107fd1fde03787f582ea01622afc2f105210bd617a855e8fe3110c2a1455f85fe0de2195c55f065603b23f6c43b0739021606e80848fd7040c65347e9878e0e9a3e4c7c907791f9e0eb81968fcb) (ReplayFast.packedGroup 6 0xf3c571837116010f3e02881c3088602641e18041048a0f3c1fd867115a20f344ff43fb87861b8c37084ff0b92171449f436b86ee17ac02881c308860dac578437787f60dda1b5c6550ce5070e04c83c30082011416783bc80a3010412280510f3a17a40e1846b163d070e028879d115e18840248b1a80a31a54020837506c609a4130802708f202641e1804500a22d041d083c507922ba45828a150bd2112421e80131482070c2f585fd16960d5c55582230fae012434741c380820dd41b1826904c2009c04c83c30dca1b841b586070486078c26a8061023a070a028c041048a1b94370869100a2181c30282210836167a028c69500820dd41b1826904c2009c23c809907860dac2d880510bfa11244c38e6d00de3b6a028c5eb0d2217a434a86f708f2026438a8041048a1b9437085a30b32183420d859f07fe1e5c377820d0d3e11040288223155600640d381e316820f2450a469f80820dd41b1826904c211e404c843d1cda261a028c47901320f0c51e8a4700a21a7c33946f78e2a168c2c8845c8d2b09a438b46118032003223cc0990786011437286e30bb1080614b819881331b8c02286e50402238c0208375013209a41b1825d0e2a168c2c8845d04c217641f480270b4606043f2420784463c6a100c201040e2d021b8c715164e17a40208245044208fc1048a3d0ea210844e1420782de01041ba8363040e1e5412e4207840e106c0b7871713161b9402286e30bb6073c38a86e106e2178c303822108f21bdc44685e9154111e657c85e915a10dc6103841b0dc61b9402285db008205bc38b81bb13163c8c38a86e10dbe0dc457c8ad115361f8411086070bd61994585894f0c2222ba1b8c6e30dca01142ed80410e2e06ec4c581cf0e2a1b8436f87870442181c2f5866506e20e2c3ba87790e72396475f8ebd08f21cc448b869515d618742d54917965e2cb430d85aa8e632d3c39885aa86e31c541ba837106d60d8c54b8aa115622abc31088ae8f0f010412286f71dbe082237bc88d152d081e37186e5008a176c020816f0e2e06ec4c58f23039e1b8436f860d0c0a08842f185eb0cca081c48b86f715de1e1c54b46f78e2a1bdc5978aa10f0f186c3c346f7808209141ba837106d60d8c104874b1d3a065c55886f7155d253e38a8af915a22c2458586f78c3622ba103c16f00821b8437286050bc6183411086e3008a176c38b81bb13163c8c0e786f70c860a54254829305d605bc0208245008a081c56887e11535081e7a0838d152e1dd472c8206922f011457587e1155905be2f787150dca1b842d1859902de1814119844091c72d04100c04904011f8e221862e8b3f17a42cf478983a6065c3b8cee3036919ce02082450dca1b842f485670a861bbc339420184022d2c36f86e10e4b17ac31645c3855a0a5414742018d22170c10046f39dd601022e1c3830d1e1c922cfc91707fd080634882010406167c2d185c307da01043798f2306fa0dd41b1800d00de098238bc95d00811bce2cf85a307da1c54794894e8d2309a4574468f8c3a184226ac04506ea0d8c130825d004e072a100c2010d210fee37286e112f90dde38a86e50dc2168c2cc84410c09080638a820106ee0e1c02280411e460efc1de844307f6179c30e89911655112637286e106ea0dac30689d50732005c12143fb8c3a1a3437186e10dbe16642c88ad915de17943378e57137a26fc75f87710d260fec29e849f08360e5a1c3c37d1319080638a8201165a2d342f28621115e2bac72b8ebf070e112478a43878bde010437286e10e2e1352100c37706fa170c38a8041008a1b8c370837506e20d8c4c68f230f121bcc32285b304c209741c384d505163a4c0e580891cda08021c3c37706fa1e240228041131a3c8c1df86e30dc2190c24f86f30dbe26dc4da868f070e2ba23c4c37700820df44c68f23131a010437186e10b3e16641ba83631d26190c26487e304c2238c1ca87b089ab135437086df0f11263602287428f13266c349899886ef09a4574869106ee1874392c715115e2caa1bbc3830e2a1a342cf85990b220ddc30888af165a1bcc29e84fb0f121c92308c6210c4a1842457c5e70b56159c74486ef0d291e263c48b0e86ef09a4346859f0b32164457586f30a7a13ec1bb87248d231c541348691169218841c38ad915a22bac2f286e30dc2265432143878bce1c5402082450f0a16ac2b38e791d121bbc34a8af9165a19d437286e10c1a22bc20d84a9070d1a562f38041048a1b943708209041a088426a84490c191a465a4861d0082091437186e10dbe19bc4de89bf0d221a542b386ef041a09a41ba837106d60d8c56889a514e925761ba836304b9220e1228e4e85a70f1416947df8a6e0892384c78107491a96352820c859f0dd41b18029005e098a020c2cf0bda01041be87088f6f187c256849c859f01041be8045059e1d0e2f785b28e63186c30f8b5101de2cf232ac73116a203bc59e861f0ca91cc630d86559d262d3a167c2cf00820df40228ebb16950ed63ef820a859f19543988b2b15d22c141678443076a2aac3a1888304421edc5444883832e1cdc4c687348e8701040e789e30e851ede37286e10c1a106c1ff878d1cf20e3c25484b7115e2d1a1dac5a30b220b3c23183b500ce0104014837d12b90ed602085a30b220b3c2318029088619545828ae91656)) (q (ReplayFast.packedGroup 6 0x298400085a10312166c088810f0252134c43d8033124206f426484f1146521ee2d0818f0b36221443d82a509a129860008189031a29824bfca29000206240c68a2112fe298615681268d531aa4369497f839e0004001818f031206344bf883b11362984532c2450166033c50e4a618fc228bc1b7836906e60d8453089ef002228940d887410e761ce474e838d022a0662530c03f1e4e06c24bfc1cf0fc228bc00085a106de06241b4859b06e60d840c68111021e166451281a112fe132409484d309e206f4519426980621f84517836f031e062c1b9818d108e226401988cb148e091452582ad037607ec51481a10362288446c8741022609a2525c18d031200040934a4783160624461818f108e000400180cf148d1f86000800306de063c0c4818b06e6063400c8013002e27bc3f088471186226401988cb024e07ec0dd8059148f292c46847e18026005c4f7836106e60dbc1b48019144a291c0e887e11451291e00b8a21020e291a525c0b31439291e009801900020dbc1b9818d114629161b881fa8fc3005c0d680010fc129061e683c5140928f616f82d703951f1e1e6866f071a1f1c2e740d7802a08fc0d540d581aa001c06b4a3b80de05d436b8a37829e154e2a980ec94570f7c01183bc944f0a3c18c829294470b5c0d44a1f87020df41bf857508be167427d4a1981660cd40b94a1585b209e40dd81fe9423007c09743f3885a0fca505cf4d0c09281e2d681cd03960a3c149833b04f20b7c15183789407144428483be847708f411b8378846b08d411d837893ff0d142bb86610da9046e192811a93ef17b42d947c78e721f1a4f8c07308ae10524f6c5b90bb9279e2de85b293c71bec01e49d380560b140e649c7890615bc23249c38b72072a4dfc015086208fc05449bd83c6004401085b9130206a402889b783960d0416b8040936b00040d081c89333086c00181a68d2b2664126820f0d2926660f28003000e069c10889808d2b079410d821d11f2069412982d713310226116821b043a1a5404449ad8ae21aac36849ab8bea0d0419c80ee934b15b42d3850b0a120e6a4cdc019073a105c4ea85110ade153423f85a683bb15b40ee4991845e182a044c015045a02244a789910355266618c8378932b01d410e4991863209e41bc498d8aba03b24c5c55901d9261e0d582df034d25f600881f3034d257600881f3035125461e6838a929f08b400a808905be06aa49fc48b0c31248e00881e3124524d62aa85a69247069c19081a8922f13e409648f983ca16e40d380010395238e01783c0919f0c640d548bb88fa118a45cc50d0d1522be2bd86d2913b0b940934883804207a40e248658b7e274a41fc56f0aea129a0eec50b03b909fe16c827e82df17d40b7427f84fe0c6c1bc47f1896e0e323f2c1e50b72177a3ebc18f031a00843eb47e186e228a23ebc0110fad0dc60c4818d06e11f660c4818b0602053a3ebc1e300b51eee0c78189031a22ec41f80b511391e763038609064a156e2ad86c48f33120413e86188f2b0f142e683a50f0f1e043e3475f8b5a1cc6305872f8c0e1cb624386188e2f007c79547158a121bde2ba85a6826300043be86fd1c920e9c01f81b709a604c4156812c8de714d420b46eb9c921df41d38653036d1b9628686888dc713cc251451b88562762174c51b05d20502370c6e100fe020c43246e1919e020442346df8a1614640964159869e0d340ac86d9917204da34fc43d12691a56035821b06760872348c54f0aaa1292347c0ad014e0a0407f4041808226aa33ac041124514be020852e85eb010417a41dd80820772046c0410119038602080e08ce7010447c467180821b622d3c0410b4d0de602083788cab08ac10d462b8836184622184148be71cbc3af45c98dd6066a2d1c7390fb11666503838c8b23110c1d244ff816a02cc2cf44d581e20172183c5f3060e0872247c5211d3511e60ea81b488ef00640d34475801e26ba235c37b0c211126037879887f718842d543878be625421bac07502ad0d8e0dd812686af003c24742cf805e072a134c7390719070e00e89ac82df01e410e40ef80f2087a065c06d085a105204cc10314e10226116847680a300441ab40498e3a3d2c0b840458f5a1e12020c2690e2a011437086df00822cc42f586af008a1c540208305166101060208715008a18840248b2e80831c540228ad90bce010412286e50dc2395c72c80510cea1832028c715008a2b642f38e571cb2010412285a30b320dd41b1805101960bac1048089088228dc1118aa100320a4c12e81bb034d022638a8479008a2c9c04c8041087a01a43158af906fa3c8c1e6808881971c5402286f315b102264e38a0a80a3088438a804515b2220c020404580a2070c221837d01320f0c0208245008a02241c1816f070e112420d843d0b6617ac06582cf01de167c1ff87970dde083423a8ab30446291a077caf10c4a1a3c0778ade859f022404c83c3070e112420d816f00a21fc40e140cb81120104028837d059e070c2d187150b22118c0658610879f3b541ff4387870e01420b7c5e90d2102260b7808886ef1bd4396436b83a606d2044c05100820b3c0e185a30e2a164423180cb06fa00340288041059e1c5c0e185a30e2a164423180cd06d6022478b8371857e049a1b5c0510386110c23c80110f760ddc0cf85e306d6) (ReplayFast.packedGroup 6 0x1dc623f83988c1f0bb4127409388f603ac049860e8edb16f416481cc8ed30b0c147472b8aa21b12391c27704b5174e14385d3069d1c8600a823f034d1c762d68425073211fc20a46ab8d561c562b886d28617141c16a830a8e2309d423d8768843308bc10c46f58312063400081288db301b420b46bf86e60d84130460f84ea183a35dc1890316054a35cc5070ed91a962f6806d0862105a187c30f00911a8631286a08cc31904148463b898612922ecc67b0bb118ce33d85da8b130a4c33084a689b316243d384d88b9300ac0e545878a9e1afa2c1c2ef052116062d7801d1e3915161e288968a070b8428a8140898f0b8c31f868a898b131426385a6897310ac20b44ab877e11fc1e044718b5217221cdc32904ee090a1b1c41708fa10621acc5eb0d7a1aca1a9c6c5063e0d461508290869f120430c434d80063cb2196c30102dd0b36152864a84af14dc253424f84ae093c1bc427f802e1fb2136c29105ae0a4a134c339035609fc0d4420f88fa1a442538715094906c61bd839a83070bec15e829282db003c73541618a3615bc20b415d8b6a224a0adc2a503510566156812a826f063c0c4837306c20354068802704b904d6093812b005a13ea08ac3c3039e177a087c18f031200a422b80d081cf07443b8890681cb074444640e383120634238408f95a60f1c4fe40498092057202bc18f0312062c0c6800300021f8402b88471076023c08888850ff6038c0a8408f831e062402b8853031a20ec0c588470fc2000400183610ff621ec07188850a8a140c093808f01ce05c42b5814f01ca221a073c7290e563b14073816106a604da072c6611359023e1a6834f0db1015e134800f002a1f84000800306de0da41b98361021e27d44f48a7714d60394019811500ae160c2a28599011e0b34187826d02b2060a02bc003000209a400a800f021e039408a89f500660da41b7837306c229ac3f0813502da062453b85a10b36140c2838599011e23ec47e830f00ae134431d832d0c4e23fc3fe86ba826b000c0008269002a003c08780e5022a27d401987e114ee0da41b7837306c229ac4f4818902fe062c0c6815b0b02140c09a838d0b32023c3b9830f04da015c09481271c921c7419682ad1e960d6450c8337036229c40a8814f0592038c4d689a682b7000c0008269002a003c08780e5022a27d4019815a822b27d4019836f0312062c1b9818d119607ec1b1818b0312230c0c780cf022a23420b6c269001e043c4fa80e500660dbc00a8373000206240ad8a4511d5056e1b4836f06e60d84535836f03120da41b98361031a056c0ac871d0e42049c7a580e7055a05b409b80b3059a06643998e4903620dc4538411581662922072c18d031622643f08001000606240a881150a8a039208ac18d031222cc071812881cb06240c5800304d205440728539002a0dbc1b4859b031a045431382ab0d8a22b431988b4822b12a4087818d031622640ad87230dea1c843d2871d1e96039424881891136000c25c85810b0e128c08a817306a203aa08ac1890316054429b818d1136164c2d280b1016a22c4278845e81cb000c0c5818904d2043c0a78151031a226c44c87e114ee16842c9818f0b3629fc26488b30a8a12b40ad832d0ffa12ac29e811501ca02cc05a8a73115222c41078405015512ae34686a7116a0c5c35c40e5821e06340c588990fc209a42d0859b099222cc2a2815b1d8a29fc53b84ab000606240a782eb02a2147c44d89e9001e27d40bf853b1522179c312811501660394352856b0e2104560c4818b0006043c0a8853b029e063444d80010b26063c1b08a4901a222bc3698a64821f1f840878114915f06340c4889b06c21c747a581730ad622dc35588ae822b0004001811491b30a2c093411590f623d40c6818b11320624094812701c622cc08a828b115921ee0c48a60821f09a400780150fc200040c4818d021e28040198129024e0ab41b884d30b420dbc0c5859b06e62ae40fd81bd11962bcc08884f109922482087c107021d044e33d85de821f000c0008269002a003c08780330fc221ec2d081890316166c0c6812909a623d414588d9022623841c684c90ee613c43be83a7140923d60c4818b029d21ee0c4818d024d043e087836f03160dcc5218a451195043e1b7818f0312062c1b9818d13f200cc093810f1186232c0fd81bb019e25fc468410f831a06244fc812700660dbc0c78373021e21ec48d88f503f606ec067895712ff02cc526487b831a0624093818b0516053a134c7e106de063c0c4818b06d20dcc1b08a2f14ce09a442988c314da23ac510810f148623d40d08a2484d32884533818f031609a4083884684d3288453387e1145e0dbc1b4837306c225fc5368a47145221ec5258269055a27bc0d880110e7629e45124a4794ce29b451087e1145e0dbc0c7836906e60d840c68a7b13de1f5c0318a251486291c0dd8a4a94f7288453d8a668db31b640b04a7b820e09a253cce791d3a0e34089819894db063c0c681cf0066018c4f74a67831a062c44c887b00020dc2532c337116d290e088810f0b3121ee43d8a2092ff0004001818f0312299243dc87b14ce25fc0c7818d00c61f8400d8a2f0002062409480e3116612dc08a8a43054a22b2071c5a10b36038a533c189000629860c5815090f725fc0c7818d00c627bc51487e10036))) (q (q (ReplayFast.packedGroup 6 0xa040314cb7878a18a2597c4211cf90cf619e8b2e937f16dc2ee48b98b7a26fa372c6e51236131c15288b909451b9634486e511612ce60e58279039924e636a8273127128667238b390a1a2862653c3ed07ea004c1ce4101850a04022abc5090aae169a620c34118770cec1494795864a1b123bbc01f024d1d761bf8776889b0e84226473f8b5a1812116c06b045a085a318c22903de069a134c2a504d10a0614081a688e71564265430d8246054a165c32313150a6e26084a48287074c1e2873f0f2a0e9428084730ef61e0c74e876b1da206642e781b7036a0c341658631021a0a6c0a1875c932712542a341439326050a2e4c2c90b912d9e2db85b296a30744773421f8bea01e417b8253043d2d3e0158126969b13442524b4b803206a25a4c2b903892c664708b18932317bc4c84b4780f217d410d4b43853a1ae25a0c2a503492cf637184f305861da4508850302552cee158802b16620a3a4ccc24d13312ce616085bd0cd50c9e03a8327029d2cd64cf8d491a9a12c4655499f966a267c6584b35896e12bc6b24b3185660b840934b2f86860a4a4ccc1df133126d601381c4933308a44cc85ad1369272601589c8965b0c0403a8216933308a41268998965700041528b27851e09a6134829094f31bec0e88a79007d2c8e251800103b917de2fb88f889cb00b42728b1f8282049a58dc6090c0a0ca420bc5570d89083e2d6820f082d2c6628486f6962f1534284856d0b4d2c4e77985dc83bb07747834b0f884210020eec39d03ba1292585c571094d2c262b785a6926b3c1c1cc850912692c1e1248d6288b712b422d4a6b83a229aa582c09f1319115603b8454830f1b740c3469d80421a72379c5f10de509662de825882c317b40b047bf80261efa4e1c0771385106603b8418846301d411843dd8b6e0f72457c5b7115d0dc601583709603003c078801d00bd2bf61bf802901bd2be61be8e8295eb1af43564af18e361fb2577c1d302d126d60d289b5034d260e2dc81ed13050226035808895d734a42f48d1a822f17bc08b4ae980e20872571c005001226023ebc07308ae00a43eb496786fe259a542c6bd1df5270e2f88a84883317c420c49bd852a26f2163c1e513850966163825903992b7e2f68270930316e44c04ad98cf6190a56ac1f70e412b465688def0bd23642568c5e70bca3612566ce010bce362a118c5ef04620bcc10e4ac78aee1b3222ac5ed08a92aee35e83590d5e1d7c1af8272956f0a9406b4ab38bd23562558c249190d2abe2f48da0955b0d2c36a49f18c96191447089f0952f1af454b835895571af43254aa79b422a862f38e2c953714a46c985e51b4d14a62f385e91c21115622784550b4e10bc294841693e3144c26446db8db618943118dba913715dc36947d7877a226c1e0469d8fae1a7244dc10f08ae226c4f849b782ca1a3a331c67b0cc5248e70886211c1d1a76491869d03c601440e581a904ee0d0451e8378930326040f281a9136e069a54bc6ad151f0cfc36a42a9855206aa545c64b0c860b8c3724a2587860eea36dcda50c42369a185c6db06151f2621b8a2488b712dc661445388b6114c2d344b38e723a243e4838a87970f2c259838c951314ec3524a858a76105a3adc4470eb61e6a2c8c5911d2d1416221850494e329c43c24327864e087253dc4af14f52a0625784ad19f529ee2568cc889ab144428a84d494e339e41c844198a761062308c41b0c220e92536c0f1014929ae14a819894cf0f1c1d2495f80ba257c02d4a65878e1fc2530c58b0b2e1172525c3c70a01291e1608668948b12b42578cde948709147394a2f83a6323a515c5090991289621f85a68127024c2e64a238246053a50cc2e30d15089e3068227015116661e6859893d33cfc3f6459983ae16624abc18b031e029207fc3c512ad02b61918321015a0d9c191832101fe0292268c50909a126fe16081c6937b073c0cc48fb91f632224d6c2c31e6902b605684890149269e353831f0d891bde20c83630ded227601582b7113a072a4d2c58b0b1a13424cdc5970b3a13424c1c021039511d6010847492ff029c19380a8907f128c253854d09a1090641f845e8473090411c837892af0f1c5b34921857e0a3a48dc2c1051d23fe175829091fb0f1c1c648fb820630fa1eec02d07ba13941df48f5820630f2471c71716d123862a68555082d23462f484029187040c62048b7930631ba45ac4e1094506561c68195130922ce12281b48de714d4379820f841e1062458c513094522be01183df077d133e1808290899b133c2ca84cc915b040c61b48a9878e07442cc489b83ba1062388c1d318e11ae615a828e8d2b17a43854185830a1ae2185c1850615061e0c387108ceb01a433a4215842a1a5244cc37b1349225e4cd84148c73187c31c46358c3618d23ffc61b0ffd1dc623e8770812709d4049489385b2288a0b0c42b02c11c5e007871689ab003c26a42198bde08622ecc5b50bb118ce2da8632897317b425c488780da26fa379c5f10de50dd61808374910b17a41ff475787021d5a3b6c02b0ed91aae19f86aa898f144c26340e3805a038a087c073021d211e2df88e2907716dc51547fd8fae26f23ecc0750fb10c1e03a83068ff70cfc4d640ef8bea03ba0f5c02b03d51bae37585ce8fdb0f341c647e1834e000c10e47a7890603f23d2c3190555) (ReplayFast.packedGroup 6 0x9243a687511c9206e474482ad0f52049c3bb841b030e00043478a32829b06242d280e3048217a428f859b031a000c0038069029a04a414884d3093e0a544248441074604dc03285fd0c8e1d6c50243a38a3e16840c785a5031a0f0c1f783ed00b607dc0e783f708061e3c3c6877d1d3a0e8c0cc8a9c90933c1c1ce851f08361ea43c7877d07860e8c58a408f831e062c4ab808f014d04de0c7818d026d1b860c7818b0dc2237c440807d12990e8e1d18a6282b70dbc1b4837306c229d40ad8a7c87470fdc1d14841888e1e6c73f83fc8fc710ac1cc4395872a12923a4c3d71e0d1cd60e783c303791b7626186e28a9706240c6854a8d7f27d40818a0c8c8f063c0c4818701ba0c420c3c18f0312061c32386bf0106213c05c88628d7f063c0c4818b108a02e442046478312062c04080b500fe23020c3c61300fe061a309c18f0316219c04188488bfb0dbc1b4837306c227bc51983c714611756037815080af0dc402b415b8bd21d6a050c15b01422bca0e3c1e50b72071a2cfc5e90411026604c8ac08a970b0c093415b81422bfc1e48a0081ab0c1429c86ba80af015c0ad80d507ee2c545628007031206340938129055a134c317840784922b9a1fbcb15062b111c59442979c9622f206ac18f0312164c2d2845d06e60d8412e80d514c506ce12287e282b306240c6877d1c920ea40dc84d302b1061e0c4818b11aa02cc4624137803e017202bcae700ae08fc2c985a502b6117409b837306c20974110818f03162ca40c38b15158a298c51f84470492235403f8872830f167c58a418583661d320adc0e3150e040c59b40e592b621ac05a88ee80af063c0c5836906e6090c0ad8057002e039202bc15b06e60da4121818f0316015c072c069014d015e002837306d2090c007818701ca0614509807b0b26166c02b85b71d76038c29e40578b4216941f78057078e2c52119c749041103961b9836901ca090a0c3c37306d2090c0078005030a01ec11085a10b4a166c1fb8057014208cc18a83cd13f228244fa8407052a0a5c50b818701c61322203c5e9000606240c5819b0e6a396410583b785d6053a18ac0a11506040c0718b32830f16841b786490c961a242fd818684672b841e689fc838323fc105419f84921e220c2c15b06e60da4121822100d2063c0c580a7000206240c5815115ee2b3c2f48593031e06240c5859b0a3e053c175820b030a1d4429e8e890806110c07180d115e6111c52941858312062c797415b86e60da41218091087a2c0a048c7d90121043e2c985a5076e1192048c3830312062c2d2859b011e11040488405080e0542048c10f06d20dcc04786030bfa166c2d283830882090c048875d0006068c1c1875713e10246087818f0312061400180d1011e08cc2fe859b0b4a0e0c220815b062a1afc2df809082b7023c2cd85a5070611041bf85fd0b66043c0c78189030a000c06883610e460da41b9808f0b3616941c184410486067c11986010c0616841b781c107ee1a2c0ad8a13079a2cfa0e0c5a106de16940e0433594920c5e0818a5a830b043c2cd85a50706023c3ae844082b70dbc1b981ff062e0612087c02b0baa023c2cd85a50706110411980070312062c087815b066a10140a84335870616842d283f7004a0c5e1b0872300ca293c52f81d513e501960c7818900c9056e2ea8233062d043e1b9808f06de175411981ff0b3616941c184410bfa180c300815b0b421a2c1fb8361066a0dbc1b981ff070616842d283f706c2043c050825d03090cd63918185062f00b405041878b7616ca0c2c18f0312062c0c68927114623ac465892b1252217448886dd04ea0b542a5831708f60cd40c281870ac615a43098405123d1756047859b0b4a0e0c220836906e617f430186010466056c12183830b361694220837f0baa07942d98007031e06241b983610b6e097402c80908bab16841b785a50b6607062db85b507de24620adc37306d2090c1c181c102b616842cd819d0baa132416645d59d0e1754322415b8002056a0e0c00106fe0dcc1b482430706056c2d0836f0b360dcc0ff819d0382279c74386890c8d08ce047859b0b4a0e0c220837306d2090c0e4c01f00221d7206fc37f01bd065e12481b4811f08fc04740e58b42164c0c485a50ce902865208a0f078e2c42048c5a50b2611941c185a107de063c0c48b151426298c1e3806591e2019443780b910a501960c7818900c9023e04880a1011e106c218860101c9023e1c18221083616942cd83f9088208fc11980a1012227b45548e4d168a16bc004895f07f2164c2d2837306c2117409b82610392073c0cb888d0e6e1cd40478e891cb217a43d4820b0a3e0bac35d49ed8b3616941c183f9088202440508233047e106c1fc8593031e06242d2837306c209744f680cf01aa00a422e49ed84422aa44f68ae70bd2298c5098ac5120e3acc41849ed844226fa2cfca63088e167c1248ac481cb088454f89bf01c9257e0c7818d12bd039654f80e513da39361be8e8a93db28241c185a10b4a0fbc58683c7111a073c0eb89ed164926fe0c7818d003e257a072ca09153e0dbc1b981fb157e03941e183cd078e2c944df8b0c922f00b448b45a38fda168c3ff40df803a037a723c555099539164e08b4e9acb0a741474d4d837e0a3a694cb39039a0d1c1bc4cfb854a1922140c01903de)) (q (ReplayFast.packedGroup 6 0x542050c03b06e60d841b8825b0b36169403d844100ae164c231807c813300cc0c4818b02a200ec02b80330d7606240c68003000e0f4409340918b6e3aea041c5e9088e092477481590e9900ee03b803a80cb07440ea8aa4807721ec019c18f03120dcc1b08371015600cc0398646806702ac29b818d031200cc2698129005a04ac16180ab166e019401d8aed09ae2b4a032ca6909ae295201dc18d0312134c094802d000e04ac16182ad06e2062c29d814f05d600ec26b8103151900ee58e85e7109100ce1b9836106e2096c05585a10b260dbc0c7818903160da42cd818d0066000437a854b024e13ec156803b0f7e004400784c904860c540328adb14b626a453f8aa30492088c4a388a502222332032c00306de0da41b983610206019453a403b831206340198001024e0ab42d080ab06e20dbc0c7818b06d2166c1b98361007604e400a84c901320dcc1b781fb00060d8412d86bf15ce019453f8aa303a2020c1248a5a8107062c0c689151142044446440658312062c0a782eb00c900ee1b880ab0066000418a8189031a049c156800303162b9c04189f3049222f429d814f14360bac01d4083831200cc001837306c20dc412d80ab03160edc041408f81ba088c43140838312063400081270a960dbc0c7818b06d20dcc1b0808314b626a412480dd10722114428886d0ff621e408381050ad60cdc394817081070ab4032c1031492092429d88bd152200ee2f38e6280670dc40198314806b088c2384033831a062401982ad0eee284c1b880ab031a16842c9818900660ab409a8777025613e4093837306c2096c0038035066a063c2d2803b15a628cc12480dd00ca02444374065831e0dcc1b0825b031a20e41b783c300ca00e404181ff10b500ee1b880ab031a16842c9818900660ab409a8777025613e4093837306c2096c19a803b074e0f0c03283c901062cfa01dc2ad031a16842c98189026a02ac1b9836106e2096c09584f90eee049c00380350c9a063c3c18ed1011e037401d83c300ca0f240418ae1049206d401c8838811f28e40818a2080771dfc382877b0df6037401d803d05a206bc05d80bd0ad20ccc0b885f3055d00ce1b880ab0312063401982c30a96245c3bb83350b421694047809187de0fd42f6815c811f0dcc1b0825b00ca0e64202808f080e2b12047c18f03120392041c5b501060e62032c00706fe0194087840d0b65019603280a10b6a2764041c37f081216ca01ac37f0b42063c0c585a502721a3c04783ef080a102452980650b6616d4050403386e60d841b8825b01560dfc2d08593031e06240c585a5031a04d4019806d0272029c0068eb1011e10140168125159e2ae45298a0107de1eec1248065006a21da019c37306c20dc412d8033066a02ac041875d0bda001c20a851b01222bec0818a76810706342d08593031204d4055837f06e2110c207800d1d6200b40928315016a18bc124808315b502d60c783f715a5020e3178249020629ca019c18d0b42164c0c4813506e60d841b8825b01560dfc0c7818b0066293c51480b5080a103c0068eb1024a27ec06e884b10d2020c44540b586fe0dc40c7818900fa102c0068eb1024a27ec06a80dd0e1a223a019c18d0b42164c0c48135015600cc3ae407d831e06240c58187062202d44a2807d11a502d605980b7120100ce1b9836106e2096c055818f0312062c016801f024a00cc5288a2d13fa035406e870d109621a44478083080a222a019c18f016a295450e89f301aa00cc4348205044621fc1e88a4c806706340ad88a7006a00cc0de415b83160814111807d149a0f4446e40d5831e062c46b887700fa252205ac18f0312062c12488d711e621dc4a480b500fa18bc51940ab86e2164c0c4818b0b36015c055853d1e5e3cd40378069055a03540ad83159582040c537415b86e60d8412d815b062e0c540818ada862b147c2f488bd0e823a243d484030886061c120c1031471056e28f836f06d20dcc1b08a4914ea288445e85e90e823a243d484030886061a06acb21020629f2055c3710312063407180ab161a2afc1d1818906e2038c0558b0d157e2b5c02b85a506e60d840c6824104b6295c12480d509a6056c09382ad062a18ba0adc05701c602ac2d2824106e60d841b8825b157e2b5c52b824901aa127c2698b0d0a3e063c0c5818d000e000400f8957141228d40ad80dd10722114088887481ab295c586818f0312063437a8129000e007c4ab8a09146a037418a88728157038c02b83710a3e0dbc0c7818906d216941b98361031a03545698ab50bfa090412d8a51088e02ac1fe88410f1e134c3be8e49025604a41d282ad003e06dc4fe8037007220f2055c18f0316106c0c380ab145917f61b0836f06d20dc41b98ab501c62b4c0c4818d07470094094812709a60ab403783a281ab03541b8818f03120dcc1b085fd0c8f097402c45fd80de03521d1c025031e062402c81b301a1053637788e681ab015c1b9836106e2096c531859306c2062459e80d50da2169407182410bd20e041b8851f0b420dbc0c7818b0b3606340a6814f05d60e8c37a812b1dfe3ac415685fd1092111c76c82490cf22b2c4fd8a290c9e191c3288441125e1a1a424cabd052f0a5c77445fd8bd2063c3ad8abd07ef28cc502824901ba21da1d1c5e901c606240c585a5031a134c3ad8abd1dd2) (ReplayFast.packedGroup 6 0xf061a482b103150bc61788303026a0974158c2b11ac907b614e8040811707b40454377894e128c1e084ab0ade1534501813682e716ec1e0866b0af60cfc35440eb81d60ddc0b946798a3214542ce85951e0e110232ac5ef0ca919d62b7847d026d19ce28b86868ce315d41874555802622bc4828299107614242aa8575066e04da11cc2391de1198e1be8b6689ff16d4331408b8b72277c010837b07d2004c04a805f09121c9c060808b09fd094612881c48ca310f404a464f86b60d9c12d4647888e0e92077c29101de0a4a31bc537085a10942148077097604dc317857904ad18be0ab8151063a2632315c483026d10c635289e10ade10c400b87e30ee20e7428887b5026d034e30d866f01a503be16b80ef02de26ac020461385162592167c5bf059d18461e487910fcd040602c810101b1183e4e982c5068e2d3a300c06100b612341f645fd8b4e16aa2f9c4470ecd175e37681988bab147c73e45a78f021ce41d385a589a626cc1c645698bca36e217ec51f1d35086e03a821d04360bf4179c2f30ad116861e381d115910e2e3c08739074a18ac1c54593878a164a2cdc54714e21df43084593879a2e9a2b4c24d0269158e0228636836b16ac1e48924816f06d405b803c85b7129c16d84a48aaf0afc432454b852209b4020452580ee1052236c52512651136236844c8a830bec49d86b48a5f0d6c1b3826089ff09ec07e44c58ade118a1cdc60507361822250c50b026d123e18f813488e316a43fc426984d225da22dc2870bae24fa198c683026d05ce198817288ab0d343d8444d8aca1132229cc49160e34f2207c1cd167228f41498319067604d2206c625091d0c5e31283168817146c25c81590fc5102625d813685cf16b417343af875e11fc1fa44078c4627144c2424b8986092a080c483020110161b3835b04c6085a1fec47f026d0fde0ba812687e332840ea8ca487ab074c5b943d18a2224da1e7c47d01510ede22d8d7d096232f21d6ca7b1b010e8e1af824286f316fc42384ab0ade04da1b9c56f0a9a12ec0ff813702b2240a05ac129025e145405a4371804a05d4094436f967a13cc08c814b094d02ee01280ba86d312a42698cb686c316dc01687b9044a13c41ee856f0956149c09b432785e60c9a0f4c1e703d204d219bc47d066b0f841cc43338986077218bc5211d210c5628f84a083bb0774251431383aa1f1a019c033164d09a60198268862300cc59541dd80660772187c03312690bd6019855685b700cc58c424f80661bda125c0331645083e019820e848300cc58b423b806634a211cc03315c508d601987c8842b00cc4c0420580661152044c033011107fe019845283fb00cc37941fb806608e20c9c0330989063e019860e831b00cc11a418b806608ea0c4c033049d061e0198a0682ff00cc10a417b806622620b8c033112d0106019804082bb00cc297415b80660bd2046c0330119038601980e082b300cc3394139806619c209bc0330b4d04d60198378826712b473e4111884a0444092c003082904461e984250731043e019842b073a0e5c00183d707aa0f4c0b084b90b4e154430281058c160a0c49f40e58032069c5a589d51e0e18042ee85e10b6a144c31f82e30d0d038e11b8287034d03560398160817b01bc0bd89ce817705d438380b9825202d616d8140814300cc00983d909e20eec1df80a11e0e0894348847d09762c22055c4ed0a62129a053c5eb13cd02861d68398813310ac28d80030731023e00980de810b10ac2f686048107004448e407f8bd20f3a03ec4210f51019611180579d6a20c2024c5ed0c1500ee74e820080671f64019403983a20662019c0330b42164c0c485a50cea0dc401c8a29144200ec51980e3048100ee01c803b146a28b401986bb05d6020c0248a1c807300cc01c80498312062c2ea40398076026402b80330d760bac1b7818903160dcc1b0818d0142029c01c89f3149a29441b882230bd2096c0fd8a4f041607443a5890f11d2231c44f890b1d3a158c2a08247020e0c3c0c94039814e026401d805700660dbc0c7818902fe062c1b4837306c206341b8825b03f600e44f58ab513fa2a540e880dd10c2210c41a884d10b621642a083130ac6099c125804902e204cc472403986e602641b780a706e207ec1b0825b014201f401d805700661aec175818f031a01fc54989f90106092406e8a9d10b620e401c806507ae21ba03fc5e9031e06240c5822304161d443a587031d3a02144fd824910c623b4466807f09fd02161118593031e06242d2818d01ba023c04287e7109e20dc42c80b90492106c3098ac30072117c1eb86e0814f01f404c836f031e0dcc0c6801f002604dc02d83e906e207f2050c07d013200ec02b818f06e60d8456b8a57153e0dc4111825b157e0924047878914122c9400983e9026d01f603d80990076015c01986bb05d6063c2d2859b06e60d84220837104b60284053807d088602ec0558ad7157e282405a8a9e8157108405540bb831e2b3c55c8a01153202d6124808e81570dcc1b781fb031e02ac54989f9152a092406e887081570dbc0c7836906e60d840558ab513fa074406e885e8157088c1f840a786e60dbc0fd859b0b4a01ec220805713e629345278a5114ae294c11181d108422432050c03b013200cc0c4818b014229345288a5714a6088c21089bf0006))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17360ea85cc8cd719ac09a484f849211e2137c1df03c204d20c3c2bf030d064e039842b107a12e41ce87b50326132a0e0c38f04de1dd414a8e59038110d621a80171e1d20de7838e4707311fee26b879a8fb3186c2bd467d9b7e040c66741f98cfa07e23e3c61d0c4230aa3d5c57501a11e2e17182aa86f300bc1bc47718f0a159c74e8ed1106d1d6e31085e50acd19560e982490e790bb62c3878b10350656256819480e30bb4038865502691d560dc872588861baa38ac61d0bce1e12375c24508c11b1e25486288d63074c363883901831e0c2d24061800e000c030805b018209ec0ed4345894e16d41a24251852627fc358415580060c143e289c30a761f1c0aa41e783ce0942372c92f0c76134c28f875a8dab040c5f246d383a21b1a365c2230f551b26007865a8d8f3b4475e8836891f0cec24740d9804a036234ec0530eed19f616c82df051d19d624480fa8cd33aac45e465b86fe3d0a32cc8e10a22116622c813683f307e409a46578bce17a46e9464598ce35fc1248d4a89ff148c09b43458cf613fc33483450e29144e322864b0a26275a272c02d09ca04ba321c3c903aa1ebc3754631979e088c622462d85921d521bcc54d14060de22c7c7711211161e0eb819882030094080457f878a1f62206c5e5081902f62c780bc8aef0b0450c43f187e21f0a1f3c01307cd0de601783788a9f0ac437240c98afa0322299c01f0da512ae30f84aa84a3009c128452b80261a72087c5ed021d038e00c80e289c70044318435185da0d42246c0110d39121e2a7867488cf15444d3445b8afe2ab221bc69f087a08fc39080d708b63bd41f8424d849a19521f8c47700320e744ea811b08b618321f6c02b057e04b219bc5b7066d0f562868136876f17a46af4387868e0d04093434b8aea04dc271845c8663142c246813685ff143c09342338bd208ca141c28316d10ba628a812c85131fac695428383a2312a139c533026d09ae7558466833b15dc547404186760102051c6bd1556028c2f586131e69056e1db86c707e1028e35e86430bd6028c18286af0cae3aea09cc2830c31028e555826b06421af432182e30bd6056c302827305120bfc1c382e9064204e40ce80a285ff0d2402042e98d7a190c55582e304d60c842f5815b0c0a09cc14482e906f60dfc1c380a303f61104182858685d3002c0c58721131a0cfc1a5814e8147002c1af833f0696090c051814e85130dec1bf85eb0d7a1abc3b382ff0a9e07ec22042738d7a17ac3218aab05c609ac190815b0c5a17ac3028485086e16742d782e304e604e42ee86890cb63cd2139c2e30d920d2434483871625056e2f586bd0506056c09a86b30d5e1b2c364852b04e6167430a868884e70cc430c426b8d7a190c2f58a850c0e121c32c86d50afe0d2c13586b30b0e04dc33e827284d7196454283d507021b541a5857f0bd61af43038643090e0df4135800906f6001455582e3063204d430b828705120fb4556805f0cb60ba236ac5eb0d7a1abc0a587668cb31af43218a850bd6181c24383d506fa0e041358009155617ac35e812f10a20d1432d884f0da909ae28685710ece196413545718a9e15b409b451784f604d21f6c51707d90f5635e8725150a17ac35e8607090e190c55583d50a9e15c409b86830cfa1fec2d943d5950a17ac35e8607090e0b8c1ac8319067e04d430b83d510a62a5a1eac58d07a9214e32b85b28ff717ac3fd8aba909f17ac35e884f0ae2214614586ae909f0a2c1ac484d924a0fea425c6f7109314c409b43e787ce06c428a805c881f246c16085bd081d211e03a83010e9e152c10e4173805a0df416181190b7605cc2d94845853e0a8c09a4843801e2be22c4c53912821f141828f350c821ac41a28589127121062f88535082120f621587e30a220e722cdc3c50b3504ce21081328d730a7c35c470987921c241fd40ef860203ba41cc7791d7a1dcc7248837836e20d62e181989063299447b82008ff309247388830837709e41a081bb04b91fc615f840e842b00ac10a40e583ee0fa4072433787ae0cda3ecc3a50a021df44c947c980060cca363c1d103ae32ca064c37d06fe032422f43d58d8e1a241b68618876f2df41ea8b70875b0edc1d68da28f8f0c8c58247bf803208523ddc02b057e1d320aec13702ba25623dcc425026d1e461e287f08d57074c2eb466785261aac33342e985d204b23c7c6250f091d9e2f58af48e9b103c147474b8a5a1d262f682da8223113c088419381aa01cc0c984510a351ca64bb89d719f519963348665067e226a0fec07303f91c36278802d0e0b02d425146f7894e129427486f5897e04da022c61b008a1ffa379c41b15091bb600c87488dc311fc24680d08b4b0f142d2887c8ce3114420a4337877e0ef419b86708143008c05046d389c204f4096455988aa156418ec4550dae03b618e80ec862f179418b46d1839e2d2a367c02503011afe09682e90cd11aee2f28447062d061612481851dd10a5e147829105d60ab414b4259804e0962354c70709cf049c27381408a0b118428287068d1704d40c6866b83e2069a2bdc4ab1c62188471744ab8c4a188c72143c18782379c3128dd88783187430f8ddc85e30d2417885bd0daa15dc2bf871285e30f041a482b105e21b4c44d86cf0b1a0b0452388f912ee1a2a178c02b0de20d2417882791375) (ReplayFast.packedGroup 6 0x1f6627889b088df188c23744ff897613fa025c0250095076e30f81da8f7310ac22c455189861ee2194c42b065110962c5855083db07b41484125884a04921a7c93f069d199e33384a68197005c06545638bde158a3a6c54d0e9901262158048890719343ec40c98906032247fc19111c11fc601587f091ef0b0c35f44058bca35c2190c2ab06421012423cf3d108e0d043a748f390960d846b5484b8b7e1eea2a8c55105ea129237bc84b0a4e1bda14dc52705352116422828e916714e42ac8940864f22cc230409d82ea0c9c0a7809d1475223e3b9888f0a8d23c603788e891df395c3c28e591d3a1b2a258c4a90962028c6e748ed83a62772259c4b30b55239e1568504809705d402544978a8e3a443be84970751126e24a849b1cf91ab60818cd08b4f2e4c1f9c5a703a20fca0d7c2ad05260a3c1758295035e396a0cec6ad033a1aca0e0c1c112c2239a475c5e910fd23a61bd8ec091cf17a4587878d0f2e3a7437786ca8d1f1a7c21e83e10d1d1e263c48c8491cb097c132881291c30c1408c8f350f8a0b5c2f588c78c26221635e88c68ecf39ec442469b86f61a6a1acc359033a1d9a46fc263068e237651b81568ff71fec31189c491af040c65f48d58206331a128c9b10a7216243e28f35060a094416b88c691a7040c66048cd820633a2465c1191b350576009815c8b4f0f1c2d348c989a61e342518e79129522fe6e7861b1ba11c7645f871c918f1b0c15541138b6a044a462c24903a60a5c1b582951dc91c762f4842c8dfb0ab414a85d68db3088c444409186fa024222ac4af095a33aa04fc7b1013e1152338c61f05e505a60e8816887bb278c3bd411f80ee047a102c3dd040905564628b50823f14ec1bf81551e6a0c14006811f02ad17361e485cc8cb30f1c1c5442d8e821d4447343f38e6e1d042e14159852a2d4201cc03f0dfa1ccc01c40cb8cb20fcc00b842d0196056436c465980da0fcc75c80cb0e3a19620cfcc191b42067c64343fd8a6a129c25285090be20b6c001842b0ce20ff2462c295052d230600f86c8833f088c0cf48bf9d12234245ec24513911dae1228921137a272229fc53f04011bee18186f088db00b411284f10a3e128c74884a903af110c512885682bb05740ee40938bd216ac3c087850ed61bec0eb83c9007a27743238092838317a4111842103810576236827b09760572455c29f0f830acc14742f3829a159a129c3c71155073601581eb057e073412982f305251a1e343896305c60a3a387c7811d121f021fdc70f07f522be3be8a668ecb1d9446848ab874a14043bf84a91d7e22fc25248a796620aaa3e9c24b0f921f4a452c7650f35228e00b8af8866f00a419b48a18cca0a4a44dc5211135227e30f889b8b561ce43d183931d220e843db41af835e066244cc3c714f1225e08c82c30cc9111622284d8911f12541c6474386f61d0a446c1d113b9109e213892e8fb70dec75d41158fb60452237c5e50dce1e8429084d7080e12741c2840c877b11bc1de488b884212ca237c443062d036622180d880d701ac237488187021d0a43fc42112a919b60e98770822b19b408a439183a620e41c846778cee396a2e4c3c9080d163e0c58b40830f00ac0c344f98b7a172227ac84505210efe00985bb07b2008c1df858f09ea0c3a0b9c4f902e51e1e26b83c910361e1c4d042f7805a0cda0c7c01904d101c60c782f700e121ee008826890f30a943b44195878e065243bc1d10a8e1e147248e9d0b8706dc2e1803890e70ac415f892110e31fb4149486f9e7e29923f6c1e30042014402081c48ae3071c02088f889df16e43dd41158efa39241d38115036d13a61cb84330ae1109e27784e909ba130c3dc8427026d1c6e578875888f31fb438d847883ff07fc1dd437789e200b41bb4863857e25da430c37f15bd0da6253836909491e9e010840e8e4f13c44974061804e06040f381e900261c9c09a89b505c201823a6c49f1455171e74e871489b7323c70984471bf5113627e844c87ab15b41ea44a18ada1282226c565074211342e384da8deb0b042de802b0e99158e1178ae883b712b42b140f981f2076c3d3886283db26740f64573805a13c41dd822507a615cc37a84a28e7f21844a14105820a1cfa04cc4810916026225cc4c3125e02341cb43298bda021425c83290c111efe1f0839688b317b458d445188a21162295c9d50f9e14ac3df851107e90ca6194872a90db000400184150b5a0ef21a7c34f013121ae00b806d081521a62c5858d0995219e291893289ff12fc27f81370ce2129a05cc0b9025d13162628224889300942244409894e128c298840890cb004c0e1486380460eea430c00111551f4e00987d28cb7005c32d4841802a196a3dcca8b0aa218ea214c13704ff12fc13f442787a63c1c1cb800108fa24221fec427097e21041fe8398884f10a43dc43ab85ea1aca120c0770482093e2f68077040a1052120c5ed085e109c2b8824e822317b4087842b0222090425c841100060eac3f146718ada15d4208447f80e619c21f1c18b04de182c19281aa824b0e5c1ce847f024909ee21983e300260e62025c7b100de1184068827b0095217e26180a2866b10cc19a43798b7e128c1bc84a6829b3b440a6420f80ee14dc107485d8e36254227fc52d09fd216e2178427026d216630f8d0490a735f4428c1031979)) (q (ReplayFast.packedGroup 6 0x347c1c0851d02da2fb43418d2708420bf404f468380860a2228ec28906de012c68f8b83078e0a24699891110ba34c225ec3c70bf9095e1e884bd027a1384341851c80870e04484804304ad1a4e25e88b48c1f16e44f2435980361ec20cec5eb094e12941ac819c8ab3009c20743a9871e0ea420d84430825027e1c0809e88a30e04459437789a61b1a1a6c4e10281010e1c0853700860d3212bc3810a6e027e2ac84a48087027c0b2825700861384228404782ea007e00f8777142204f402387ab09f5013600f82c90eda13e42de837716720134307817504c10dde16484f9009a1dda173c077138614ec31740bb938a299a025c28905ce34640258013066634bc693836f1a62186c2f488650be6311a025c28904a234cc68c82e71a4e17a41cf836f1a620ddc3848d0f00960994623825f088e092438e829712ea147c34980bb0949012e1cf817500de009402584a3094a13b42708527124f04dc3708925872e1226244848708911c261288d3317061f7c3dd8c470b72111c3848d2c91071f4c1bd8921057e289c155835d06da220c0308260917b22f472d40bb823625ca025c4bb0d9e012c24f80ba8d7f16f401582c909e61afa48fc4d30e25225e2dc8eba8fbf0afc0ba8707167639123d2c5b50f49012e1bd855902ea01bc317831d072e165c530804a851b0be414647a58526199633d86648c6f16d444b876902321a0433d87a485cf0a241cf83f900ee0d8429b87df12321294253863b0f9612fc31b84130aea1194046848106de0b9a473c42b0f92219c4734919841e1eea3e5c7cb1a4d1e1e0ea87868f9724643e5491d8856004c13d84ff0739246608f80ef1221245e2f18360922334cc2f38d18921301cc73748e78972146a42dc3c510b615120cbcee91c96065a3e5c9090f96040c65147cb8f96239c484438b871616aa473c8e702063292354c769058600940ba8b310d51239e08f8d211a6618944738d1f078a151472b840709a639646988119058603bc17587071a323ba462348e7823e34cc312807711ce34642fa874f048a224448848e780ee239c488c69b1705239e08f8d330c4a075444882450492311c2d586990f02239a486c9cd0891242669387491a551f7e29b84a5094e142403b84bf0c6e1f7a42ec621109a216e4dc8856906717b4039845110b610521d7c001000e146c41e83af0fc51f2e68587490f9634323a4c0770a6e1d223efc451082510ee00b8069087626da080c17502011f6621088328e1b040c65744f1884210321b8c223041507fe6cc85e71c3902862f28e2c809f028438684f1094e128c2a684f1014200a41be87b106e204f402781fe8e1b05d438647d792123412393c48910d909761b6825c89bb0ac415c84dc8def188443b43b78bce0eda368c62117691b3642e8758880b10146ae45698ad23662112c9b10a7225042f5819d89a21b040ce41ef83de3b2205ac5ed0fad02863ef80b50142089405a4673936214e41ac46638c4219ca1d8cebb0b5a0ec2213c4271c310de62f68662816b1f7c05a4377958e2c2c36643618a6e01dc16d40b5816a349c1bb85ad09e20de405a836f06c2385c6ae8e1311fe074c70c86210ee2211c21346738c363872336c02d0eb919a633985da884f179c6cb430d861a0a4a112c225084d11b62368c9f0c3a326a05ac0b50cd2089613482a500220a44112814b0e1919a605a80a107f2109a262c5ef108d109e278802d094620fc4cd8511098a0eea1edcde50c3a37a21b9c61b084d028601684f100320284253837303b90f4e14a86d0816b09441b780b483af17a42f28d82816b19a46238669192e19a405a81d70c4232620ebc4f1094612a4112851f125e00b437b81d718cd02d637b80b508da395c43b8ebf09e200b411284a30a3e12a42a685310806075c22183bb07a204dc1e983db16c111b630d846c8cd302d41b08669122e34c43ec8e35118a36ca334c66906c202d448b8727121619b4278802d044a128c28f84a9121a34ca336c90b09e200b411284a30a3e12a43368e37118a36d2486c62103ae347a336c5e50c42075c3b881d31bbd19a633487d9016a0d8448b8e3d1a6224342b3814d0cda36b23ecc5e51c8119a605a86690fb2245c488861b0ace053468c4669816a0d8448b890b0cd20ab4149822502963b2a485c5e90bca36d2334c90b0c3619a434c81d31b51242e6d8890b118a188471c491786ee24562d6884692230fe469a8d1b15d605343ad490d8c3a38ec4628dba921719a434c81d31b55242630e8d0891e723cc6dc861b1b7523ce310861d1b6d1f662f28d328def179464c40b5909602d22ccc72101ae0a8413744dd93320d4409a4375860201d41ba8351146d11b63108c9c884f188468340b58fb202d21d8c53913620c1479a89ff0d6902d61b78361016a11b4487890b084e24bc26184dd07621bdc219839688db089405a8531122102d623682250a3e101427884a309522cbc484802d06fa1f3438b88f3121a02d40a58291052a16645c6446d880a11b2488c40509e2128c112854d0a3e00b4748844307760f4409b83d31a95075e0eb8e90921f243c6b986211ae9243e30e861b1aed243668986211a21242e6a886211a9d24265fb862117f11f9e11187e68ae7179466644b3884212ca1b9c373097615cc05c49038bd217946a249018bd22e7218ac4a90629) (ReplayFast.packedGroup 6 0x1e6c3bd877f1d3a39643b5820c8593248414a84ef1c26385c70c82ed109a2ec41e288831b990966038836f00e2028c12889190e8a01340c384d31b2e36cc1fd8db4830f0afc14984a702961c4a077c9150e85026602788e70bda0cb42158003073a116404c84fe815b01a40568582814701c402780ef0176028c038804f0e8a242c7008d8b057e188416440ef86de37fa076c2eb006902ee1288070814701c40278ded123201c203cc883057e1c4c59d834d169d01c60768c8700e203b42e44071830e03b40778079014601c47058447057e38b431080bb05a60962051c18701da03bc03c8e0b088e1bec55787bb0b7238841e282d30a02186c25480a2843f05cc707418781da212c6f940ed81da1f740c380790aae087c37a88c2843f11bc64c41878dea061c10f80790a8a111c2f4857f0b961f7429784968a8b1bd42e587451b65087e37a85cb01de385a0c3c5cb0a8a087c0c345cb81de1d14076855707361fea2abc0ef119903b6076889c8a8b1bd46ff41878f7616fc48a8d8a81df03bc03c85570a8a061c2e4c6f51c55061e1c1811f154238b431080a1183201b43418bb919e623bc43781871c51155e07785450406155c6f9454581de1d146d042599772260c71040ef84b201e408f854501dd15ce12286768a8b1bd43b681031a02040c26b8d030bce21342a283c7057e02845bf88c113062f92077c10301de331a297c62509de38ea12cc6f5023e03b442e852f04062b3412c42c985920a4a297c0ed0e8a362a10fc2030aad01e603c8dd700f225c205ec625017905865d183c91bbd024e60e861b1835022e2f48bb080f301e40458093190e1e9c10f801300420dec0b087dd154e14bc2e582bf1c16265c4908293052a0bac01a8c188a5f1b6c0f5c9971b25032e5578e0a814f2efc30e8bba8127022c03c87450196321c37a80a7153636847058bb91c5a38ac31080931c4216e401582bf03d63c24297823b123e24b2053cc8706f6225c0538da11c162ee47158e21088e2abc04983c90c22186c3b182210de638a21d7c5e70bd233ba092c5731981022e09280790e8a23d43d3808b07360ebc466408b8026022c2e4842b010a0e7408d89208b93022c1cf87568b0f18943118c9e824b1bd409244278c4a187c6dc41258e8a01e40658125192e36cc2138e17075f111c24b87dd0ed9049647a837b024a0ebc44b804d0c46135c49684070786386434f80a118290ebe1cd862309ae24b470985c91761049631184d7024a0e6e3ee804c824b24b46cb40cb8e8a0dec03c80cb0b7227da065c39b0b5a032c1cf83af0856021415f892102360e5c09284118dbe0fd21cdc37b13ed032e2f887bb01960ebc21580850de20afc490839b0d4e071420885d31de61822292c5250bca2402292cbb50bce2e4a1cdc02b0cb610ac1cd87990a490e1e0818cd4839b040c5f5407981da01e40e685b91b86022c01582bf03d63c2459c852f04c208ec1c389c10e25093637a8df6839b01e42dc81cc80f31bd40768dc301da1f7403c8df310ba38046c5802b01421f54605407981da37cc03c821f86f600840098f3880f303b43ee885d00f2380410f85671d7a2ea46fd8587057e0a5479b421f8bca37b203cc0ed0fba370c03c81618042004c3ae40799be601e4566885d0ace3af44358dfb18162ea43f38d8a80f301e410f8161049a0c0427a40ed8e8a155a042c085013203b2060c7790181028e0518e288ad30fe42f485688eaf09ec00987e3107a10ac07688b5194e1b04786440b80ee102a057c0af115e1d5a47ec447092d23be08b8dd691d3179c5e144d995ba1362457c443115d02be29b80af11f922be4578772917b00ac795468f802e0cca239c01700d21a7c21e868f07ca11cc1ce48b584f61af407648b38856270a316cdeb0b03040c66b456f874e2e641e38d7e86ef129c1bb84a489ef088c5f044e79e7e2542258c6230c3e380a164c92105d60a54164445d9b2a0bb45c9401f8fba007a213c5e91c2d09662b38ebd0de22484175829504b10b262b38ebd04b306640e788bc83d30e2c69041398952028c22a84b119a103b60248139010902f63118de88143179c47740718142382a026c90b084d011e2b780bc803f01c4425801f008e0964037802702ea139c16484f9009a18b40f4869d09ee034422e8a6108fa14f44bf80ec808f01bc3ef82bf008e16043dd48a5820633ba44ec10319b921960818ce290bb188c3128e068f5738943108e268af72efc3108bbc803f009c207807312ce0afc0ba801f0fbd120e241857b0c3a38ca334c6690bb91db631186251c811d4e60e8621183d013602684e68e13079c09a46c98b2e167426546c7878a0f1c5d745958316182209fc2b7027e2d3a076c17500de1b5c07681508173162c2ca84fb0171030e06188e88aaf16fc15f855718822742341c0210d91139e2de802702ea0b24316889d09cd19ce2b7853c8a3b2434230438b898a012a190c0750602133c1368320865b239c0b04255826e0f844924117878e0e2a04ec37f00f239bc2fa8301013a0cb2038c11704aa1d4c03889c905be353228dc5b50bb9058628d816106520264232404b8512094402542258ce6089217ec14d0e3a1e0c452404b85fa311c02582891a322444699836f1a3e34c4310885b1a5a13bc1798d0e85fb0a241b782891a6634c431089110096))) (q (q (ReplayFast.packedGroup 6 0xe4c2e085131d0e17ec5a081cf036e06f43a08ed109a61ce474480c118060c546ca41d7815a013c0d6836f03fe09a44bb887b054a000c15681d7009a0a5c1ed85c10a263a1c2fd8b41039e28540db8ed10182040464743db854a0a4417c826906d322ac2e8858e83af07fc152829105f221ec188836f0b0602b40eb829718ce22ac04f8175026a1c1411b84e10e9a2d040f8872883ff0dbc056816103fe378470a83690b561ce4744807d18490da671f86211c790d4e3e38c2c857b0a743e04161809e189c1a982bd0c4e02b4026816106de23cc2cb8d7e82c3013415e80ad06de05841b4848482c30f6c31386f318ce146c2a3877d004a05d438284d302c20e9a2cbc5fd078a33146008daf1b2a15be2108428890b02b42d582f30e723a242b78011038617f41e284848adf16ac7448739097a17f41e286c700fa2d6a1b4c6270b5218741b982590d8a38dc25b84210baa0da228dc01103850f6e31383da890b1a9403e8c7c857b189c02782bd06a714dc03b84a5087e1d2c4cd86910826010c23242bd8c4e160c056804d057a0d4c008848511e61a2c2d58d7f0f021ce425e856f08422e4a242c04d090a16ac39c8e890a3612f45ae807d1761146e1798c671cae39646e68a3b013e0bac28f820d0e4a3a42242c61d0c3639021a9c58300660a7436f857e857b160c0278b43057a16d42bf8135031600442e886170bb6146c33f83ef0b2e12141a9860c8e7f1a1c44a88b08d171a2c5fd46c58c3a186c617468b97ba21bc5aa45838542160a2e8c1a103e2160c09a45a580320e042f687b90fc616cc07185d1127d138e21085e5085312dc30e8718875700442718033053a04d21a8c61d05f909fe25482cc845b157c00882fb00660a740f7c135031607ba0b2c2fb0afd05166f1861d1bc102b60a280ad002a00cc14e82a103ba12ec13f86df026a063423b828508510516034801506020d444a78f3d045a085c1a08134815b0054134814507021c5c0564145860a250429c89b10bd6266c4d283aa815b051400a89af04d2013c1c081ad06de1ec447980ad0dbe1a2c0b285370e42073c6c5804d0b4a191439e416580d2129c21f812102ca05422b7c38f095224f42b7463586761c4a0a2c145009e031a0a2c3810e2e051215ec2bd0d8913466328c690c6a31aa0a2c1450abe13443458381009e06b475d836f0b811bce16488bf05e51a2e00a8033053a1a2a268c2fb028b00540a2803305420a7436f868a87b7186c1ed443f969a129a11ac61909b611e45d44145886e080c00a8269035a00cc1508721047e073c4bd8287050a01340a284a509461cac2b6860d09c208d20a2c11b0c1a3bfc20d843f09a20dbc253851f028a0a4c15681b70e82392474487a904b2151a17dc2fb0de510d60228c76885310d421484ed08111cb65e3862117891c7630d861d17911c4e09a818d03dd1bee30d861d1c0d1bce15d82928dbf0aec362c2f90525172e02785ca8d6b0dec67487b10cc51a960e18bd08d2b1ec461f46838e1630e2335c6951869199e00c83b08cc71a5461e445b91a6364a0a9c6b508b6054a32dc7b117a505c62f6842b02e10cce00c83328caf1ec464643898bce340a074c715096e03a218ac421161e0c541c444839a0e33ac210848287270f141c9465399862e544378da28c8f31b430e8c6880f301e463c41d783ae195c6bd45a58b561ce42a3877d097a16945cb4619888e370a1b3c3c706cd18465b2811718dd085e11481a704f2085a226c79d0c321cb42cb879513210e4e1e38b9681b3091406c41db81ae1c8414a81cf0a42179c3c783170d2a16ac0ed8e790f460e4c3db86990ca611322e5c36f1b8d031e2e5884113c2031c443460b8492325203ec42112a601f2304cd930e1631ea2f8c18d034d174e0c581a68b97278444389c70d4917260ba8025024d15fe0c5866a8ad3304430e8c0c8a0337e430e8df487bb1404312861f1c390d9e06e83dd0c8d087603a874f0602091410e822101cd0216042893f06ce1b122abce290c3a38b22a2c6250c3e3812213c4271b4e18746d1452f848a1412280ce110c3a383227fce230c3a389a26ac17307f5131e644861d191912ae3858c6e89130aec0c544838a421ea223ac0291e3911661bd87b085131794144428380e20a0a12cc66304b1083e107828e8197080c065437386e61f5a21dc59d091110962cb843a882f17b448e41ff8ad207fa1fdc4ab09050ec61bf890887370e041d843958b2e109200ec01d09a90d3e00f8d0c80e30644038401f803e028a030c37b00c10a26312889a82230bb4144410f821e044421587b90e7e0d3c0428367082d0d36290871c85fb17942f942ed809e07a2169c61d05e50b262f4844705f9028e05180710592013c69042c980e20e2a051c0711a5601c43f540798c3a31d2038c07106de01c4128807901460b2448c832d18ce13bc4908187052a134c1a68c9319060bb40e082d2869b061c2698921052a13bc1c08c99191e188405082ed11c62f4a196c04f18e50b4e5eb847516d902ee63b862118f101e616480710176080c1c0802b0f760afc49080790faa16b41498a27067a051c0a5800d094a18ec1ca811b0556182c1b680e08593028c3a28c5884b3386c30e8e1e841f128c26386668147028c038825104b2080c1b787bb030e083c269839b057e0a4c17582030592) (ReplayFast.packedGroup 6 0x73c0c2833904d2189429082d308422c3c3c687931cf21d1c35186b704fe0e3a169c2d9002200540018bcb020304042e88a1484db01f467941ef956e17a41528269000600444bb8291067222ac2c1818b026a2d0413c8297020230ca0ebc10302d62adc0eb816b04d222ac4bb82a505220ce417582ad0022000c2f4807d0b0604d40ed8b41039e174413c818502022f3c5b28c8508421b320edc977054a0a4419c88ab0315075e08181ee82d7075c0ed801515f201f40b583dd05a60ebc1798c3682d7076c00a81d702d609b457c8103062a341c61f86250bd2005438543158206005457c861f0bd2159c18a814d18850c5630f85e90b561e8c2568521062e1edc22184d310ae0f0c01683ba84db076c0eb816b003a040c03e83c10bd200543858af91865076e0ed82d319d1076e0eb816b0bd2076c081823517d2341c24186250dd108d630f84ad0dce215c3ec87a107862fac2908317005a25e43db41db82d600744b841d782d6007403e81d7002a076c1ee823508aa0b4c66b8ceb075e16ac39c885708460f0c1e38ce716f207dc3858b01186d08d600e816b03ae1ab40edc01512e2040c11a8cdf19c6187c0ed423599fe0a2468141d782d6007403e823507ba09b422a82d319ae0ebc42b83c5078e339c5bc80110e16075c61b42d3820605aa136c01d02d61ab411ac5e912e2040c11a8be91a0e18943ec42358c3e08a43ec8bea845312b42908b2f05122f7a10bc5b511ed05ae11487cd04da05ac00e807d045214a411a85b703de085c5f1818909660004014868283df00740f7423580fa0df40f7821717c60624678842109ce2dec00884750d05085e03e84b709aa01f410b8718845301f4294801d0452005411a8dcb1bd60f747068ce5096e21bc42b8bad07860f1470481f71602182211ac07d19e608d4136c07d1c5108d603e852903de08d456a84b7002a01f41368df9177e21bc1e38a4b07f618a422385b509a6195c00488f684db37cc30e825990de2ee211ac01500fa133411a8e2d002a18742148715083639e412c8791047e0d5c2554259802a08fc3858357190908d625b8213016e13fc30e80a70b2611e441182490cad02de25b88570b2602dc5db422980fa14a400e82291b9637ac1ee8e0d19ca12dc4378857175a0f140088e0903ae1822114c01d00fa14a41148cf71bf237747188c1f096e10843b3838f0e32111c3b9877507f604641618c8d0efa39641758eeb0a0908a603e8cf300fa0074714807d0a5207bc2148217884230620f7c07d1bad075e095858314760be42bf412b853a07d40d440b79be221bc6ea401d803209a40eb801d198201f40818d92803b01f400c837b025602dc01183d9122620dc2ce83e70a2a142400e828108ea03e205bc12b042e01f40eb842700320dec0f78103199a04945ba8cc50a4207542068e910ace106c3d887011da20e6461883c3016d04ae10b81d70256235a10bc1d703ff01f46d041d7803209a40ff81d7042e0dec00c807d07ba040c1d7870b08ea30da10bc1ff03ae04ac2c041ff83ae04ac0ff801900fa05cc1fd810306f611d433141ff8206338c312801906f61ec4335401d80460f64489883710d200742848463077507be2db8019066e0f5c3768943106e21a445d83b883af0064134812b00fa14a40eb801906f607ac03e852900320dec23a80190e16321a0f5c7b10955075e03e83fb02e614020c4ccf70c3a33d20a8c6cf16c904ae00c826900fa04ac22d812b00320dec0a88189199a1ec435d8c308313040c0a8c07d0256109c00c8a9b06f607ac3d88c548257062403e815107ba00641bd81d7075e1ec409541d7820606260a8816b80fa382a0a8c0190bd20dec0a8816b02061a5400c816b0206187c35a416b80fa00642f4815108b2321a0a8c01901b104ae00c870b1159048e0818c4281b31c3c21640bf931626341ce40ad979e040c5e5407d809e02b42c180c100fa211c18084cf00ea0dd448a8f3d0bc617d413682a502d60cf41568135075608a410b8b2d00320684122818904fa048c1b784a3107e12a41e881b90bba39242a3825908da02fc223823481830c144a085391362262c186407d8b0602b4095815102560304056804f15a201f46bc8d8517fa108406c826912ee21ec15282ad17220a4436682f906d236220dec5d116810366027812b01822b4403e8d791b0a02b45fe8421197e36442148d8c80fb01f4152829105f209a4001887b0b0602b402782971156062c09a8b4104f20404639407d80fa160c0088033053a1b7c0f7407d8b0602b402780d91bfa0dbc02786fb0b561ce47448ded009e01f460540d9809e36f46e48b9f1b8a18741b782d318c201bc012809f02ea1c1428f85310a4e1cac2708687026e1b8421d80d91b82185450540d9912203647484161804a28ec0ba88d8825700642c180ad03ba262c25f81610255030606080190b0602b40ee898b097e06f40b0c27b02c210220dec0c1025700642c180ad03ba262c0198503003200cc14e81dd097e0584204843307e204ac0c54161803200cc14e81dd097612fc24f84ed061a04dc17c843303160fc2095c33d057604aa060c583015a03040a8c53700ee12943a5898b02a214dc25284a700ee013c021812312ee10fc4cd869108ca104a060c161015a013c0d681d706de36c44bb887b054a0ab40268d7f07b6)) (q (ReplayFast.packedGroup 6 0x8e0338a6c803b040c6044005835a00742f587d1000a0c0c117856304320a4c3f0834104f2098a002c005023e0072002c005045a0072002c01d000a005406b82a1053a0594011803f000a005406e87bd01f5008e00280d7053a0a8400a801d02ca0014390801d1e6a06ec1568069007e073c06b829d052a08fc00a807d004613342f581ad12f60a1c14286070d6e037434287bd0b82084c75d800913b606dc39d87ad012218e430588151022205c40c85c515010246132864509a220544098619027100fe002802300fa00fc1d6807d01ae0a741508015003a3cd41568165024900fe002802301ba1f3403e80cb007e375a002c093003a030c002807d004602446d088510206332c6648cbf032a2dd2049c093003a030c0488005004617ac79a87c5060a075c15686130656054c28f80e501c6040c67f8ce9113e3372072c1ad0d5a19140dc87411d1223440818619186500fe7148cf3030a00fa002c5eb04e200140ea855f030615fa049c07d003a030c04880cb004617ac79a87c5060a0ab406e81d70c262ac419581b902a61d0428f8e891bae024c5878e0a81272f8c604809302d5030e07280c311a90396011807d01860eb400e89ad0265038e2f488cc8187039400e80230f8a0a544d681d701c6030c2f480f982060bcc61e40e581ba007403e80cb03ae321c0c282f281c704e40818cd116f2339c67585a319d9030e0818100804700742f5807d0032008c21580e903aa1ed4360854103160122011c0dd003a1f6c00c807d035a038c072827b086e170414c891307b2008c4348e470a2a0174187828101f2030c1dd40e3803a00640ea855f01ba059400c81ad086e00743e28037060a17ac2af80bf02a61f6c2e0802d80321ed42af837b0bd60bec0168135001a038c0a48595025210cc0bd41d7860a157c51d41d5853a224c14741859c56186c71441339b4a367c6d18b95062635f2098c0150be104966cf8b950e3635f207dc10301f62dd208bc2fb0e25043e0b98c088203188c42c40fb999232fc6658787198903764d6801d803a08bc2f7803c818f17942908132807b0c044ca40378a06050433c839c803b007446a81ff003b007401e8125006d020e30f86251a0d00f600e80c7006f00dc00e80dd01f600f4041838904d200444bb82ad19a62dfc1bc8cf9079a1d64724888e807b020c681808301ba00dc00e86250bce09a401e8977054a0a4419c8368807b004466e83f916fe00f467c40fb831e037606e8037003a020c1c480fb0202341c3388c428203004408b40fb8022037a06ec037003a0404041810f00fa13340d6866d0262097c6698c3d19fe2dfc5f38249095a037443a80fb0cea1674127413188ae00040018130821f007408781008263147422481750dc21c9a080c0370202006404181310106040400c803719ba334c67f85e70c4a12b442b83c716fd04c66838cd51702338c256861f078e0e2442b4101820200dc095c1031a05045e3128116820300dc08085e70c4a040c08bc70b187904061d8801c81d30e64786839c8107040c01bc03700fa38b201bc083006e179c00e82a500fa0a5c2c18977054a0a4419c8c8708ae22ac23085170891020e03e8083003a179c01b826901d237cc4bb82a505220ce4001807d0bda166c1b48e2081d300dc310807d12ee0b0c7154083806e01f413480191bad00de01b87cd003a031c01b40818f9a031a01fc2591be500de00e803f006e0044011875c806f01f4716807d19e601f400e803f1542020c26a807d070613343368e29035a12dc0748e5710ae106c72c83c310da115c227825f156203ec39e8875006e2d640408208807f00740e4807d0106007403b8101007e000408b8df91c622efc1e38a650ee61df43f484d302620754713821707f62a9c437411780fa37cc03e801d010601dc08085571c52179c12c410199ee06245bd8cd90bce17b408b403f80fa020c00e8e2d0bce01f409581010bda179c03b807d0b3606141d8803f0c2106161c180b71c4505ae60d886f16b104ae30e8e28824b0054336410186fe07aa041c07d003a01dc0b88dd6807f04ac14b82a10afe0be40bb88dc807b151c3d785671da216ac37f87810792075444886431036213c3ac85cd074a173c01f803d048e11ec2b282d508960abc37c879e803b01f4080845b02d6040400e82a504d225dc148801500220ab419c808317ba2dd421086cd06d23312041c103003a2adc080807d003a0a940b58bff0842049425482cd19f609a4008897705222e5415682dd06720c7c3668082824b01f4080801d054a05ac13489770522004415682bb05660bbc5ca871b010704d46cf81f10b1d00760b58101003a020c0928cc9199a1f341448cbe824b040c00e4083803a05ac080810319923334092823504510076080807d003a0eb4213816b1536369c6d1818517fe08fc04187cd1b0d020e329885701060f146cf418580fa15bc661416b80fa040400e8852820305ac15281d703de0ebc13489770522000c00a8011055a0bac19c81db1682073c16c8185020230da0f7c16b156e05ac0eb8103054a01f42948269000600444bb8291055a0bac19c81db1682073c16c8185020231ea0ebc16b003a075c0f7826d03b62d044bb82d9054a0a4419c82ad04d2004400a827f17d62e0421086cd0ba233f213fc5e912ee0ab4152829105d6) (ReplayFast.packedGroup 6 0x1c5a084c0050c422ee4084800f0f56321435c82c30232092422382eb05f201fc42281fb083603dc78740ed91fe00140ca862101da042631b8e2a81db1eac05d8c1681cb23fc4628391078a074c20e841f10720f2c1c68103021a323452e8a591d521884399877d10fa11141d2409f8206009447f809f1c5a188471588ff000a038e31b8e20807307441e38839071a0424086803881771da408c829501d9027e1e281d310720e340868ea90d561ccc156877d10fa134c38340598d5215ea012c06700b21dc40e082c9004901661f981c105920e0402c8be701c630f202cc1c105920e0447f80bb00b2027c5b7871717b1027e164862106de325a02cc059013d02ee0e883c7113220e43bd838d13721fa204fc1c111fe0dbc61386211851019e47f809f0176019c0728cf311fa310c1448c3e81cb040c05ec567029a321a033c09f017602f467984970886151c724806714861182071c16d16fd02f604f80bb0f0a3a742d587030206038c05e808784461084043810b0335038e04f80bb0f0a22640818067055a03660a28bb8817b23fc0728c1e817723fc04183fb000a02ec08184c7118a18dc27f40838106062205dc00511fe038c1fd40a7814e189430f8bc6813f0b240e080bb0ee200960128bd305060e0438b40258a8e39242d587810702027c0b6802500ce05d415687050372134c12288da813f151c724809f00ce147c15687551d2102ee0e082c9070223fc1b7837308da04e40b6813303a20f1c1298a7908861cec19340678b561e042b9850480cb00140884057800a0e2a01fc06700ca00fc1798c66807f019c02b806518ce001408888ff0e9202544308005022223fc1248297052a2d4405d8625007e065205dc8c51ba9025605e8ddb0c42377203cce9d011d019602b806700ca1d24179800502220a5c14a8431032a18940c1406580ca073405d8079000a04440508877086210ac04a8b52817701e400281110f0a028474e808f08622f42047c1d3106a09aa03cc005022223fc0918005022218943108c8b156210c443086310f110196002811111fe026202bc06700ae3734002811118ce019403c8dbf00ca23fc6e486250a4218647484079800a0444633814d11fe01946e4875b0b95019647f82c900ca0e1c6ee4065859205946eb405780ce023c02b8005022222dc0328017000a044447f807919b2338c312865519b610f4328839d16ee074403484730ff2088414b8641044d01e600b837b000a044408180690e2e2e9c21281d10ff2065c11082eb087a0e740748661044d019647f806519b2338c5ef86250db1019614b8103052a0194604405780f20bcc002811111fe0a5c14a80570d1e02ec702836f0df502ee310861d06de380a02bc24916a223fc02b822316ae1f4c2b4407980f202ec5e6868f18ea00140888c350ace21dc75e8b630402194438840bb800a044447f80a118f101e6002811111fe01e436e80ba811f019c04780d902a20bcc0e6c005022223fc091415181b20bcc0a841b391121aec27b4165888e0d320a8c0d902ca05441bd8005022221dc38b8b5e82a30594002811106f621dc081815082cb001408880a101590366002811111fe05940ca8017024606cc08180d91c2106ce06c8cee832b001408888ff02460a5c14a80570446073460f4123824632320b2c37b000a04443128195002e059414b8249052a2d4406c87171759054638b8150832b1894002811102ca0a5c14a818380ae088c60c41658c4a321a047c08f02ca0bcc3478005022221dc2b38ebd000a044464a8c3d16d208043288a2e82cb023c0c182f302c9060e04782f3011e060a0c2c4330f7d060e002811106f621dc0508b530026196a0bdc36f08d9023e002811111fe023c0b282c91c310596002811111fe3262047c0050222188430e808f05920a5c124829516a238543e986dd1765023e04786dd192d023e1b78c9a80cf019c047816482d716d4332416592e2375a0a2c5470d321df472481cf03722c0412283c30b2103ce0e983b4811f019c07981250d9e023a07ac6230c4a2f22047c0f5028a023c0a489a3020622345bf4161828205820a4c8ff0ed9051647f8e2d028a0522072ce290b8e03920a4c0a11831051647f80fb9c56188471640f591e20dec47f802502ea02e418e80470a7903ce47886a881cb38a467982071831038e3b48119004a05d418c88a680cf03ec1b781450086039447f838101c605b40338dc91b8e1bdc5cf406781c6016614d838102da019c455802502ea1c1426984ed09c2050409b83f701e60ab422481b300b1038e07280e3070201bc14d8149013e05d412b851f0a6204dc60280f50446112402c8443048a08cc6e64149800a0d62071cc050446038c6ef4145925e18ec0d6814509860a6c270856d04a90516497863b0ada130c1c085c10aa22a2c2d985f909720e5c1988448825330443108c0e8203348c3108d2481f70e0409480e511fe03ec0b6810081f7039447f80fa81cb001410180e482731b141a941298d9e04a2099c71d0e5904a6478806f004a027c0ba80470a4e1c1424f84e1124d049600281e8820305146f180a1180903ee0a28877174503960258d1c81c7074c57783b30769037600a8093031a0aa438940cb854e07d40d240c3888e1e0c3cb87650f35024e0f9896c8123119c3af407d85ca069201fc8c11749)))) (q (q (q (ReplayFast.packedGroup 6 0x24400f80a300e6178c07682db0a4614b441982bf0a65024604f82b1012203cc0768011017a06a415c887081e7024404f81e301db23a45cc40e583be062c13786c30ebd03863788921063209ba048c11f00c3027c03080e1004202440f180bd0572038e61d8b48812317942f48db50146156404840e18bd22e6205dc89301170b140c54061813e02ec030808a81bf013c2df80c5891a007a05ec2b103160142048c22d05f61eec15f86f1003e028c2d785b903ce289c422815d02da090c048819c80c301840f1872100a208dc00881a9009a3be40704061809a178c00f80a30702183c77c816d0b660afc0f3828f0526289c07080610ebe1a9c0ce40bb8b7a02ec246808b81162e4a05dc559014502d63868d58813f027c6a040ad820632a204fc09f014f25a46b1409f8bd235741bf85e71ae2013c1fe85351aae352c25384a509a612a465b8d6b018a067203ccb8f0a4a01e204ac103154d020e0e981d1178101e600b8b9c80df0064311861f04d235ca036c0051a2a23fc6c84065800a0192033c5e7002d019665581031a9101664b78d548073040c65d40298c4a01e43c740178072009400b8029013e03e2014c017004a013c05e803900da009200bc039004a005c014809f10ee0df40b680588053009400b8039108601b402788771771005e0128039002e01bc03280670052040c22b883b17ce23b467c402980ce00a408187d919d100a603780670ace3af401488ff011e30842db83df182a0ef4614406791fe019a032c039002e01942b386ef1d7a1b2c012804f18310196012803900ca020c05a4065804a00a401c88ff009e0e7c03280bb0106222c7088621043d020e47f804f0b7603ea033c4950c4a188c04180bb00ce1ce41c78095071a106c22b8afd078621b204ac1731c3d020e027817301c501be1c1800506fa006c23a401780720094037808312e2029c451809f002e040c04a8005035a0bdc0ad409582061cf41248c3c8107009401c806f01be020c05682230f6623fc0278094815b037c602808381061554056822301ca23b4444898881cb23fc1df876c815b020c2aa88ff009e039436a86550159039602783bf01c5037e02c81d1013e27744d1409f82e60522037c025007201bc04f804f1bae029e1ec869e813f013c6eb804f0aaa020c04f8e208107004c1be847480df009401c804f01062ac403780a71742055463140a7802e1ef204fc203033d020e012804f0106375a04ac1730129020e012802900720604037c04f00de074403689dd183101be0278bb880db23fc027817301f5019608780e2807300e400287ea807f00146994039800a00940278d2a804b019401c8025007e01bc1bf806d02061c5c43b8b7680df00fc0328039004a21dc0368083174e003c43b82f3174e037c637406d91fe302c0508e00807f00fc012803900ca01bc036887705e6040c42a824516ee30d4034808781e21fd2036c49100d901be012803900ca01bc0418df280df00fc012803900ca01bc036c8ff010e01b4603408798161f640508df880df01bc041c38110ee0bcc639816d175101be47f8c0b10fe01b60508dee8073009401c812511fe01b44328df880db18946f940578a8a140201cc025024a23fc1b78dff0c423802012c039004a00fc02b82f30b56039447a8c8680af00fc02b8039004a01b41bf887700de05b402c837f02da2ee2037c11f00de02840958e2c80df268c60c406d81ca16aa02cc10316fd00e601f8057004a01bc3a480390106047c1bf80590e6e1d04216806d0c4a161c38b876914d62dba036c11f191a18846458ab103720dac15687a519090166036809f023e021c460810300b1021e4608bb8807300fc012805700de1d241bf816d00721cdc3a0808703a2170a043c11f0d5203d42bd40398e920dfc0b6806d007101660438b7a8073047c01c8059013f17b432c405980b2021e3128b808107047c0418087023e0fec08184c711821da41248159014d021e08f8083023e0dfc0b680a703a22264418873b036e0ab41478295115212bc714406f807e015c012811f013e03b404380ed023e01ba076c0ed01ca02ea076c0e5085a2f4a072c7390f0201dc29b84a7094a134c25483a881c71db43a940bb8ea21cdc365409f8086047c03780878446027c00281031c5a188471580e302320bac079406f80de2f8c3128bea80df040c60c40398072040c02c4025804a015c04380bb10ee0bcc03780e5020630dc0a28b7880df395c72c849111fe040c6778be10366088c1b88209186e0bac122806f02ea28ec0a786d708c2059c33940bb91fe18944524087804a00fc02b808701761e1447f8e1119ca02846098899175a0bcc63d80e5028902ee1c084bd01761c5c5d840bb91fe30540508e18810f009402b803f010e382c1f980ba81b316d433d83451142134c27584df055a04dc30a85d90e6a18ca05dc38111fe0dbc38b80d8810f23fc04389230176304a043c36f11fe021a06cc6d11765021e70b86211c31019e210849a804b00fc02b802500ce159c0a680e5010e33cc24b8443187a151c72486eb0371021e3c28e9d0ace05342d58703004a040c0438c871832039443b80d881cb1e1474e81ae80cf00fc02b802511fe019c04fccf30c4a340a033c03f00ae040c0338025013e039447f8203035a00e40768109191a2efc124844711ca) (ReplayFast.packedGroup 6 0x17e2d8884707020214007805f04b604d417781630a96008a02fc5b1108e0e0404280090016003c13c80f704ee016c02f80a91dfe14642ae825f08360f0c12285b1108e0e04042837d06fe1124221808d090e1c1c36b82ad05d6022c04880ad00fe1c32048c00306fa12d400b88d68117000c6b184b5002e361a042c5af01890206168876102760d540ec406b800616aa020c23b09c900460018546801b0dbc001800d00220204625801718b2000c042839b008211b40088381011621fc0358bd2811703bc63340858e9231fa040c7fd01450106020891511010046040801118950206006804f01460ac404085b903ca08e4334873f0fca0f4424583ef0bee022c23b401180060e6c008846d000a02140884011800600140888011010b21dc5b4401180820014088839b00220744033401196de18845b6400d802203bc00180851896001408880170736010462b8c5f186200340e9861d0a7d02161cd80a30a9e02142de82c1114102160518011003200cc14a81dd09520204006804f01220afc0424091800610d463840858006028c00880190066077414982b10fda140c2548295009e0204006839b08da1e140488085078627543f1841b18fa136c2a140918006028c00880190066077428184a9052a013c040800d073611b43c285470efa02142d284db0749021600187ad0ffe2db40da84d307d900461cd80111896028c1588081001a0cb404a828f0526289c3f6809101fe02142368003097a215c25b8b5e810b02142bb833f04dd02460088c4b012a0a4c05182b1051e1fb4196808101222d8204ac011057e312a040c0a3008213744bb4011898a000c00b804f00223142033cf3d0dfa133a020c0030082312c028c01718b1010643180a28023000c0028111002e313c3588c56801b0044033800500323134015800d0eba3202006c01100ce001462683f900a200641bd802b001a0ac402082bf006600dc5a781470525019e00180a3189a005c1908c5a80a310dc008404180660ac402881e3139201040f64011802231d402788fa802323ec001809d07020e7c6348067000a313401580810ace1bbc04a81e30ffa0044648800d078a215c25484a309c2180408e8051038a088412282110412316a04ac09516d502062de8080813b0e6c0bd4067814631341cd8c9d18d202740338c5a813b000c0518c4d02220e0404e8c8110ee21fc5b5806b17a902762fa8360812b000c1e38c9b080e32241cd846d09790246001839b0c8e31940da84d3030d0216158840f0582246c45c831105260bc42b885768103123435f407d8006216a03ac2b9051901b6158889701ca174a030c1a9035608f4137404d80da34e2023c3e50109006e093812f13820b8403e4007856e022a001c0610062011c00389c3085e178c03b853b06c62a24001841911660dfc18e801b0c5e19b40bc8464800f01840188003007a001c07685e301f5001e040804700c200c4001803d000e08840488075009a0ab42e48707012a143c1208acc812b018404080070442241c399877d009a0ab429780e681230274023404d82d20182023c0030222011c47f804c808f011c086808180060442023c0610062000c01e804701f23502003c0070102047c04880070102047c2f183610129020600380030bc601343e28f35135a0acc46340478bd2357201ec7df0145001e2f1803c8007178c0238007000608bc10d4003800e1f7402680070bc6000c085809e8007000c00380810bc614ec20c82e706c605d40bc815f08c9027e05c85e7015e027c700804f154d02be05c80bb00c2178c05780bc817702e42f3800302e2335448b81031bb902e600181710bc602e465e810306c235f205cc0b9159a013c04ac095198d02e6003800300c2178c0578aa702e200ac08182bf0dea332c4bb82c709ae0eb465b8cc4800f001c0878005024901d60998d40800f0014003822f060e1012003c0051aba00142f48d408007001403a8077000604ac09180690abe030408180b88007002c2f180bb000606fc2d940038176077c0018215000e011c2f180e3024e05dc0c5826f03560c9439840e3817601a403b80070006011c03080310bc6050433c850f025e05dc1f140bb800e000c02381a70176038c0c54047824201dc03a813f03c2011a09fc12100ea000c4498077000a3cd4091413985c20b940d44121800a04840f082df05b204e479b87c5024504e608f812105b20b942e481e106da0d740028263026635041178b468267179c6b84121800a043c09082b1024b35042f3811f1ae104860878005008e0484091c903076e34ea090c005021e011c091812501720e044d884f30242003400c8224825732bc2f48ca8824b1c342f480ac82471c841b2830511b902e65598d3c808f1c841b6835d00c200c401582b709f20b3c0e581c50b5e0134130845102ea1c1c09f80b909f6011c18e410f8bc608bc01e410d80c2178c10e4039807235a2085c999045e2d1c0b7817f0216123c0f081a5054e1132085c22f0e5e2642084c42b09760e5a07dc0750e9e0c0401e82310ede08ac46f406180c203e62f1884681eb03d44cd84a481eb129425389a505e9018603080ed01e7001447040ed809a245c55388d50122013205ec0911536040c1d740918122027e08183888123178c1b08aa680c3018404f8091003e028c0fe8061013e)) (q (ReplayFast.packedGroup 6 0xee01d805480f3187c30e8d688083046c39584a4805f009c0514007809e007c11e80df0b7e00bc00382cf03c20102028c09718950136364852a808f1b0430180e8805b011c1bd87db005a3be41cd801f003201b2023cf350bd61f1416b8047110a26b430940478bd6011c00287dd014d011e18285890a7203d4359402d805a09442af8437018100b63e28f3505ae17ac18287db009a1af436189ad023e0aac00c8437008e02fc2198153011e19e401680190b820aec2bf404d8c26197c357404781d20e742a68930807f032c17c81bd04d100d6002861f04d235b2012c0ef06661f4c01e803f009a0a5426184a309a60ccc3e9804f004a239c02380350f95011e012804d053e0a8c34787d30986128c043800d09c2058201acd5d002e1172012c8e70986013c03386e309861294347804d0546154c3e484a3004a288c1494025807e130c2518a8b0d6e013414f8295094a147c199868f0fa60094125804f05d60a2c0a58b1f07a20e5c20d8035008e1fcc7448050806b1a343108101025200d46c740679aba005c6c2404d89861294251864b0c920a3c1ca850d07aa0b7432e81850d1100fe26184a50946138401f83e10a4e128201fc4c3094a13a42514025804a1f2434d83330079009642f8d7110be00140d6804f004a349400b804d0fa6133c5d5829503a23cf415680050bae3492012c8e7007e00942618905178500fe01f8025035a1f4c041806700f100fe01280050fa62e12012c03f03a2130c25184d3014a1e0c1d383c3072e106c47380a50f2e130c252851f009e009403380511b3902963e9803f0da62f0a018ceb50061027617586b7008d023e3da82728007000c04740178006005a012c0030049026e00184e68133000c05b4097800623f204ac0030ced024e0018996811b000c2f94089800627a2043c0030dc9021600188568103000c43f407f800621ba03dc00310ed0116001804480e7000c4c7405f8006034a02ec0031d19016e001871880ab000c3c240538006395a028c0030801011e00186a28063000c105402980060822011c0030419003e04c88e70bda10ac433807308fe03541948137008e0422005c003097900260b6800f00f600c41bd8009070202140148191000a002c0f9813912fa024c4ae805b012e026c2668b3505c6201c402882b101a20bc2a48507020e0202005c5b1005202240028381010a0dec005800f0062014402a80dd0262063438980bb004607dc0d583090c9e0c8c34284cd166a029440a881f101e20bc029832f04ce0c2c402405582ee01fc02e8029000a0e04042805100be312c2d8808900120dec1be837f001e0aec508869d0eee0bfc0d3805509f6026c2c584c9013a02a44108829070a20b203fc05100be287c15d8a1080bb00a40028381010a014402f8c4b06fa0dfc02e8a11068209941be837f00fd01760288009001e021c09e850b00b9021e50f8029000a0e040428c4b06fa002c1bf84fb0ada055c05a807f8152204c40180b31015017e078817d00fe284404a850f0eed008e014800f031a1c4c01181aa80a30144056808706fe0df402880ad14c2110c07880b10b6200a40448005070202141bd800f00f60914057805f00fe0d2419d8a1106960234234847d09022c041ab81f70dae088428f80b9017a03141e28d47046634da062cd53046634e205ecd5b046634fa05cc8251002209c40e880904ea15ac07540518b6200a40448005070202141be837f189602e412f80a900a235746ab86bb1ae102ee014800f031a233c38940b98052157c08b40b58b6200a40448381010a193c31a40af86fa002c1bf8347019203342be8723079e117a043c37d06fe021c13240ad81e21122054cd57088e357204ec25f06fa0dfc1328c4b06f6351c3228619102502561c0800906fa002c0688a110aea13ea048c0030b09008e191802280ff002400583410686033a014c02900fe0e04042837f016901fe1c0808500520df402c802900fe040c1c08085196901fe1c080850b62211c03f80910052312c223805187020df41bf826508a6204a014c003012204442d8884707020dec1be837f01e6005c028802918a6314462a8c4f18be11bc3b48c5c8053000c2d88847002e0df46c5802900060e042d88847002e3682014c0030b62211c1478029002e0272014c003055a005c1c0837d06fe16bc6c98d851b3a189401485471b2a0b0c6cd84d7022901460018017012216c4423837f012a01446cb8003002e0df42238d8a80a3000c0284095800616c44238017012203cc1c0837d06fe02546298c5118aa317c3128496812b000c04885b1108e005c5728295012a03cc088838106f60df41bf85af0152364c6bd8d851b3a050c312878f1b2a151c74e877d03320e944e581cf0786366c46585df02260bbc3c540a98006005c2d8884707020df404f8003002e03cc2d888470702368404ec6bb1b690256001801701e604442d888470702025404e80af03361cdc74483ff015a02a2057c003002e16c4423838106f60df46bc8d7d0d76360a056c003088e066c20e841f0e661cdc74e877d1d121e143cd83a508061b6c27e84990ac2193426c40a987020df404fc8d71b0d027600180f3070231543508c5e812b000c1c0837f1b261a846ce409180fe021e0058086811735246aa83c51ac101fe2d8884707020214620825d1882) (ReplayFast.packedGroup 6 0x2f7c001800b003a004600180210022004c01380231bd610844398ba7013600c46f840238022040c66b8023004e040c3ee8ce28047009c0098103018e218c66f40138006001402c8023002600c4014802510ca000c014818f10e6103420d89d50f9e144436483f48053000c6f9402585623be42af826f026a08dc23b40238006004431640218042189430f80230dea218c2584023800a00946b64021800600146aa80090045002e00a8027001600841348023800637d430d824c8043009c4398003004e002c00a82691bea1bd46fb805d1cb202ec01184371b7d002e0818003156e009c37a84b100160ac43428029199e336c66f8ce1099a29143378089105e2ddc01080da8053009c00a837b1179009e001800500b1002e0018015000a002c10a8d5480170014005896e8023009c0818011000a218c65640278006004400280288023000c0198df500ee05c46df85ed007600146aa8027002208e404c403b80063364019c00512de040c03b803b006600f46678011004e2ddc0448cda807b040c66f8077020600ec2568cce807700ac2354033800a25bc018c02b057e0b1a013c003004e047c02b402780060014013802990c63552013c62510c60014012c7d11ae1008e0018383000a355415f8cd900520262008c003098a008c001801100060162011c017013d004e001867c802321cc00f400d80063682005c015042900260018863003d000e05c80090e92000c00b80111a1e35740168d71004a02b41b7800d1a9635bc0e0862117ea002c009400d8e920dbc00180171aba00b46b880ad001a02343108d6e8023004400180170e9235740048025015a131443d8977054a2adc5a08291039e0bac013800d01861bbc011864517ea0d9c5c64027898a00240dd80aa802300240ed80090006005c6878221115600440fd82bb051e0a4c14a82eb0061004600487490006005c68782211aba009405684c5002209dc055800d01861bbc2cf864503822fd2008c01104860c6c27a401186b60e8a007c48912ed00261b78009005a000c00b80b9121d002600780030012005c05c8d4a801302e40048011003200cc0ee82cb0952000c00b829503aa35b4013801903ba12fc25d803305420cd42bf813708120be4298830c804f000c00b8d6f008a35aa008c0110006005c0168d710142343a008c01100131d240018017015a002421b80271aba0234367800c804f1a5c0514009801e000c00b8d4b001e1d2401d800d00120e04013803c807702b40468dcc801f02b403e800f0e9213bc0018017015a00b46b88d5d00160bf4475800d17ea004e0048b8c8023000c00b8bf4801f1d247098003002e02b40168081001e35c45f9800b05fa025c5c5400f8102003c61080a300121f7a007c02d001e166411f80d706b60d7c020875f0f75003e0568c2317ca21cc03f8b5a8007000c01680110026003c6b84013802600ec43980a28077004c01080b68023000c26280111a81003e310800f000602b405487491ab9004e009800f801e13146bf4013815a131400986270076002c5cc4013800600b426280131ae22e1c021862106de350a021c0ad098a000c007800b1a6d004e01e800f015a13144318d810076002c5cd400f815a13140078013016a012a007c191001e00f4009c003098a3502007c4170026070c00740118dea36ca007c025000602b40168071001a35c46b683511ab9000e007801100aa3a7400180a4807700b4262808e802300b42628043004a003c0568005098a012c3588d7e801f131401d8da9005a13140078011058623ca021cdb50c3a36c2008c00f098a00b403380ad005a0d1406c839509822b62007c2ad0122003c12280110efa01cc021804f00c616742c6871e80c702b4055883f09a6236a007c0ad000a1314025807b005a003c6da8b991b2e0bf4478800c807700ec0318005015a1314025807b098a01cc0048b9880e702b4262800d011a1d246cb406380c600b42628073011f0dbc4794073805a0a4c262816b00cf36d43108db280c700b42628063014d00ee262803b1b51018e279820e8077001405684c5144e0a3c016806700760aac170808f11e602342e4800c8077019c14982f9144e0a3c14a803b0e92018c0fc80ad0536211430b80bd00e60f0c1e883eb10920dda039c29b0e920e0c05685dd0bc216b431f863d0c0a129420d844100e610ec00640bd898a020460140678e9213146cb4063800a06b403384c51806001405684c5009610842d08b988077001405684c5009600b40318d7f173236d4663802503a200ec6d84063898a018c0128d7e80c70a4c17c8a2703f21d2400284c5051e00b4155836d05c2023c479806311e235fa031c0ad098a0034031808d1af5018e13d80fd07d2018a056c0ad002e013c05dc4c51b1502b605680b9816a00be051802f016f02cc49082bf0fbe05d45988a270e1102d6059802d0562160c431818b04de04d40d289c90f76010413e8f4e81670be477b40b1831609bc0d3406d9df201b2057c61b1ad902b60278d568053071c47c8245044200a2013c02712d502ae14d869308c21fdc055862a81531314005808d01022e1c006800917dd029e6d786211b59019e262804f1aba019c00b85a71a2d029600282ec812f0024006403b8c3a00ea047c5b5056a1a04450407380e623242384087800a3572041c5ad0209))) (q (q (ReplayFast.packedGroup 4 0x6410a802b057e0024003800f003610cc21c801d082206c200ec00300560afc00f801910d23c34265830f05d1006e001801f0032085401589d50f9e020c026400f8006006402385fb0c0617fc58d87ce8013000c00f801906f61f0c00483250fe201b42ad83f08013000c00f8019130e00ac15f801b0f86012401b812d0af200b41f88439086604dc285830e80030444007801d000201d400e80010562062c07081a4800300241588001005a068c0d082a1016604d415f8b39038a16b413e879c803b007403a8060803b0ac415080b30161003e007811100060192007c111001e000c0028015805a00e2007c111001e000c0028d62801f04440078087002a18940358739000a040c1c6805b083601dc0e48b730bda02241e384151966081400540158006189402987ef02220014254899f09260a94166809d0521003e0018005001e13c40818bdb002a0074134899e803b040c00284f10a42189403587a30e720c5c5ed849d071a1f341d0800a801f000c002800f166a35b4658801d09c62fc43e6800b00fe02145c48ad50115003e00e8003000a2adc5f88421054a0a4443d8b89057a003c01f809b1ac1007600180050c3a18846b688791acd004e00b800d898a2354006401192d2000c6b1400b8176005c001800b003e0162005c0110016) (ReplayFast.packedGroup 3 0x5400080090221005600086670221003e088800f0016000400c866d0002063c0008007001e002c00c80051ada00544ea87cf12860f0c254801b000600140038d67002e358200dc7cf095227541e1800b0032250c00280071ada040c6598cb9002f01141e9805e802b000c000841b000e00140438015000610346b1400f802e00040888005000e0dec00c87b11896006c0078086803700640494017801a000c00080070036005c1a786231a21006e003800500de000c00380051ace063c057400f8006064c20540078006007c0c780068013006420540078006007c00c800706f62d12003c0690006007c4398003003e)) (q (ReplayFast.packedGroup 1 0x64002800f06f600d40b987b100a2002a001c111000200641bd87b1098a00340018111000a0004003800f031e046416184531ada0c1403c80948013) (ReplayFast.packedGroup 0 0x13002200bc0c88003022200040038009010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27809 : (runProg 6 (evenMask 217) (s27809,get4 s27809 0) p27809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h74 h75 h77 h89 h114 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27809 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,Z5990,Z1041,Z1041⟩,⟨(R (R Z1896 u5 5) u33 33),Z6976,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 Z2776 118),(R (R Z7793 u55 55) u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z263,Z4859,Z263,Z263⟩,⟨(R u96 Z1241 96),(R Z6208 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z7149,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3087⟩,⟨⟨Z405,Z5277,Z405,Z405⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6548,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u48 Z2254 48),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5624,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6763 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),Z7649,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4560,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R Z6034 u74 74),Z1095,Z1095⟩,⟨Z1931,(R (R Z7023 u55 55) u119 119),Z1931,Z1931⟩,⟨(R u49 Z2904 49),(R (R Z7819 u55 55) u119 119),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z292,Z4938,Z292,Z292⟩,⟨(R u89 Z1338 89),Z6372,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2130 u121 121),(R Z7202 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3121⟩,⟨⟨(R u75 Z556 75),Z5375,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1556 96),Z6602,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R (R Z7535 u55 55) u119 119),Z2312,Z2312⟩,Z3454⟩,⟨⟨Z923,Z5765,Z923,Z923⟩,⟨Z1770,Z6841,Z1770,Z1770⟩,⟨(R u112 Z2483 112),(R (R Z7669 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3703⟩⟩,⟨⟨⟨Z173,Z4751,Z173,Z173⟩,⟨(R u118 Z1141 118),(R (R Z6088 u55 55) u119 119),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1972,(R Z7051 u74 74),Z1972,Z1972⟩,⟨Z2991,(R (R Z7851 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z329,Z5058,Z329,Z329⟩,⟨(R u89 Z1401 89),Z6422,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2168,(R Z7230 u74 74),Z2168,Z2168⟩,(R u118 Z3192 118)⟩,⟨⟨(R Z617 u74 74),Z5416,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1603 96),(R (R Z6660 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),(R (R Z7574 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3505⟩,⟨⟨Z972,Z5788,Z972,Z972⟩,⟨Z1817,Z6873,Z1817,Z1817⟩,⟨(R Z2626 u119 119),Z7735,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3774⟩⟩,⟨⟨⟨Z191,Z4794,Z191,Z191⟩,⟨(R Z1198 u119 119),Z6148,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2026 u119 119),Z7128,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3044⟩,⟨⟨Z357,Z5150,Z357,Z357⟩,⟨(R u96 Z1451 96),Z6470,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2219 75),(R Z7263 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z697,Z5543,Z697,Z697⟩,⟨(R u96 Z1646 96),Z6738,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z7612,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3579⟩,⟨⟨Z1017,Z5869,Z1017,Z1017⟩,⟨Z1856,(R Z6909 u74 74),Z1856,Z1856⟩,⟨(R Z2680 u114 114),(R (R Z7763 u55 55) u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5998,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1905,Z7002,Z1905,Z1905⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7797,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z276,Z4868,Z276,Z276⟩,⟨(R u96 Z1247 96),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z7155,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3103⟩,⟨⟨(R u9 Z463 9),Z5312,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1519,Z6564,Z1519,Z1519⟩,⟨(R u112 Z2269 112),(R Z7292 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5679,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6811,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2471 48),Z7654,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4592,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,Z6050,Z1122,Z1122⟩,⟨Z1955,(R (R Z7033 u55 55) u119 119),Z1955,Z1955⟩,⟨Z2947,(R (R Z7827 u55 55) u119 119),Z2947,Z2947⟩⟩,⟨⟨Z296,Z4969,Z296,Z296⟩,⟨Z1351,(R (R Z6386 u55 55) u119 119),Z1351,Z1351⟩,⟨Z2136,(R Z7215 u74 74),Z2136,Z2136⟩,Z3146⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5379,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1560 96),(R (R Z6614 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2330 77),Z7543,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3462⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5774,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6852 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2499 49),(R (R Z7674 u55 55) u119 119),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3721⟩⟩,⟨⟨⟨Z179,Z4760,Z179,Z179⟩,⟨Z1160,(R Z6102 u74 74),Z1160,Z1160⟩,⟨Z1995,Z7100,Z1995,Z1995⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z335,Z5074,Z335,Z335⟩,⟨(R u75 Z1406 75),Z6440,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2184 u74 74),(R Z7235 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3250⟩,⟨⟨(R u77 Z659 77),Z5425,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1607 96),(R (R Z6696 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),Z7590,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3515⟩,⟨⟨(R Z985 u81 81),Z5815,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1828,Z6883,Z1828,Z1828⟩,⟨Z2647,Z7740,Z2647,Z2647⟩,Z3823⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4807,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u32 Z1209 32),Z6162,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,Z7134,Z2030,Z2030⟩,(R Z3049 u121 121)⟩,⟨⟨Z375,Z5193,Z375,Z375⟩,⟨(R u96 Z1458 96),(R (R Z6480 u55 55) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,(R (R (R Z7268 u55 55) u74 74) u119 119),Z2226,Z2226⟩,Z3320⟩,⟨⟨(R Z723 u74 74),Z5559,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),(R (R Z6744 u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z7617,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3617⟩,⟨⟨Z1023,(R Z5887 u74 74),Z1023,Z1023⟩,⟨Z1860,(R Z6914 u74 74),Z1860,Z1860⟩,⟨(R u49 Z2700 49),Z7768,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1071,Z6008,Z1071,Z1071⟩,⟨Z1918,Z7008,Z1918,Z1918⟩,⟨(R Z2865 u55 55),Z7802,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z283,Z4880,Z283,Z283⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6230 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,Z7160,Z2083,Z2083⟩,Z3107⟩,⟨⟨Z472,Z5330,Z472,Z472⟩,⟨(R u32 Z1532 32),Z6578,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),Z7499,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3403⟩,⟨⟨Z883,Z5701,Z883,Z883⟩,⟨Z1749,Z6820,Z1749,Z1749⟩,⟨(R u112 Z2475 112),Z7659,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4720,Z141,Z141⟩,⟨(R u118 Z1130 118),Z6064,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1960 118),(R Z7041 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2962,Z7831,Z2962,Z2962⟩⟩,⟨⟨Z300,Z5013,Z300,Z300⟩,⟨(R u89 Z1388 89),Z6398,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2146,(R Z7220 u74 74),Z2146,Z2146⟩,(R Z3154 u121 121)⟩,⟨⟨Z565,Z5393,Z565,Z565⟩,⟨(R u32 Z1575 32),Z6628,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2334 77),(R (R Z7562 u55 55) u119 119),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3488⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5778,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1799,(R (R Z6859 u55 55) u119 119),Z1799,Z1799⟩,⟨(R u113 Z2516 113),(R (R Z7682 u55 55) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩⟩,⟨⟨⟨Z183,Z4770,Z183,Z183⟩,⟨Z1180,Z6122,Z1180,Z1180⟩,⟨Z2007,Z7109,Z2007,Z2007⟩,Z3006⟩,⟨⟨Z348,Z5105,Z348,Z348⟩,⟨(R u32 Z1430 32),Z6456,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2188 u74 74),(R Z7249 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3260⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5487,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1629 32),Z6712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z7596,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524⟩,⟨⟨Z992,Z5836,Z992,Z992⟩,⟨Z1844,Z6895,Z1844,Z1844⟩,⟨Z2660,Z7746,Z2660,Z2660⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1218 32),(R Z6184 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z7139,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3073⟩,⟨⟨Z380,Z5225,Z380,Z380⟩,⟨(R u89 Z1499 89),Z6492,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u75 Z2230 75),(R Z7272 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3331⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5563,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1654 96),(R Z6750 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R (R Z7629 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3632⟩,⟨⟨Z1028,Z5956,Z1028,Z1028⟩,⟨Z1867,Z6964,Z1867,Z1867⟩,⟨(R u113 Z2724 113),Z7776,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4412,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1090 u81 81),Z6020,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1923,(R (R Z7018 u55 55) u119 119),Z1923,Z1923⟩,⟨(R Z2891 u119 119),(R (R Z7814 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z288,Z4911,Z288,Z288⟩,⟨(R Z1329 u25 25),Z6362,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u9 Z2099 9),(R (R Z7169 u55 55) u119 119),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3112⟩,⟨⟨(R u75 Z545 75),Z5337,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1546 96),Z6592,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R (R Z7508 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3437⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5715,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u114 114),(R (R Z6825 u55 55) u119 119),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2479 112),Z7664,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3672⟩⟩,⟨⟨⟨Z161,Z4737,Z161,Z161⟩,⟨(R u118 Z1137 118),Z6074,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1967 118),(R Z7046 u74 74),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2971 u50 50),Z7841,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z320,Z5028,Z320,Z320⟩,⟨(R u89 Z1397 89),Z6410,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2159,(R Z7225 u74 74),Z2159,Z2159⟩,Z3181⟩,⟨⟨(R Z590 u11 11),Z5409,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1599 96),(R (R Z6640 u55 55) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2340 77),Z7569,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3496⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5784,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1812,(R (R Z6865 u55 55) u119 119),Z1812,Z1812⟩,⟨(R u113 Z2605 113),Z7686,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3767⟩⟩,⟨⟨⟨Z187,Z4784,Z187,Z187⟩,⟨Z1191,Z6141,Z1191,Z1191⟩,⟨Z2018,(R (R Z7114 u55 55) u119 119),Z2018,Z2018⟩,Z3031⟩,⟨⟨Z352,Z5117,Z352,Z352⟩,⟨(R u96 Z1444 96),Z6464,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2212 u11 11),(R Z7258 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z692 u13 13),Z5513,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u32 Z1642 32),Z6724,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z7605,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3533⟩,⟨⟨Z1010,Z5857,Z1010,Z1010⟩,⟨Z1848,Z6900,Z1848,Z1848⟩,⟨(R Z2675 u114 114),Z7751,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1232 96),(R Z6196 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z7144,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3078⟩,⟨⟨Z400,Z5269,Z400,Z400⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6540,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u75 Z2235 75),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3339⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z5583,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u96 Z1658 96),(R Z6756 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z7643,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3641⟩,⟨⟨Z1034,Z5974,Z1034,Z1034⟩,⟨Z1871,Z6970,Z1871,Z1871⟩,⟨(R u118 Z2768 118),Z7781,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4020,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5992,Z1042,Z1042⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6978 u55 55) u119 119),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2780 118),Z7794,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z267,Z4860,Z267,Z267⟩,⟨(R u96 Z1242 96),(R Z6210 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z7150,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3092⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5289,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1510 89),(R (R Z6554 u55 55) u119 119),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2255 48),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3378⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5649,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R (R Z6802 u55 55) u119 119),Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z7651,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R Z6036 u74 74),Z1101,Z1101⟩,⟨(R Z1950 u54 54),Z7024,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2907 49),Z7820,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z293,Z4942,Z293,Z293⟩,⟨(R u89 Z1340 89),Z6374,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7207 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3130⟩,⟨⟨(R u75 Z557 75),Z5376,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1557 96),Z6604,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,Z7537,Z2326,Z2326⟩,Z3455⟩,⟨⟨Z926,Z5767,Z926,Z926⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6844 u55 55) u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2484 112),Z7670,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3704⟩⟩,⟨⟨⟨Z174,Z4752,Z174,Z174⟩,⟨Z1142,Z6090,Z1142,Z1142⟩,⟨Z1977,(R Z7052 u74 74),Z1977,Z1977⟩,⟨(R (R Z2993 u114 114) u121 121),Z7852,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z330,Z5063,Z330,Z330⟩,⟨(R u89 (R u75 Z1402 75) 89),Z6426,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2170,(R Z7231 u74 74),Z2170,Z2170⟩,(R u118 Z3193 118)⟩,⟨⟨(R u77 Z647 77),Z5417,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1604 96),Z6664,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z7576,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3506⟩,⟨⟨Z980,Z5795,Z980,Z980⟩,⟨Z1818,(R (R Z6880 u55 55) u119 119),Z1818,Z1818⟩,⟨Z2628,(R (R Z7737 u55 55) u119 119),Z2628,Z2628⟩,Z3793⟩⟩,⟨⟨⟨Z192,Z4799,Z192,Z192⟩,⟨(R Z1199 u119 119),(R (R Z6154 u55 55) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2027 u119 119),Z7130,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3046 u121 121)⟩,⟨⟨Z359,Z5164,Z359,Z359⟩,⟨(R u96 Z1452 96),Z6472,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R Z7264 u74 74),Z2223,Z2223⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 Z705 77),Z5547,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1647 96),Z6739,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R (R Z7614 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3613⟩,⟨⟨Z1018,Z5870,Z1018,Z1018⟩,⟨Z1857,(R Z6910 u74 74),Z1857,Z1857⟩,⟨Z2681,(R (R Z7765 u55 55) u119 119),Z2681,Z2681⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4224,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z6000,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1906,(R (R Z7005 u55 55) u119 119),Z1906,Z1906⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7799 u55 55) u119 119),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z277,Z4870,Z277,Z277⟩,⟨(R u89 Z1281 89),(R Z6224 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2073 112),Z7156,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3104⟩,⟨⟨(R u9 Z465 9),Z5313,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1523 32),Z6568,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),Z7493,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5686,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6812,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7656 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3660⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4596,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u118 Z1125 118),Z6052,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1956 118),Z7034,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2956,(R (R Z7828 u55 55) u119 119),Z2956,Z2956⟩⟩,⟨⟨Z297,Z4971,Z297,Z297⟩,⟨(R Z1359 u74 74),(R (R Z6388 u55 55) u119 119),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2138,(R Z7217 u74 74),Z2138,Z2138⟩,Z3147⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5380,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1561 96),(R (R Z6616 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2331 77),(R (R Z7548 u55 55) u119 119),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3463⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5775,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1796,Z6855,Z1796,Z1796⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7675,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3756⟩⟩,⟨⟨⟨Z180,Z4762,Z180,Z180⟩,⟨Z1165,(R Z6104 u74 74),Z1165,Z1165⟩,⟨(R Z2001 u55 55),(R (R Z7103 u55 55) u119 119),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z342,Z5078,Z342,Z342⟩,⟨(R u32 Z1420 32),Z6442,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2185 u74 74),(R Z7236 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3253⟩,⟨⟨(R u77 Z660 77),Z5453,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1608 96),(R (R Z6700 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R (R Z7593 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3517⟩,⟨⟨(R Z986 u81 81),Z5816,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1832,(R Z6884 u74 74),Z1832,Z1832⟩,⟨Z2648,Z7741,Z2648,Z2648⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4814,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1210 32),(R Z6178 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z7135,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3051 u121 121)⟩,⟨⟨Z377,Z5198,Z377,Z377⟩,⟨Z1466,Z6484,Z1466,Z1466⟩,⟨Z2227,(R Z7269 u74 74),Z2227,Z2227⟩,Z3322⟩,⟨⟨Z724,Z5560,Z724,Z724⟩,⟨(R u96 Z1651 96),Z6745,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R (R Z7619 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3618⟩,⟨⟨Z1024,Z5907,Z1024,Z1024⟩,⟨Z1863,(R Z6916 u74 74),Z1863,Z1863⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7769,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4392,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z6014 u55 55) u119 119),Z1076,Z1076⟩,⟨Z1919,Z7009,Z1919,Z1919⟩,⟨(R Z2866 u54 54),(R (R Z7804 u55 55) u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z284,Z4882,Z284,Z284⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6350,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2090 9),Z7161,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3108⟩,⟨⟨Z475,Z5332,Z475,Z475⟩,⟨(R u32 Z1533 32),Z6580,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),Z7500,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3433⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5704,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1753,Z6821,Z1753,Z1753⟩,⟨(R u112 Z2476 112),Z7660,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3666⟩⟩,⟨⟨⟨Z158,Z4732,Z158,Z158⟩,⟨(R u118 Z1131 118),Z6066,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1962 118),(R Z7043 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2965,Z7832,Z2965,Z2965⟩⟩,⟨⟨Z308,Z5014,Z308,Z308⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6400,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2151,(R Z7221 u74 74),Z2151,Z2151⟩,(R Z3156 u121 121)⟩,⟨⟨Z579,Z5394,Z579,Z579⟩,⟨(R u32 Z1578 32),Z6630,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2337 77),(R (R Z7563 u55 55) u119 119),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3489⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5780,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1801,Z6861,Z1801,Z1801⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R Z7683 u55 55) u119 119),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,Z3763⟩⟩,⟨⟨⟨Z184,Z4774,Z184,Z184⟩,⟨Z1185,Z6130,Z1185,Z1185⟩,⟨Z2010,Z7110,Z2010,Z2010⟩,Z3009⟩,⟨⟨Z349,Z5106,Z349,Z349⟩,⟨(R u32 Z1431 32),Z6458,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,(R (R (R Z7253 u55 55) u74 74) u119 119),Z2189,Z2189⟩,(R Z3261 u119 119)⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5505,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1632 32),Z6713,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),Z7597,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3525⟩,⟨⟨Z993,Z5837,Z993,Z993⟩,⟨Z1845,(R (R Z6897 u55 55) u119 119),Z1845,Z1845⟩,⟨Z2661,Z7747,Z2661,Z2661⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4818,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),(R Z6186 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R (R Z7141 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3074⟩,⟨⟨Z383,Z5229,Z383,Z383⟩,⟨(R u77 Z1500 77),Z6534,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u75 Z2231 75),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3333⟩,⟨⟨(R Z749 u11 11),Z5564,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1655 96),(R Z6751 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z7630,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3633⟩,⟨⟨Z1029,Z5958,Z1029,Z1029⟩,⟨Z1868,Z6965,Z1868,Z1868⟩,⟨(R u113 Z2725 113),(R (R Z7778 u55 55) u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4512,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1091 u81 81),Z6026,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,Z7019,Z1924,Z1924⟩,⟨(R u49 Z2895 49),Z7815,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z289,Z4927,Z289,Z289⟩,⟨(R Z1330 u25 25),Z6364,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2102 9),Z7170,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3115⟩,⟨⟨(R u75 Z547 75),Z5342,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1547 96),Z6596,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z7509,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3439⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5716,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u114 114),Z6826,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2480 112),Z7665,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4741,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1138,Z6076,Z1138,Z1138⟩,⟨Z1968,(R Z7047 u74 74),Z1968,Z1968⟩,⟨Z2984,Z7842,Z2984,Z2984⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5030,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6412,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2164,(R Z7226 u74 74),Z2164,Z2164⟩,(R Z3184 u54 54)⟩,⟨⟨Z591,Z5413,Z591,Z591⟩,⟨(R u96 Z1600 96),Z6648,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2341 77),Z7570,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3498⟩,⟨⟨Z967,Z5785,Z967,Z967⟩,⟨Z1813,Z6866,Z1813,Z1813⟩,⟨(R u113 Z2615 113),Z7687,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3769⟩⟩,⟨⟨⟨Z188,Z4785,Z188,Z188⟩,⟨Z1195,Z6142,Z1195,Z1195⟩,⟨Z2021,Z7115,Z2021,Z2021⟩,Z3032⟩,⟨⟨Z353,Z5137,Z353,Z353⟩,⟨(R u96 Z1445 96),Z6466,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u11 11),(R Z7259 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z693 u13 13),Z5524,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1643 96),Z6725,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z7606,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564⟩,⟨⟨Z1014,Z5859,Z1014,Z1014⟩,⟨Z1851,(R Z6904 u74 74),Z1851,Z1851⟩,⟨(R Z2676 u114 114),Z7752,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3852⟩⟩,⟨⟨⟨Z247,Z4828,Z247,Z247⟩,⟨(R u96 Z1235 96),(R Z6200 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z7145,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3080⟩,⟨⟨Z401,Z5270,Z401,Z401⟩,⟨(R u89 Z1505 89),Z6542,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2236,(R Z7280 u74 74),Z2236,Z2236⟩,Z3351⟩,⟨⟨(R u77 Z765 77),Z5586,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6757 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),Z7644,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3642⟩,⟨⟨Z1036,Z5978,Z1036,Z1036⟩,⟨(R Z1892 u33 33),Z6972,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u118 Z2769 118),(R (R Z7783 u55 55) u119 119),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5994,Z1044,Z1044⟩,⟨Z1899,(R (R Z6997 u55 55) u119 119),Z1899,Z1899⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7795,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4861,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),(R Z6212 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z7152,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3100⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),Z5291,(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25)⟩,⟨(R u89 (R u77 Z1511 77) 89),(R (R Z6556 u55 55) u119 119),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u48 Z2259 48),(R Z7290 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5652,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z6805,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z7652,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3652⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4576,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1116,Z6046,Z1116,Z1116⟩,⟨Z1951,(R (R Z7031 u55 55) u119 119),Z1951,Z1951⟩,⟨(R u49 Z2910 49),Z7821,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z294,Z4952,Z294,Z294⟩,⟨(R u89 Z1342 89),Z6378,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7209 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3131⟩,⟨⟨(R u75 Z558 75),Z5377,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1558 96),Z6606,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,Z7538,Z2327,Z2327⟩,Z3456⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5771,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6847,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7671,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3710⟩⟩,⟨⟨⟨Z177,Z4754,Z177,Z177⟩,⟨Z1148,Z6092,Z1148,Z1148⟩,⟨Z1988,Z7088,Z1988,Z1988⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z332,Z5065,Z332,Z332⟩,⟨(R u75 Z1403 75),(R (R Z6434 u55 55) u119 119),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2176,(R Z7232 u74 74),Z2176,Z2176⟩,Z3207⟩,⟨⟨(R u77 Z654 77),Z5422,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1605 96),Z6672,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z7577,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3510⟩,⟨⟨(R Z983 u81 81),Z5801,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1821,Z6881,Z1821,Z1821⟩,⟨Z2645,Z7738,Z2645,Z2645⟩,Z3794⟩⟩,⟨⟨⟨Z193,Z4803,Z193,Z193⟩,⟨(R Z1200 u119 119),(R (R Z6156 u55 55) u119 119),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2028 u119 119),Z7131,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3047 u121 121)⟩,⟨⟨Z360,Z5189,Z360,Z360⟩,⟨(R u96 Z1456 96),(R (R Z6477 u55 55) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2224 75),(R Z7265 u74 74),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 Z706 77),Z5548,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1648 96),Z6741,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z7615,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3615⟩,⟨⟨Z1019,Z5871,Z1019,Z1019⟩,⟨Z1858,(R Z6911 u74 74),Z1858,Z1858⟩,⟨(R u49 Z2698 49),Z7766,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4288,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R Z1068 u5 5) u17 17),Z6002,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1911,Z7006,Z1911,Z1911⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7800,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z281,Z4875,Z281,Z281⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6226 u74 74),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2074 112),Z7157,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3105⟩,⟨⟨(R u9 Z469 9),Z5318,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1530 32),Z6570,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),Z7494,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5692,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6814 u55 55) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7657,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3661⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4624,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1127,Z6054,Z1127,Z1127⟩,⟨Z1957,Z7035,Z1957,Z1957⟩,⟨Z2958,(R (R Z7829 u55 55) u119 119),Z2958,Z2958⟩⟩,⟨⟨Z298,Z4981,Z298,Z298⟩,⟨Z1360,Z6392,Z1360,Z1360⟩,⟨Z2144,(R Z7218 u74 74),Z2144,Z2144⟩,(R Z3152 u121 121)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5381,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1573 32),Z6620,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,(R (R Z7553 u55 55) u119 119),Z2332,Z2332⟩,Z3464⟩,⟨⟨Z936,Z5776,Z936,Z936⟩,⟨Z1797,Z6856,Z1797,Z1797⟩,⟨(R u113 Z2511 113),Z7676,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩⟩,⟨⟨⟨Z181,Z4768,Z181,Z181⟩,⟨Z1175,Z6114,Z1175,Z1175⟩,⟨(R Z2002 u55 55),Z7104,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2999⟩,⟨⟨Z346,Z5088,Z346,Z346⟩,⟨(R u32 Z1425 32),Z6448,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2186 u74 74),(R Z7237 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u77 Z664 77),Z5464,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1627 32),Z6704,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),Z7594,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3519⟩,⟨⟨(R Z988 u81 81),Z5832,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,Z6892,Z1834,Z1834⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7744 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4815,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),(R Z6180 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z7136,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3052⟩,⟨⟨Z378,Z5208,Z378,Z378⟩,⟨(R u89 Z1497 89),Z6486,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u75 Z2228 75),(R Z7270 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3326⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z5561,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u96 Z1652 96),Z6746,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R (R Z7627 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3619⟩,⟨⟨Z1025,Z5930,Z1025,Z1025⟩,⟨Z1865,(R (R Z6955 u55 55) u119 119),Z1865,Z1865⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7772 u55 55) u119 119),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4396,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1083,(R (R Z6016 u55 55) u119 119),Z1083,Z1083⟩,⟨Z1920,(R (R Z7012 u55 55) u119 119),Z1920,Z1920⟩,⟨(R u118 Z2878 118),(R (R Z7812 u55 55) u119 119),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z285,Z4900,Z285,Z285⟩,⟨Z1307,Z6354,Z1307,Z1307⟩,⟨(R u9 Z2093 9),(R (R Z7167 u55 55) u119 119),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3109⟩,⟨⟨Z478,Z5333,Z478,Z478⟩,⟨(R u32 Z1534 32),(R (R Z6586 u55 55) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),Z7503,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3434⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5706,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1756,Z6822,Z1756,Z1756⟩,⟨(R u112 Z2477 112),Z7661,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩⟩,⟨⟨⟨Z159,Z4735,Z159,Z159⟩,⟨Z1133,Z6070,Z1133,Z1133⟩,⟨Z1963,(R Z7044 u74 74),Z1963,Z1963⟩,⟨(R Z2968 u50 50),(R (R Z7838 u55 55) u119 119),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z309,Z5019,Z309,Z309⟩,⟨(R u89 Z1390 89),Z6402,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2153,(R (R (R Z7223 u55 55) u74 74) u119 119),Z2153,Z2153⟩,(R Z3157 u121 121)⟩,⟨⟨Z585,Z5404,Z585,Z585⟩,⟨(R u32 Z1580 32),Z6632,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,Z7565,Z2338,Z2338⟩,Z3491⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5781,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z6862,Z1808,Z1808⟩,⟨(R u113 Z2603 113),(R (R Z7684 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3764⟩⟩,⟨⟨⟨Z185,Z4775,Z185,Z185⟩,⟨Z1186,Z6134,Z1186,Z1186⟩,⟨Z2014,Z7111,Z2014,Z2014⟩,(R Z3023 u51 51)⟩,⟨⟨Z350,Z5107,Z350,Z350⟩,⟨(R u32 Z1432 32),Z6460,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2201,(R Z7256 u74 74),Z2201,Z2201⟩,(R Z3262 u119 119)⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5508,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1633 32),Z6719,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z7598,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3528⟩,⟨⟨Z999,Z5849,Z999,Z999⟩,⟨Z1846,Z6898,Z1846,Z1846⟩,⟨Z2663,Z7748,Z2663,Z2663⟩,Z3832⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4819,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u32 Z1221 32),(R Z6188 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z7142,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3075⟩,⟨⟨Z386,Z5237,Z386,Z386⟩,⟨(R u77 Z1502 77),Z6536,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2232,(R Z7275 u74 74),Z2232,Z2232⟩,Z3335⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z5565,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u96 Z1656 96),(R Z6752 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z7631,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3635⟩,⟨⟨Z1030,(R Z5962 u74 74),Z1030,Z1030⟩,⟨Z1869,(R (R Z6967 u55 55) u119 119),Z1869,Z1869⟩,⟨(R u113 Z2726 113),Z7779,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4516,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1093 u81 81),Z6030,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1925,Z7020,Z1925,Z1925⟩,⟨(R u49 Z2898 49),Z7816,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z290,Z4931,Z290,Z290⟩,⟨(R u89 Z1335 89),Z6366,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2104 u33 33),Z7171,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3117⟩,⟨⟨(R u75 Z548 75),Z5362,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1548 96),Z6598,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2292,Z7522,Z2292,Z2292⟩,Z3451⟩,⟨⟨Z920,Z5749,Z920,Z920⟩,⟨(R Z1763 u114 114),Z6828,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2481 112),Z7666,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4743,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u118 Z1139 118),Z6080,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1969 118),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2985,(R (R Z7849 u55 55) u119 119),Z2985,Z2985⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5053,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1399 89),Z6414,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2165,(R Z7228 u74 74),Z2165,Z2165⟩,(R u118 Z3189 118)⟩,⟨⟨(R u75 Z600 75),Z5414,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1601 96),Z6652,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,Z7571,Z2342,Z2342⟩,Z3500⟩,⟨⟨Z968,Z5786,Z968,Z968⟩,⟨Z1814,Z6867,Z1814,Z1814⟩,⟨(R u113 Z2616 113),Z7733,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3771⟩⟩,⟨⟨⟨Z189,Z4789,Z189,Z189⟩,⟨(R Z1196 u119 119),Z6143,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z2024 u119 119),Z7116,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3035⟩,⟨⟨Z354,Z5142,Z354,Z354⟩,⟨(R u96 Z1446 96),Z6467,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R (R (R Z7261 u55 55) u74 74) u119 119),Z2217,Z2217⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z694 u13 13),Z5531,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1644 96),(R (R Z6727 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),(R (R Z7608 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3568⟩,⟨⟨Z1015,Z5862,Z1015,Z1015⟩,⟨Z1852,(R Z6905 u74 74),Z1852,Z1852⟩,⟨(R Z2677 u114 114),Z7753,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3854⟩⟩,⟨⟨⟨Z261,Z4848,Z261,Z261⟩,⟨(R u96 Z1236 96),(R Z6202 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z7146,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3081⟩,⟨⟨Z403,Z5274,Z403,Z403⟩,⟨(R u77 Z1506 77),Z6544,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2247 48),(R Z7282 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3352⟩,⟨⟨(R u75 Z767 75),Z5597,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6758 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),Z7645,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3644⟩,⟨⟨Z1037,Z5982,Z1037,Z1037⟩,⟨(R (R Z1893 u5 5) u33 33),Z6973,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 Z2770 118),(R (R Z7791 u55 55) u119 119),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1064 u17 17),Z5996,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1901,Z7001,Z1901,Z1901⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7796,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4867,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),(R (R Z7154 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3101⟩,⟨⟨(R u9 Z460 9),Z5309,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u77 Z1512 77),Z6560,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2261 48),(R Z7291 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5671,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6806,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z7653,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4588,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u54 54),Z6048,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1953 118),(R (R Z7032 u55 55) u119 119),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2946,Z7822,Z2946,Z2946⟩⟩,⟨⟨Z295,Z4960,Z295,Z295⟩,⟨Z1348,Z6380,Z1348,Z1348⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R (R Z7211 u55 55) u74 74) u119 119),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3141⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5378,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1559 96),Z6608,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2328 77),(R (R Z7542 u55 55) u119 119),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3460⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5773,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6849,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z7672,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3719⟩⟩,⟨⟨⟨Z178,Z4758,Z178,Z178⟩,⟨Z1159,Z6100,Z1159,Z1159⟩,⟨Z1990,(R (R Z7091 u55 55) u119 119),Z1990,Z1990⟩,(R Z2995 u121 121)⟩,⟨⟨Z333,Z5073,Z333,Z333⟩,⟨Z1404,(R (R Z6436 u55 55) u119 119),Z1404,Z1404⟩,⟨Z2179,(R (R (R Z7234 u55 55) u74 74) u119 119),Z2179,Z2179⟩,Z3249⟩,⟨⟨(R u77 Z658 77),Z5424,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1606 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),Z7589,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3512⟩,⟨⟨(R Z984 u81 81),Z5813,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1822,Z6882,Z1822,Z1822⟩,⟨Z2646,Z7739,Z2646,Z2646⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4805,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1203 32),Z6160,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2029 u119 119),(R (R Z7133 u55 55) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R Z3048 u121 121)⟩,⟨⟨Z374,Z5192,Z374,Z374⟩,⟨(R u96 Z1457 96),(R (R Z6478 u55 55) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2225 75),(R Z7266 u74 74),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3318⟩,⟨⟨(R u77 Z707 77),Z5558,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1649 96),Z6742,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z7616,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3616⟩,⟨⟨Z1021,Z5872,Z1021,Z1021⟩,⟨Z1859,(R (R (R Z6913 u55 55) u74 74) u119 119),Z1859,Z1859⟩,⟨(R u49 Z2699 49),Z7767,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4344,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z6006,Z1070,Z1070⟩,⟨Z1912,Z7007,Z1912,Z1912⟩,⟨(R (R Z2864 u54 54) u55 55),Z7801,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z282,Z4877,Z282,Z282⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6228 u74 74),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),(R (R Z7159 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3106⟩,⟨⟨Z471,Z5322,Z471,Z471⟩,⟨(R u32 Z1531 32),Z6572,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5697,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6817,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7658,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4664,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1128 118),Z6062,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1958 118),Z7036,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2959,Z7830,Z2959,Z2959⟩⟩,⟨⟨Z299,Z5001,Z299,Z299⟩,⟨(R (R Z1383 u11 11) u25 25),Z6396,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2145,(R Z7219 u74 74),Z2145,Z2145⟩,(R Z3153 u121 121)⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5389,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1574 32),Z6624,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,(R (R Z7561 u55 55) u119 119),Z2333,Z2333⟩,Z3465⟩,⟨⟨Z941,Z5777,Z941,Z941⟩,⟨Z1798,Z6857,Z1798,Z1798⟩,⟨(R u113 Z2513 113),Z7677,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3760⟩⟩,⟨⟨⟨Z182,Z4769,Z182,Z182⟩,⟨Z1177,Z6118,Z1177,Z1177⟩,⟨Z2004,Z7108,Z2004,Z2004⟩,Z3005⟩,⟨⟨Z347,Z5092,Z347,Z347⟩,⟨(R u32 Z1426 32),Z6454,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2187 u74 74),(R Z7248 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5486,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1628 32),Z6708,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),Z7595,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3521⟩,⟨⟨Z989,Z5834,Z989,Z989⟩,⟨Z1843,Z6894,Z1843,Z1843⟩,⟨(R (R Z2652 u50 50) u51 51),Z7745,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3829⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4816,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1216 32),(R Z6182 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z7138,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3054⟩,⟨⟨Z379,Z5223,Z379,Z379⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6488,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2229,(R Z7271 u74 74),Z2229,Z2229⟩,Z3328⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5562,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1653 96),Z6747,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R (R Z7628 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3620⟩,⟨⟨Z1027,Z5954,Z1027,Z1027⟩,⟨Z1866,Z6959,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7775,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4408,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1089 u81 81),Z6018,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1922,Z7016,Z1922,Z1922⟩,⟨(R u118 Z2879 118),(R (R Z7813 u55 55) u119 119),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z287,Z4903,Z287,Z287⟩,⟨Z1327,Z6356,Z1327,Z1327⟩,⟨(R u9 Z2096 9),(R (R Z7168 u55 55) u119 119),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3111⟩,⟨⟨(R u75 Z544 75),Z5336,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1535 32),(R (R Z6588 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),Z7504,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3436⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5707,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u114 114),Z6823,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2478 112),(R (R Z7663 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩⟩,⟨⟨⟨Z160,Z4736,Z160,Z160⟩,⟨(R u118 Z1134 118),Z6072,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1966 118),(R Z7045 u74 74),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2970 u50 50),(R (R Z7839 u55 55) u119 119),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z310,Z5020,Z310,Z310⟩,⟨(R u75 Z1394 75),Z6404,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2156,(R Z7224 u74 74),Z2156,Z2156⟩,Z3158⟩,⟨⟨(R Z588 u11 11),Z5405,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1582 32),(R (R Z6638 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2339 77),Z7568,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3495⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5782,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1810,Z6863,Z1810,Z1810⟩,⟨(R u113 Z2604 113),Z7685,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩⟩,⟨⟨⟨Z186,Z4778,Z186,Z186⟩,⟨Z1188,Z6138,Z1188,Z1188⟩,⟨Z2016,Z7112,Z2016,Z2016⟩,Z3030⟩,⟨⟨Z351,Z5109,Z351,Z351⟩,⟨(R u96 Z1440 96),Z6462,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,(R Z7257 u74 74),Z2203,Z2203⟩,Z3264⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5511,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1636 32),Z6722,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),(R (R Z7601 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3531⟩,⟨⟨Z1005,Z5852,Z1005,Z1005⟩,⟨Z1847,Z6899,Z1847,Z1847⟩,⟨Z2673,(R (R Z7750 u55 55) u119 119),Z2673,Z2673⟩,Z3842⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4820,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1229 96),(R Z6194 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z7143,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3077⟩,⟨⟨Z391,Z5257,Z391,Z391⟩,⟨(R u89 Z1503 89),Z6538,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u75 Z2234 75),(R Z7277 u74 74),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3337⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z5581,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u96 Z1657 96),(R Z6755 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z7632,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3639⟩,⟨⟨Z1031,(R Z5964 u74 74),Z1031,Z1031⟩,⟨Z1870,Z6969,Z1870,Z1870⟩,⟨(R u118 Z2764 118),Z7780,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4528,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1094 u81 81),Z6032,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1929,Z7021,Z1929,Z1929⟩,⟨(R u49 Z2901 49),Z7817,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z291,Z4937,Z291,Z291⟩,⟨(R u89 Z1337 89),Z6370,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2110,Z7172,Z2110,Z2110⟩,Z3118⟩,⟨⟨(R u75 Z555 75),Z5374,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1549 96),Z6600,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R (R Z7527 u55 55) u119 119),Z2295,Z2295⟩,Z3452⟩,⟨⟨Z921,Z5764,Z921,Z921⟩,⟨Z1765,Z6839,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z7667,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4745,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 Z1140 118),(R (R Z6086 u55 55) u119 119),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1970 118),(R Z7050 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2988,(R (R Z7850 u55 55) u119 119),Z2988,Z2988⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5056,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6418,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2167,(R Z7229 u74 74),Z2167,Z2167⟩,Z3190⟩,⟨⟨(R u75 Z601 75),Z5415,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1602 96),(R (R Z6658 u55 55) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z7572,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3501⟩,⟨⟨Z971,Z5787,Z971,Z971⟩,⟨Z1815,Z6868,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z7734,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩⟩,⟨⟨⟨Z190,Z4790,Z190,Z190⟩,⟨(R Z1197 u119 119),Z6146,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2025,Z7117,Z2025,Z2025⟩,Z3043⟩,⟨⟨Z356,Z5148,Z356,Z356⟩,⟨(R u96 Z1450 96),Z6468,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R Z7262 u74 74),Z2218,Z2218⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z695 u13 13),Z5534,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1645 96),(R Z6731 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z7611,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3578⟩,⟨⟨Z1016,Z5865,Z1016,Z1016⟩,⟨Z1854,(R Z6908 u74 74),Z1854,Z1854⟩,⟨(R Z2678 u114 114),(R (R Z7755 u55 55) u119 119),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3855⟩⟩,⟨⟨⟨Z262,Z4853,Z262,Z262⟩,⟨(R u96 Z1238 96),(R Z6206 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R (R Z7148 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3086⟩,⟨⟨Z404,Z5275,Z404,Z404⟩,⟨(R u77 Z1508 77),Z6546,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2248 48),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3357⟩,⟨⟨Z777,Z5610,Z777,Z777⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6760 u55 55) u74 74) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),(R (R Z7648 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3645⟩,⟨⟨Z1040,Z5984,Z1040,Z1040⟩,⟨(R (R Z1894 u5 5) u33 33),Z6975,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 Z2775 118),(R (R Z7792 u55 55) u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27809 ok27809)
