import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s14404 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 93467615510536) (lf 1138823) (lf 1138823)) (lf 3825639449) (lf 1810641) (lf 774708756574732316)) (node (node (lf 113810124955783) (lf 137450362978346) (lf 113810124955783) (lf 113810124955783)) (lf 1564849) (lf 139104933028053) (lf 1080976071694614604)) (node (lf 1288081174635470862) (lf 13893197967) (lf 3326221) (lf 7527091320773662916632)) (node (lf 11611234445) (lf 14564368585) (lf 3457357) (lf 9371756731943835041836))) (node (node (node (lf 1188989886728896521) (lf 7305676342096147333132) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685107371) (lf 1892455) (lf 981874339568369694)) (node (node (lf 114908697059465) (lf 137452510462026) (lf 114908697059465) (lf 114908697059465)) (lf 1468229558850879559) (lf 1144050661371723958) (lf 1135026963804553306)) (node (lf 1026919682362613922) (lf 16174948559) (lf 3522845) (lf 7527028272577902870556)) (node (lf 12819226791) (lf 1827035) (lf 3514795) (lf 9371900847131911159852))) (node (node (node (lf 13624254603) (lf 107761669537806) (lf 13624254603) (lf 13624254603)) (lf 12685107373) (lf 16980517037) (lf 810743601377476654)) (node (lf 712729) (lf 114912455614601) (lf 139654890217658) (lf 6420169582758764707864)) (node (lf 97318121824421) (lf 12544308438262711230532) (lf 3244331) (lf 7527082322370501181480)) (node (lf 11879686289) (lf 16980353243) (lf 3244411) (lf 7600896326860307644468))) (node (node (node (lf 774704907479523466) (lf 93469628776486) (lf 774704907479523466) (lf 774704907479523466)) (lf 4228243487) (lf 131956832059566) (lf 837769597188259894)) (node (lf 14698373277) (lf 12249052440094493458444) (lf 17114816735) (lf 7822194189957278826520)) (node (lf 837765199746654370) (lf 14967038151) (lf 3195205) (lf 7896134297435675148328)) (node (lf 4228309031) (lf 8523603999) (lf 837759150552727568) (lf 9371846809433940754486)))) (node (node (node (node (lf 9597689991) (lf 111059801817096) (lf 9597689991) (lf 9597689991)) (lf 12416639145) (lf 942183) (lf 918823944650850332)) (node (node (lf 7600842263877932630150) (lf 1605700) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 104466222612656) (lf 1135043461982748852) (lf 1117005968225271886)) (node (lf 122058542669966) (lf 14966972559) (lf 3440913) (lf 7600959361861928157208)) (node (lf 11611185293) (lf 14564270233) (lf 3490127) (lf 7527172396562072010796))) (node (node (node (lf 110510650499207) (lf 1146892) (lf 110510650499207) (lf 110510650499207)) (lf 16845856939) (lf 2023655) (lf 810740302842593320)) (node (node (lf 936845489248256136) (lf 135256305746036) (lf 936845489248256136) (lf 936845489248256136)) (lf 1035941177416278150) (lf 136905775325369) (lf 1144050655733727352)) (node (lf 1324114368627277863) (lf 14027432081) (lf 3490079) (lf 7527046293573482151976)) (node (lf 3288719405) (lf 16846119115) (lf 3228003) (lf 7600869301964008489006))) (node (node (node (lf 1400971) (lf 135249460641806) (lf 1400971) (lf 1400971)) (lf 12685058205) (lf 138554573095084) (lf 918829992434565166)) (node (lf 450591) (lf 50033081294923) (lf 14020088513050675216444) (lf 7379454317788934766616)) (node (lf 6789194545579406164104) (lf 1810645) (lf 3440941) (lf 7527091329569755938856)) (node (lf 16174686353) (lf 14832803997) (lf 3359103) (lf 7822320306140008218676))) (node (node (node (lf 25840603766799) (lf 111061815083046) (lf 25840603766799) (lf 25840603766799)) (lf 12819325103) (lf 202317723467824) (lf 954863187500105782)) (node (lf 119859250954378) (lf 14832738445) (lf 1148555360443547838) (lf 6862972505321892069400)) (node (lf 1417261) (lf 1108007568621101254) (lf 3211591) (lf 9371900844932887904296)) (node (lf 135802505322663) (lf 14967070879) (lf 954852740864573456) (lf 9371864833728054919240)))) (node (node (node (node (lf 13355835527) (lf 107761266884616) (lf 13355835527) (lf 13355835527)) (lf 12416622745) (lf 1892515) (lf 1144003926019784732)) (node (node (lf 1187857) (lf 111063962566726) (lf 1187857) (lf 1187857)) (lf 178126521466949) (lf 69827109511223) (lf 1135023665269669972)) (node (lf 1351717) (lf 5436465225) (lf 3408153) (lf 7896125281440327368728)) (node (lf 97318524510375) (lf 67626206978123) (lf 3539285) (lf 7600977387255553949740))) (node (node (node (lf 756688309946753158) (lf 9076680866765797359628) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094124077) (lf 16577781927) (lf 918826693899681832)) (node (lf 14295670937) (lf 44535120453701) (lf 136905708208312) (lf 7379472327789397770256)) (node (lf 8486322024707362447522) (lf 14698602709) (lf 3326245) (lf 6715398561528040243240)) (node (lf 3288670225) (lf 6241869853) (lf 3482023) (lf 7527172397661583638574))) (node (node (node (lf 24740957921293) (lf 7305676355290286866468) (lf 24740957921293) (lf 24740957921293)) (lf 16980091037) (lf 16175128783) (lf 1116988376039227438)) (node (lf 1261056277933662216) (lf 1486246157188972619) (lf 16980549821) (lf 7895963151853741735960)) (node (lf 828759099802173576) (lf 14564368581) (lf 3375425) (lf 7600959370658021179432)) (node (lf 1387141674337476644) (lf 6376087631) (lf 734170311808974864) (lf 8043699249423435006004))) (node (node (node (lf 1215997190170869775) (lf 9224254833649393369126) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 12819292319) (lf 7986913395) (lf 963872585778118714)) (node (lf 156136825651229) (lf 44535523139599) (lf 3449251) (lf 7822203197156533583896)) (node (lf 11068316686594672508964) (lf 5973385289) (lf 3457353) (lf 7527055302971760164908)) (node (lf 135252279746726) (lf 17114587343) (lf 734173610880778264) (lf 9371909876321398472788)))) (node (node (node (node (lf 22541666230281) (lf 78074720927756) (lf 22541666230281) (lf 22541666230281)) (lf 16711622809) (lf 1876133) (lf 900809546275553310)) (node (node (lf 10035389090457605750792) (lf 137452242026566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 125358554316997) (lf 140204444672215) (lf 1117010366271782998)) (node (lf 160532187676709) (lf 5436416017) (lf 3522841) (lf 9371873814539030609944)) (node (lf 96218744414351) (lf 16846135515) (lf 3408225) (lf 7822347323339725979692))) (node (node (node (lf 900812294652559497) (lf 7453232281387094294542) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094009373) (lf 7181262891) (lf 1144006675268616232)) (node (lf 116560313417880) (lf 99135164195684672269221896) (lf 140204713140443) (lf 7600959357463881646096)) (node (lf 1384489) (lf 1786070) (lf 3424553) (lf 7822203205952626606120)) (node (lf 11879702697) (lf 6241755165) (lf 3449251) (lf 7822347324439237607470))) (node (node (node (lf 1207006483456327693) (lf 107763145932836) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 8523341883) (lf 16174932143) (lf 963869287243235380)) (node (lf 12550660253) (lf 119860459298954) (lf 1720444884831944766) (lf 6862963498122637312024)) (node (lf 1342130966160048171) (lf 7986667591) (lf 3506497) (lf 7822338313941447966760)) (node (lf 16443220149) (lf 8523604055) (lf 774708755769425936) (lf 9371873829932193398836))) (node (node (node (lf 96217938927759) (lf 108863060230186) (lf 96217938927759) (lf 96217938927759)) (lf 466993) (lf 68727597867093) (lf 1080973872671359048)) (node (lf 1548445) (lf 14027448519) (lf 3211529) (lf 7600869289869380583448)) (node (lf 103915460059301) (lf 14564384981) (lf 3293515) (lf 7379508371979579588652)) (node (lf 3825655849) (lf 1585318752055656528) (lf 900809545872900120) (lf 78074452492296))))) (node (node (node (node (node (lf 1335431) (lf 7305676339897124077576) (lf 1335431) (lf 1335431)) (lf 3825541145) (lf 1777873) (lf 783715955829489692)) (node (node (lf 113811198828687) (lf 9224263843047671382058) (lf 113811198828687) (lf 113811198828687)) (lf 1548473) (lf 139104933028021) (lf 1135019267223158860)) (node (lf 12819095695) (lf 14966972615) (lf 3293455) (lf 7822239225953552613400)) (node (lf 11879686309) (lf 16711885013) (lf 3359055) (lf 7527109346167288709164))) (node (node (node (lf 1188989886728962057) (lf 7453250294686092181516) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16845873339) (lf 7986798663) (lf 1116982328389730334)) (node (node (lf 114908697043081) (lf 1998964) (lf 114908697043081) (lf 114908697043081)) (lf 1468229559387750471) (lf 1117028512710705334) (lf 1144034163059310682)) (node (lf 1026919682631049378) (lf 14027448465) (lf 3359007) (lf 7822203199355556839452)) (node (lf 11745419407) (lf 16846119115) (lf 3539297) (lf 9371909854331165917228))) (node (node (node (lf 1171595) (lf 108861181181966) (lf 1171595) (lf 1171595)) (lf 12685107357) (lf 16174915757) (lf 819750800632234030)) (node (lf 3691241497) (lf 972891882211819716) (lf 138555311210682) (lf 6346436649659320827928)) (node (lf 101716168335525) (lf 14564368581) (lf 3309867) (lf 7600869298665473605672)) (node (lf 16174686381) (lf 14832853149) (lf 3416479) (lf 7822257255745224917044))) (node (node (node (lf 918820095555379338) (lf 9224137740059081523238) (lf 918820095555379338) (lf 918820095555379338)) (lf 8523341871) (lf 139654084542638) (lf 900819991971561526)) (node (lf 14698373279) (lf 12249052440094493409292) (lf 17114816703) (lf 9371720692151699734552)) (node (lf 783720904639398026) (lf 16577716439) (lf 3293509) (lf 9371873823335123632168)) (node (lf 65425170161703) (lf 14967070935) (lf 900809545336029200) (lf 9371900852629469298742)))) (node (node (node (node (lf 11208302727) (lf 1114120) (lf 11208302727) (lf 11208302727)) (lf 12416639129) (lf 194621209395302) (lf 954852741669879836)) (node (node (lf 7600842271574581174410) (lf 134153572876356) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 46734412161093) (lf 1117027413064843444) (lf 1144027565989544014)) (node (lf 1351843) (lf 8191291231262545068174) (lf 3457297) (lf 7822320290746845429784)) (node (lf 6936768500368374268044) (lf 16711884953) (lf 3539279) (lf 7600959372857044434988))) (node (node (node (lf 92919001325703) (lf 134149814779916) (lf 92919001325703) (lf 92919001325703)) (lf 1126004373065261226) (lf 1892551) (lf 819747502097350696)) (node (node (lf 936845489248239752) (lf 137455329034356) (lf 936845489248239752) (lf 936845489248239752)) (lf 1035945575462789254) (lf 136905708437720) (lf 6641512492847125954576)) (node (lf 1324114369164148775) (lf 16174948553) (lf 3522847) (lf 7600833269868454576168)) (node (lf 3288719401) (lf 1810525) (lf 3309923) (lf 7822230230848925761582))) (node (node (node (lf 1663115) (lf 137448483930126) (lf 1663115) (lf 1663115)) (lf 16980091061) (lf 131956697825452) (lf 927837191689322542)) (node (lf 712759) (lf 58829174317131) (lf 1711436585662906428) (lf 7527028270378879615000)) (node (lf 828759099802173604) (lf 16443416773) (lf 3391797) (lf 7822239234749645635624)) (node (lf 1482805) (lf 16980353229) (lf 3383707) (lf 9371846808334429126708))) (node (node (node (lf 43432789811215) (lf 1359910) (lf 43432789811215) (lf 43432789811215)) (lf 12819325087) (lf 1974481) (lf 963870386754863158)) (node (lf 119859250970762) (lf 8117504253868195217548) (lf 3187075) (lf 7379481339386699038744)) (node (lf 26941055131685) (lf 1777753) (lf 3227975) (lf 9371909852132142661672)) (node (lf 104465954168998) (lf 14967038159) (lf 963859940119330832) (lf 9371873840927309676616)))) (node (node (node (node (lf 13356032135) (lf 108860778528776) (lf 13356032135) (lf 13356032135)) (lf 16711622837) (lf 15436906658) (lf 756694358199435294)) (node (node (lf 9346855575561) (lf 1622086) (lf 9346855575561) (lf 9346855575561)) (lf 1026937276964864197) (lf 66528440148023) (lf 1144030864524427348)) (node (lf 29140078370853) (lf 5436448841) (lf 3424537) (lf 9371864807339775852568)) (node (lf 11879702699) (lf 67626341195851) (lf 3391835) (lf 7822338316140471222316))) (node (node (node (lf 900803498022609030) (lf 9224254819355742208012) (lf 900803498022609030) (lf 900803498022609030)) (lf 4094124061) (lf 15503777959) (lf 963862690173468712)) (node (lf 14295670941) (lf 48933166964805) (lf 136905573990584) (lf 7379481334988652527632)) (node (lf 8486285992611741450374) (lf 14631485652) (lf 3211559) (lf 7379481348182792060968)) (node (lf 7583703081) (lf 6241820749) (lf 3506545) (lf 7600959373956556062766))) (node (node (node (lf 42333143965709) (lf 111061680865316) (lf 42333143965709) (lf 42333143965709)) (lf 1564735) (lf 16175128751) (lf 1144009973803499566)) (node (lf 12416393353) (lf 120410416455883) (lf 1139548161054572732) (lf 9371702677753190219800)) (node (lf 828759099802157192) (lf 16443449557) (lf 3408193) (lf 7822320299542938452008)) (node (lf 11363716799950966136868) (lf 8523604059) (lf 734172510832263184) (lf 9371864822732938641460))) (node (node (node (lf 1216014783430770703) (lf 108862791794726) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12819226783) (lf 8255348851) (lf 1116994973108994106)) (node (lf 1279072875734867980) (lf 43435743043599) (lf 3482023) (lf 9371729699350954491928)) (node (lf 11068316686594672459788) (lf 5973385241) (lf 3162443) (lf 7600842279266732589100)) (node (lf 135252682399910) (lf 14966972575) (lf 756694357796782104) (lf 6272523563778688778248)))) (node (node (node (node (lf 40133852274697) (lf 7231871351402665394188) (lf 40133852274697) (lf 40133852274697)) (lf 9150418326558640242840) (lf 16443547845) (lf 918823944785068062)) (node (node (lf 10035389090457605734408) (lf 1654858) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1630279) (lf 136905775308983) (lf 1135024764781297750)) (node (lf 99517413531813) (lf 7583965201) (lf 3391773) (lf 7896161310237346398232)) (node (lf 11745452199) (lf 1810651) (lf 3440993) (lf 8043708252224643252268))) (node (node (node (lf 9597722763) (lf 9224119712466432475150) (lf 9597722763) (lf 9597722763)) (lf 8389107757) (lf 16980517093) (lf 819749701120606252)) (node (lf 14228553880) (lf 114912455614661) (lf 140204713140411) (lf 7822320286348798918672)) (node (lf 26940786663461) (lf 1744981) (lf 3457321) (lf 7895990182247599030312)) (node (lf 11879702673) (lf 8389369885) (lf 3539321) (lf 8043735274921919152174))) (node (node (node (lf 1207006484530069517) (lf 108862657576996) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228309039) (lf 17114456239) (lf 1116991674574110772)) (node (lf 14698143901) (lf 119860593516682) (lf 1720444884563509310) (lf 7379472332187444281368)) (node (lf 1342130966965354539) (lf 14564384967) (lf 3522881) (lf 7896125290236420390952)) (node (lf 16443154597) (lf 6376054815) (lf 783715955024183312) (lf 8043735278220454035508))) (node (node (node (lf 113810124972175) (lf 111062083518506) (lf 113810124972175) (lf 113810124972175)) (lf 1441185969646010416) (lf 68727597867061) (lf 1135017068199903304)) (node (lf 1810589) (lf 114912858267791) (lf 3293449) (lf 7822230218754297856024)) (node (lf 95119232770189) (lf 14564384969) (lf 3342667) (lf 7527082324569524437036)) (node (lf 3825655833) (lf 1827033) (lf 963859940656201752) (lf 90169080578056))))) (node (node (node (node (node (lf 1335435) (lf 107761266884616) (lf 1335435) (lf 1335435)) (lf 8120639513) (lf 122060556402896) (lf 819744752848519196)) (node (node (lf 6420178585566483398790) (lf 108864805060676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1548465) (lf 139104664330421) (lf 1144026466477916236)) (node (lf 14966579343) (lf 122609439662223) (lf 3375377) (lf 9371765728147973521432)) (node (lf 11879686285) (lf 14564368537) (lf 3408207) (lf 7600896322462261133356))) (node (node (node (lf 84122371432583) (lf 9224137725765430362124) (lf 84122371432583) (lf 84122371432583)) (lf 12819325099) (lf 7986798631) (lf 1144003926154002462)) (node (node (lf 936828446616682632) (lf 2015350) (lf 936828446616682632) (lf 936828446616682632)) (lf 1468229559387799623) (lf 1144050110474928310) (lf 1144046257687216240)) (node (lf 1368103) (lf 14027432137) (lf 3440927) (lf 7527028273677414498334)) (node (lf 12819226767) (lf 1794251) (lf 3162467) (lf 7379508373079091216430))) (node (node (node (lf 11476787339) (lf 111060204470286) (lf 11476787339) (lf 11476787339)) (lf 16980091067) (lf 16980222125) (lf 837765199141748782)) (node (lf 5838725145) (lf 972891882211803272) (lf 139654822838458) (lf 6420223625954293252120)) (node (lf 92919941079177) (lf 16443449557) (lf 3326251) (lf 7822230227550390878248)) (node (lf 11879653521) (lf 14832804045) (lf 3441021) (lf 7527172400960118521908))) (node (node (node (lf 918828892453707914) (lf 107763280150566) (lf 918828892453707914) (lf 918828892453707914)) (lf 8523341855) (lf 139653413453998) (lf 918834390481076278)) (node (lf 102265185861770) (lf 13758980293) (lf 17114783967) (lf 6641611576436974796824)) (node (lf 837764100167843978) (lf 16577650887) (lf 3342661) (lf 7896161319033439420456)) (node (lf 7986405415) (lf 14967070927) (lf 918823943845543952) (lf 9371900854828492554298)))) (node (node (node (node (lf 13355786375) (lf 135249057988616) (lf 13355786375) (lf 13355786375)) (lf 16711622839) (lf 1892581) (lf 963859940924637212)) (node (node (lf 7600842271574581174406) (lf 135253084520516) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 178125984563269) (lf 1135041811574325428) (lf 963886879429279828)) (node (lf 1368227) (lf 1712209) (lf 3490065) (lf 9371846792941266337816)) (node (lf 1433647) (lf 9150562459341049888920) (lf 3391829) (lf 7822320301741961707564))) (node (node (node (lf 92919001391241) (lf 135249326424076) (lf 92919001391241) (lf 92919001391241)) (lf 1548349) (lf 1892519) (lf 837761900606865448)) (node (node (lf 12147990681) (lf 137455463252086) (lf 12147990681) (lf 12147990681)) (lf 1035945575865442438) (lf 136905708437688) (lf 7379382255796850196496)) (node (lf 1324114369164197927) (lf 14027399313) (lf 3178789) (lf 7822194198753371848744)) (node (lf 3288703017) (lf 6241869909) (lf 3342691) (lf 9371756733043346669614))) (node (node (node (lf 13624500363) (lf 91270471270436) (lf 13624500363) (lf 13624500363)) (lf 12684992669) (lf 138553767592108) (lf 981880387217866798)) (node (lf 5838921759) (lf 1486246156383649867) (lf 16980599029) (lf 7600815246673852039192)) (node (lf 792726454291169416) (lf 1745093) (lf 3424565) (lf 9371765736944066543656)) (node (lf 64325255864357) (lf 14832738461) (lf 3473791) (lf 7600977391653600460852))) (node (node (node (lf 43433863553039) (lf 137450094542886) (lf 43433863553039) (lf 43433863553039)) (lf 17114325179) (lf 1974449) (lf 1116992774085738550)) (node (lf 1286173) (lf 1695823) (lf 3318163) (lf 7527055291976643887128)) (node (lf 33538124898341) (lf 5973401685) (lf 3293511) (lf 6641611587432091074604)) (node (lf 1107989974287311014) (lf 17114587351) (lf 981874338628845584) (lf 9371900862525073948744)))) (node (node (node (node (lf 891803995215036551) (lf 111059801817096) (lf 891803995215036551) (lf 891803995215036551)) (lf 12416524441) (lf 2007269) (lf 783715955963707422)) (node (node (lf 10035389073414974177288) (lf 134153707094086) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 125358017413317) (lf 69826975031351) (lf 981902377450422358)) (node (lf 160531650773029) (lf 7583965261) (lf 3473689) (lf 7822347312344609701912)) (node (lf 11879702695) (lf 12765696389844770185290) (lf 3318163) (lf 8043699245025388494892))) (node (node (node (lf 900812294115631238) (lf 9224281840953506480140) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094074925) (lf 8255266891) (lf 981877088682983464)) (node (lf 12080873624) (lf 40136939708425) (lf 2056315) (lf 7379508356586416799760)) (node (lf 8486322021408760414342) (lf 1753300) (lf 3309863) (lf 7527055300772736909352)) (node (lf 7583703057) (lf 8389369941) (lf 3252619) (lf 9371846805035894243374))) (node (node (node (lf 42334217707533) (lf 1343524) (lf 42334217707533) (lf 42334217707533)) (lf 4228341815) (lf 17114734799) (lf 918833290969448500)) (node (lf 14563877001) (lf 119860593524939) (lf 69827243728991) (lf 6420241640352802766872)) (node (lf 1400875) (lf 14832804037) (lf 3440961) (lf 9371846801737359360040)) (node (lf 12416622757) (lf 6376087583) (lf 734173610343907344) (lf 7822347327737772490804))) (node (node (node (lf 87420906365063) (lf 111061815083046) (lf 87420906365063) (lf 87420906365063)) (lf 17114325167) (lf 8255365235) (lf 1144016570873266234)) (node (lf 1279072875734867980) (lf 12322848423588720623630) (lf 3514795) (lf 7379508360984463310872)) (node (lf 97318390292645) (lf 5973286937) (lf 3195211) (lf 7822203208151649861676)) (node (lf 1515577) (lf 17114587295) (lf 783715955561054232) (lf 76974940848136)))) (node (node (node (node (lf 40134926016521) (lf 9224119711366920847372) (lf 40134926016521) (lf 40134926016521)) (lf 1531963) (lf 16443547813) (lf 927831144039825438)) (node (node (lf 79724190736521) (lf 134153975529546) (lf 79724190736521) (lf 79724190736521)) (lf 47834058006599) (lf 140204310192311) (lf 1144031964036055126)) (node (lf 8412526040113757855906) (lf 14027448525) (lf 3473693) (lf 9371900836136794882072)) (node (lf 12819226795) (lf 14967070923) (lf 3473761) (lf 9371873825534146887724))) (node (node (node (lf 1155211) (lf 93468018163726) (lf 1155211) (lf 1155211)) (lf 8389107741) (lf 16175112365) (lf 918828892922937388)) (node (lf 14228553884) (lf 119310502125765) (lf 140204578660539) (lf 9371846788543219826704)) (node (lf 22542605918217) (lf 64327672045637) (lf 3162411) (lf 9371729708147047514152)) (node (lf 16174686383) (lf 14832853205) (lf 3187075) (lf 9371900848231422787630))) (node (node (node (lf 1207006484530167821) (lf 93469628776486) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 4228309023) (lf 139654084739278) (lf 1135006073083625524)) (node (lf 12550643851) (lf 1679437) (lf 17114816759) (lf 7527046284777389129752)) (node (lf 1342130966965370923) (lf 16577667287) (lf 3547567) (lf 8043699242826365239336)) (node (lf 1098981675520925860) (lf 8523604047) (lf 810737552788455440) (lf 9371900851529957670964))) (node (node (node (lf 113811198713999) (lf 1392682) (lf 113811198713999) (lf 113811198713999)) (lf 1564861) (lf 66528305913909) (lf 1144024267454660680)) (node (lf 14832345229) (lf 14027448463) (lf 3178765) (lf 9371756720948718764056)) (node (lf 11611234469) (lf 16711885015) (lf 3391821) (lf 7600869300864496861228)) (node (lf 8120639543) (lf 1827025) (lf 1116982327987077144) (lf 91268592222216))))) (node (node (node (node (node (lf 10872766598) (lf 108860778528776) (lf 10872766598) (lf 10872766598)) (lf 12416639157) (lf 876647) (lf 900809546141335580)) (node (node (lf 7600770206283894702214) (lf 111063828348996) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1515697) (lf 1135043461982748884) (lf 1080977171206242382)) (node (lf 14966841503) (lf 13893165199) (lf 3408145) (lf 7527172385566955733016)) (node (lf 12684992677) (lf 16711885001) (lf 3457359) (lf 7822257251347178405932))) (node (node (node (lf 92918464454791) (lf 111060070252556) (lf 92918464454791) (lf 92918464454791)) (lf 16845889723) (lf 6912794663) (lf 783718705078321192)) (node (node (lf 936845489248256140) (lf 2048122) (lf 936845489248256140) (lf 936845489248256140)) (lf 1035945575865450695) (lf 1693419988130136120) (lf 1135043456478969976)) (node (lf 30239724216359) (lf 16174948557) (lf 3473695) (lf 7379472340983537303592)) (node (lf 7010555477762724118670) (lf 2056411) (lf 3195235) (lf 7527082325669036064814))) (node (node (node (lf 13624270987) (lf 1163278) (lf 13624270987) (lf 13624270987)) (lf 12685058221) (lf 138554573095116) (lf 900815593925050414)) (node (lf 5838921753) (lf 1663051) (lf 2072701) (lf 6641584554839210524696)) (node (lf 101716168319113) (lf 1777877) (lf 3391789) (lf 7896017203845363302440)) (node (lf 16174686377) (lf 16980353237) (lf 3506557) (lf 7600959377255090946100))) (node (node (node (lf 1171471) (lf 108862791794726) (lf 1171471) (lf 1171471)) (lf 12819325111) (lf 202317723467824) (lf 927841589735833654)) (node (lf 119857371906186) (lf 14027432077) (lf 17114783935) (lf 6715398552731947221016)) (node (lf 837765199679471754) (lf 135804653068487) (lf 3162439) (lf 8043735271623384268840)) (node (lf 135802102669479) (lf 17114587355) (lf 927831143100301328) (lf 7822338331533634011208)))) (node (node (node (node (lf 11208351879) (lf 137448081276936) (lf 11208351879) (lf 11208351879)) (lf 12416622761) (lf 1876131) (lf 981874339434151964)) (node (node (lf 7600842271574514024582) (lf 137452107808836) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 178126521434181) (lf 69827109511255) (lf 1117009266760155220)) (node (lf 1400995) (lf 5436465229) (lf 3522833) (lf 7600977376260437671960)) (node (lf 25841409253391) (lf 1794139) (lf 3424597) (lf 9371846803936382615596))) (node (node (node (lf 110511187435657) (lf 137448349712396) (lf 110511187435657) (lf 110511187435657)) (lf 4094124085) (lf 16577781959) (lf 900812295390167080)) (node (node (lf 14295474329) (lf 108864805060676) (lf 14295474329) (lf 14295474329)) (lf 1646665) (lf 1121531563521802424) (lf 7822104113566684741648)) (node (lf 100617059377319) (lf 16174948497) (lf 3309861) (lf 7895981175048344272936)) (node (lf 3288702993) (lf 6241869901) (lf 3457393) (lf 7822257252446690033710))) (node (node (node (lf 1155085) (lf 93469494558756) (lf 1155085) (lf 1155085)) (lf 16980091053) (lf 17114734823) (lf 1080959579020197934)) (node (lf 1253401) (lf 1486246157188956235) (lf 16980549853) (lf 7822176175558769311768)) (node (lf 828755251310133384) (lf 2007253) (lf 3350935) (lf 7527172394363048755240)) (node (lf 64325524299813) (lf 1826911) (lf 3506559) (lf 7822338320538517733428))) (node (node (node (lf 43433863667727) (lf 107763280150566) (lf 43433863667727) (lf 43433863667727)) (lf 12819292335) (lf 16174948529) (lf 1144014371850010678)) (node (lf 156136825397260) (lf 44535523139655) (lf 3350935) (lf 7600842268271616311320)) (node (lf 24741897609229) (lf 5973401673) (lf 3342663) (lf 7379481350381815316524)) (node (lf 135252682408119) (lf 14967038111) (lf 1144003925214478352) (lf 9371900865823608832078)))) (node (node (node (node (lf 1122313) (lf 6272532573176966791180) (lf 1122313) (lf 1122313)) (lf 16711622825) (lf 1876165) (lf 819744752982736926)) (node (node (lf 10035389090457605750796) (lf 135253218738246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 125358554284229) (lf 140204444672231) (lf 1080981569252753494)) (node (lf 160532187643941) (lf 5436448785) (lf 3490073) (lf 7896134288639582126104)) (node (lf 11879702671) (lf 14832853195) (lf 3375457) (lf 9371864818334892130348))) (node (node (node (lf 900812294652502150) (lf 9076897039547911536652) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094074909) (lf 8255266859) (lf 1080956280485314600)) (node (lf 14228357272) (lf 48933166948361) (lf 114248065300118170422165562) (lf 7527172381168909221904)) (node (lf 8486322024707295297670) (lf 1786068) (lf 3326247) (lf 7600842277067709333544)) (node (lf 11879702701) (lf 6241820701) (lf 3424633) (lf 7822338317239982850094))) (node (node (node (lf 42334217805837) (lf 7305793448880598712356) (lf 42334217805837) (lf 42334217805837)) (lf 4228341791) (lf 17114734767) (lf 954862087988478004)) (node (lf 118759605084296) (lf 113263389532298) (lf 1720444884832141374) (lf 6641602569237720039448)) (node (lf 32438747504683) (lf 1761367) (lf 3473729) (lf 7600977385056530694184)) (node (lf 12685058213) (lf 6376054863) (lf 756694357259911184) (lf 8043708256622689763380))) (node (node (node (lf 113809185431687) (lf 107763548586026) (lf 113809185431687) (lf 113809185431687)) (lf 17114325151) (lf 2007157) (lf 963880282359513160)) (node (lf 1286285) (lf 12322848423588720590862) (lf 3547567) (lf 7527082313574408159256)) (node (lf 11879686315) (lf 8120901657) (lf 3244363) (lf 9371729710346070769708)) (node (lf 3825655861) (lf 9371950412022486253726) (lf 819744752580083736) (lf 6272532570977943535624)))) (node (node (node (node (lf 40134926082057) (lf 93467883945996) (lf 40134926082057) (lf 40134926082057)) (lf 67624059232299) (lf 15369543845) (lf 963859941058854942)) (node (node (lf 114908697059469) (lf 135253487173706) (lf 114908697059469) (lf 114908697059469)) (lf 1468220762757857351) (lf 1144050661371723990) (lf 1080983768276009050)) (node (lf 1026915284316102818) (lf 14027448521) (lf 3490077) (lf 9371909843336049639448)) (node (lf 11745452175) (lf 16846151899) (lf 3490145) (lf 8043735273822407524396))) (node (node (node (lf 11476770955) (lf 7305676343195658960910) (lf 11476770955) (lf 11476770955)) (lf 12685107381) (lf 16980517069) (lf 963864889196724268)) (node (lf 253977) (lf 110514274869385) (lf 139654890217690) (lf 6346382606463792283672)) (node (lf 89462576903014139050622984) (lf 1531287651155116117) (lf 3195179) (lf 7379508369780556333096)) (node (lf 11879686313) (lf 14832853197) (lf 3219847) (lf 7527109350565335220276))) (node (node (node (lf 95118293082253) (lf 7231889380094826070054) (lf 95118293082253) (lf 95118293082253)) (lf 8523341879) (lf 139654084739246) (lf 1144013272338382900)) (node (lf 14698127499) (lf 42336231399437) (lf 140204578889919) (lf 7600833261072361553944)) (node (lf 102816082665643) (lf 135804250415303) (lf 3178821) (lf 9371864816135868874792)) (node (lf 65424767508519) (lf 6375989279) (lf 819744752043212816) (lf 9371909858729212428340))) (node (node (node (lf 96217938911367) (lf 134151828045866) (lf 96217938911367) (lf 96217938911367)) (lf 1564857) (lf 68727329169461) (lf 963882481382768716)) (node (lf 1302559) (lf 13893198023) (lf 3293453) (lf 7379517368183718068248)) (node (lf 12684992683) (lf 14564384921) (lf 3440973) (lf 7822230229749414133804)) (node (lf 3825639465) (lf 1810649) (lf 1144003925751349272) (lf 91268592222216))))))
set_option maxRecDepth 524288 in
private def p14404 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26162138128930711d4205498185be22d249fc03d01ee0192295c04b0a5505760ae893f00e525fe00982aa92fb05ec08f497b84ca13622e5c23900ae172a4bcc00911fd25de0a5803492eb051408f4973882a104a4b8c00d055525be0c0803f02c525a6085896892db0124114816692d7051400581328a5b05bc296453f8a7e04a2484c909054125a620c841292cf083425842798b3616642798513013209e40684965870a0dfc19a4963802604da4b0c38106f20a9a4afc1bb015522f60c788bc92bb01b404c495b86760cd2199c33b066525661d3833892af0e9c262495588560aa245ec5a90b4e1504459815902d222f408f4953885a104a166c2f3059915462a884d892a311840e4808892770be449d44af841a12ba4a7c2d103e70e3c19b41f183e609fc0f8494d8b52102c2bb8563059e252e1c7833706760a424a4c3a7066d251e1a483368b470abc2d145bf8a8615042b185790b520a3416684210b7d0e661cc839f873e10124a2c37b0669250e1a583349283157c14642b7856e146a49fc5030a8524f6146805b0a02159249dc2bb055124e609e8114825b063c0f2812c8a7f14fc0ac41e3831e04b20efc1e303be156a49bc5870b3524d61be84ae925f16a40c7854102b1230e0c78158844f0bcc46182cc8447088c11348ef865202a2113c227051123761c580ba83af075c09148d18126016a2d1c5a3055122fe09c81148b87068c09945b9826e04d40c681390b7116fe15782ed055116e60ac88d1022916c645f82cc89df13bc08a81590b5704e40c681328b470bb416645a1821623722cec03d01ee03a2152c2f30549165607b80bc8b13097c477412f841204ba2aec04b125d00ae10a802a85730c4c15c42e387660b8a290c55d0a41153e2d085888a53168429445018a9e140227fc59509fd13ee2ca84fa8b0f16c42c345818b6216022c7c5b90b1d164e2e185928afb170c2be44f98b7e13e2205c5ab08150fe62d183f88b3716741fc45998b360fe22acc59907f109ee2ac827a8aaf155c13d493387de042247bc3e511ed058608781608b6f10e41674133821a04ca09ac10d026904de086813682630434098411f8216047a090c10b02410476085811c8247042c0914165821e05920b3c10f02cd058e08781628a7316e429c455b84f60fe42db855a922f09ec2ae855a8a5b14b408a45a58b4a102a45cc10f008a245a276c4ed05a20e3c19c8357117115d62ba82d09263242c15045038b2a140a495c427125524be1d282da8b7b0034003452d881616f4296492d874a0ce2095c533025524ae46b812c8b5b16b420545a78b4e102a494c20301a1249e06980ba805700ac06b4925865e072405448f7863a23da491c325077e1012242c485078e134a490c4170529247e1bd83eb123b0c7c20242e385160c4c17142b986e20a2c15c40f58472014407a491b869e0cda29bc4270a6e04aa48cc417052d245e0cc816691b716cc286c5a10a1915ce0da831b012d14ae1d282d88997107446d43bb8776132c2b944f5877608f427a451f8b42147a27bc4f70a55171e215845c89eb03c4265c51f09ea171c265490f808e001a29dc5b10a75144e2dc85128aab155413d450981a2026c28985b90a11172e28d80f28a2f168428b45c5808e243a2b9c23d01e9142e1ab833489e713cc28545238b96148a27ec5c50b1d13ae2b984eb09fa017248ac4170531244e085841d0241244605984868a1f13dc287454b8016001a0e9c1d30a96144245ac40b116a0b32483c28d120e04522d7c4f30b5d15c62d88570921f003c003490d8096001a485c28f1213157c2b349078a5e158e2ca85628b8b16e42e2451989ee14622dec5bd0b49241611580ea920710a422e490188560ab246ac03d000d231e16f88c68a6f14dc46a82a291ff010c00348f187e2101206ec0dd000d165e1fc88f10681136e1fc84db0b92165a47ec24311f7099c144412f84de04ba458c28704fe22c2479c3e508090b4e18f83e511f223cc20282d307020a6247cc3bd077e0a6247bc2d30615154e2a9827a91e70c7c47984048aa3154413d48f5821604340a448f3857a0c2a3a6c03d00c116de27b85a2825f04bc0f544f189e216da28dc3f90a36170c2cc47318e9a098c39845478b86151a478c5990b1b170c2c6459f89ea167c1fc48ef83ee125413d84db0aa315442e4c5cb0b91152e2e1854a91db074c13d854b0b86154a08dc1bf048e046c0c5454d8b721532475c24703b923a608581d502860482462c0b5118a02f2473c215118b0e1406b415b918a056a472c4170825238e214841291c3137421484a491bf170c28d45c188d209ec2d785b10aad16d62da85c091bb107420945838b96160a46dc1db0245236621484a28adb16542b64545831e0572277c4ef0a89235e29b82a511ab13bc2b748c99192102a2bbc5b50aed14c6277853091a70464468c8cf0a7914ce20585330b7e169a467c5bd0a5923362de84fc919713b416748b5916a15da464c5ab0af20b42463c2cf117f22fc14648c58a8615e62ca857889db15e420584ed0b5500ee01d8011000d230e15285758ad215d2460c2cf052222fe2b9855f8b7a157a45ec139025122ee01d8009000d22e620582a50b4e15a62df85688a8316d42a045a98b52102a45bc40b0a8222d62da85a88a7f14fc459c5bf0a6522c6086810f034d) (q (ReplayFast.packedGroup 6 0x278c47949bb81ce090c11549a787d60a5418e89ba930b28ac19a48d7884e235c4c24301863e0cac4ea42ad881a0ab41f289e3066a282c4d34047808e0c02528c235122d272e1b2895882ff10540bf48d3808e272a2dbc2df0b6d230e46988c2822f04f408b492185ca2482527c42d12d1056621c8158949b10ac4b446af803e1aba525c18f1309254e086895286a30d441aac3550809054610b81bf02a1243e004890e94930b7c4604a4787c60cda522c4b1132a27120a9c1370016054a161c91505850f1e1bc83c70809236646c84e88b2712ec27443cb863a0bac1e58448872b164c1ca4a4387d20ce2520c29d05ed28fe2068446947b04340f5424d849a062a51dc1bf031528e60e0818a81bf037c0034a13869e02ea4efc20b142523ee10580d684c3098408044fb840e23ea067c4fb0ac6008c14780cf067602ea0cec3bd07ce10120c9c19d03250b6616c89de879305040ba81910791263e1c384aa80ef018c1918077131d277e1bc89de946f0ef41bc8a3587c61012515ca2b052d237646e848a859f0b7c1674a3384d608aa518c22b04d6039a517c00501ee039a516c3ed098928ae14c8923066d28a61f3833893770a5c14a83791375265e07283e901d1152e086854a825304f449c89970251244e0ed8912944f03dc477458987b21622096c425025904d60058134943b10b450e4a03821a280a1d4c04b0751059602481649373143404b497581ee03924b5c21103b9116622c845e9203133425f417b85fe240201fc03f02f5171608788e2844304342e2417f899a11320b2c17f04420592425c037006607140a5448d899a123229fc3bb11d20a2229bc17d1361056e16f816f02b50eee0bc81d6828b066c1dd412183b6132c0908169027214fa09ac9b912d605144ba8135024206dc13785370511212624684870b23084c4ca42e9909211d442542e785ce0ba2290c5210b210c1618282fb0809168e29785630af2168c1464a25882a22522bac26f034d0a961798575054926a61fd8108883f222420f885487530ea416d4909856a2422099c137041204ca484c9091351288e09981370412054a510c2b50541287e15a8930943b066c09b42e985d2101250dc26d08c923be03088ef00c928660ee8249016d285e07b80b6942b0844509c37f01ad284611f81dc941f03f405b419383260a22506c27d050a0a0c0f781530269282e206835b030e0cd2504c26b1265277e16d89df1335281e206845d087612fa502c27308c9280e00588d4940311b422e49ff837602a24fec361080927ee2b282908b770c8c23044f789ee16ea4d9c19b136527e626e84a085b30ef41e282d893930e0c255499d86b60cd24cbc16913910e8e1d18997133a0b6a4d6c9ad138b0e0c19a49a7877a10124b1c4391179172e1dc85ca8aaf09542ab43bb934e258a11ec23d0775236e0da88da86b3108c1ac414f885225ca077c3b901dd05360a782870299068e0be89c4833306640d149af833626ba4fac41913e926de21989b693b309dc4ec49cd84ee27324bfc43312fd126e1be849a83930cbc0e44573809215ca25ec26d0979132e08584ca93db0a0414381ea91b70c6c04b88db13d90d661ac82a293ef06dc0d349f58312047a2abc22f03ee155a4f9c17d02c127c626e84c493df0d9419c430186020b6a4f6c1b508cd27ae1a5833693d3147404d497b87c225ea4f3c16f0229279617282d893c70aac18f82ac93c3093c0db818a9217242c14f49df85b20c7416d49dd899a130a4b8c2bf12e1276e19d80bc93b30fd427449c5883227124cec31d13220ce44ce833693af101c14682cb0541275626e8902920f0ad409e890682b716dc21c815a93a70f8413281008a6f083c1038134811b0ad429b408b81160004046493d85be24f24e8c0370062273e1bd832d080927361fa8108830f0e041bc82aa8307061c0c18288890b092c24245c3801e10b42e1481f85be207a4e5c30105ad25f61be84aa804304e401043c982c60004099840d023d05ee0bd83c888b311640be81628793058c0b283c912f912f61f384bd09d1248e1f1892293870b7c14649bf841607aa4bec17b12fa26fc4e18122939306340b149c5800205940b1811f0246270411f89c4938708fc4e149c7885611824e2c269138706e414449c18246083c08f4147828e04824dfc17b12fa083c091499f8026267a4dcc1451371068e007842d034604da4dec893056a22224ddc3c5080926e608f8247024126de00982ac936b1284252837d096526a615a828c92c710cc4b148b987ca0fac19c4199808a0664007842d135222e24d9c1670482058a4d8c19b02c526be216846492470dec49149a78866004c4d349ad841a25cc25949ab83ce0a224d3c133134e059a4d4c133134f058c133820913412696135810893470fcc1fa8464934306fc1208288933f10cc154499d86f2266e1f58404933310a426e849e932f0e8c16c44af88ba01f422f449b893612ba4cac37d096103be02980ee93270b9416b41c9839202aa4b7c19b12dd0f2601f816304d205921e1c3c307920cda4c8c3bf078a0cda4c7c06500c60704054498d869202f405b821101ad05de0bb81629317058c099813702ee08241444989874e039a2dac4bf01c613022b9c22902c903ce07985730a3b13cc28e44b78b6a12da4c3c4750b5914de1ac81e50a6d) (ReplayFast.packedGroup 6 0xc4c1d981cd070e1dac397873b0e8e1d8413183dd0e790e1e1d98313070e0a7439587630e6e1d0c11a81a904021cc21c3c28b115d07361d9828b06261b1c36686c30da61b1436883dd035208d4131829d0b32156c42b858f039a0d0212dc2170902086425884ab12ce07d423b84cf080a0e1c18983cf0d9216041e7825b0ed21ce43a2872d046a06a41f0855a8d930dc41ba86ce87c30ecc3ae874b07c616241f04387879e096c3ac87410e6a1d5c39487490ebe0dc418881a9046a16242ad875b07c61d72161c42909020e1c21f842b0585048e2148219081a071c220842d0245120e241843f0e9d120e21482170d9212043a9837304320ecc2288441089e114c39344818902272210cc213090612b210bc38b043212c2091c2170246052a393c7270ea21d54399873f0d920f7418782630e7b06a410086ba8e63098c1ec855a84b71cc412f825b0e79165e18985818766165a171c3b306e2166c2c082e28d7708d42ad46af8fc61abc35d47e3803a006438547678ed2049c3f1475d8eba0ebc1d987668ebb1d741d687589333084c24181dc93070fb448048e1864e1012246c4150919126e4cc814f11c6126c47044cb8846260a0a8c1db0996244c0a8848a8937103c206849b135929e607b80b486ab0d841aa40f5835e03d2199c17b0856000415383c505ad0b4627184c0853f09fc141822a851f0ad44eb829f05a20d5c1c78333051d11f61d0898e86070c0c23e48d38646234a273c4e703d226d227ec98b04e603920f3c4310286079c0984389835a08d413d42eb87120e1420183ff12320baa264c4c909fa0cfa27dc23f09f529de1f2831d080929d60ba828904da09d40b34a7384fa0a140d34a578852295a4ffc2f3054127061ae8404925b0fbc49648d380fa27fa0acc16f02b107b610381ed04fa0772172c9c10326058a169c2d305ca234a538c2df0b610d4614a8297063a0d42537c0bb040e286650c80ba94db039c4d280e894d703dc2ca8a03123929a62308a410b8d299e532840a89db0bcc2764a658ada158c151835712b60a3a531c285050e077216cc3a505b20ce2156c2ad067129861a6894894bb0d3c4a442d9874a012c16c49e986fe02da03bc0f700ed0b6616c833681eb03d402889e894b725a40c54a5789ba117a014c32d005202a21ebc31107ad164e1f68592948309d427449e1888e27842254a2b86f61012514c245051128561a783348b2f0dc41458596941f120425949e58876104a12bc2570201274e10c838b01ad0f161e2832508090c5618a846687af0f5c520459384da164a4dbc31b136d264e10080d093230dfc202498f86c60ce24c5c23f128f09a414449218336059c2168a1d04ce262a0a2c0490289247650a80b685a7264c20b89e505a62482406c10d123a20343fe491d8d4e17da2e8c3871239139640584a99322283c2e840318952202c0188947005e000c2088217041a086401b8387131e10142728363094920360f2880c8cf719ec2fb49038b9e14a44e9463387de290a018c4a90432085c405800300620cb401b44a99456251c2548a5d095514261f6845c895328a410b82190be6042c087820d03ea0a0c14384a90c66295c191831f06420c7418685d70c5e18dc52a8375036a1422319ca5b0952085c017820d043218cc24c890306c61012481c32f1205296e10b8a2900060864018880a8c6718cc2f94a29842e08642f9820d1452296c5308a630656240c24c863294c717cc52d8003081e1044154862f0036175c19482951379298652e8947095528a652e894709560864106821714ba00bc20285f30c5628a41f78a5f8186184a514c02f080a104451484a494bb085c10c85f3041a0df43194a578be600bc52b840494b70c8c18f85d714b3006c3174a5787e60fac35345098316013c2844a55881e112a529c8b9080926ee2eb89bb0c5d291e4058a2b821a042c509c855027a21aa507c01d0bf126ee00d880a9323006400f85e2928f084c10c8a12928b0fb425f48f9937a202a47ac62b003e198a319c62b018e18ca353c6a70cd6030c30f46a7818a031c30b46a180fa22c2348c3eb07da1192341c44d080919ee2f981270be90f863b283b30eb50bd6086810b05e90f6e1ed83e10d39197608681f08c1f001408782691375182e1a383348c0f0de44a4457f8372069a28fc02f00061044155895507d611f617c8404889b291c19a4401870225121e8c6a70d2211f432e43c3848a08aa017c3c3005d0eae085810f037e0eaa1e6c10b021e0eae120818a80cb0854002806500c606fc01688f485eb08540a542c587a208f618782c905e900be0178349017900be4c8802e81fb0014087823f146100be07e802f081e11320f9c27b0a3e03c207ec3c1128d014e02880530c7900be07e84cf005d03f612383490216043c47582870422283c0c5402f869207cc11e802f079a0efc307402f848e0d24207847714560eac0028299141603f403180b70c16182401782c50c0d08f61238349081e11dc51583ab000a03b405b823d0d421a441df88f90d06282c031802f0cf60b161b8828b05c60d042c7857e805f10041ff802f0589282e207810b021e282a11ec23d1457091c087804f0216062c0e1828703ba133c2078991088d282e22381c30315249e0a5820f124d278e00f880a936f06d404c4985869a2612479c433136e))) (q (ReplayFast.packedGroup 6 0x3740db8a56835703fc1ab86a7019a17da091c36f024506a61df8a3481bb142c0bf8415099a11241938487091a084c06e836b0352240427084b1080a125c0178412835303740bf8415099a1124193836b077e0e7a06ec1a902fe10542668449064e121c06e83bf018b031420240dd891a076420a84cd0892121c109890113ba09b406e41a98352138448041a987f610542668487091a084c23b84b507c606a40a784b083531a3434d863f04760ed42644173885e0d941534161874210120abc1e91355054e48e8334807f106401f413f83b602f2093c0f70e9901fe0878049045225b400380eb00fe049a076c8cd0abe017414880ed13b5049e139893282470c642ac411d82a6052a089c47f09e90376236828881a3092c4cc40c586fa0cd200cc019017302e44e280b90062283c19a40b9806200bc1be8a0f0d0500e60e3814a8033279420684290432120409182c3018a074c228843f0882113c229842b085a0a4c08e801901ba080c1ba801f024e00e405c877b0f021dfc0d5877c81730864240813f003e080c1ba84810432085c05c80d10a22145428985190b1a15c408987970f3a1e8414583b305720d0414e847712fa1e8a089c1cd045e044c0ab87830f0a0c4c1d9838682af055c3c88313076616641e980e10f35055e188838707660eb4070879482271e4c3cc878706260e1c1d780e10f3d00e60938219090204fc00f8375040605cc0898235109a1fec01c8157035207320abc4810ece1fbc1068995095a1fc4268829d0512099c0b087e502ae21420b9c01f06ea080c2408219042e05cc3e787dd0faa0c4c13183dd0172034428b851304f6166411883af0f8603843ed4173803e0dd410184810432085c0b985110a2a144c28c858d0ae202e40e481cd0462073c3e687bf06220e1c1d680e10fa1073e18983b3070e16643e083d301c21f5a0e4c7d30fb20a2c1d982b906820a7423b897d0fbd05ce00f83751251049e10c8481027e007c1ba8203024e05cc3d687ab0f4e1ea40d5c313039106a628980d082e7007c1ba82030902044c3fd80390f6e1ef43dc831307ba034428b85130712166412c83af07721ebc3dd80e10e4500e610b8039046a044c13c85110a8e0cf40b9412786ea049a09fc01f06ea06b40d581278eea1dc43b9876d0eee09e418983b30a320e1a06ec21701ba06b40d586d481bb120410c821701ba1bc437286f30dda1b54377837103fe0c4c1d983dd0d760b8c12f825900ae1b9c37486c1041a23f206ec4810432085c06e8171027e044c36e81270dc104fe37d813f0ded05c642c87fb056a216a09fc3130516216409381130dfa1be41ee82e3009e015405586aa824f0ecc18983710dae1b8c36f81ff04c60f742cb81cf0ab503762408219042e00e409386d70dba1b8437186df03fe0c4c1b883b304c60f74171855b009e08dc11780a70d7e1b6400480dc824f120410c8217024e1bec37e86f70df20c4c1ee82e3067a00e2093c21703fe08d4089884d024e06a409f871d0e061c54131820d122e154c4ca858b0a8e05c438d41a9824e044c11a81ff042e1c4c387870104c608341008553132a153c2a3871102e30f5c0c78170827f0dc410b831305160ecc42b813f0e0a1c64106829d132a1c7a09fc2630e62156c1e783dd0e2e0df41b4401982461034214821903a6110408e82c3090210fc1498453089e114406282170842131c00c801704b607fc0e881a90dd61b6c385870d0e121c1c11a811307660f741878263042e07342ad853906d604fc4b381270dfd07460d681ab0edd06a610b82190902005c12d81ff03521f9c3c487e90f6209e411a8513039906a610b82190902005c12d81ff03a209e428981a90f661fac3c58235039906a613c851907660dcc18781a9070e1ed20d4c2790a2a14ec1b981ff05c20e1c3c78113035204fc23b8127095a08343f0438787ba0fe20e8c0390f1a074419ec04f014e0bde004803685c3146413c87ed0f1a098c528427986e6264a12dc7c90dea1f2c3e387c506e6080c18781c987ba0ecc1fc851901a1006612d87c90dea1e943e587790f8e1f141b982030356098c18783dd0766136c2ac83f90ab6166c2cf857d0a1e08c42c385cf09b211d400c86b503922494027806705c208f416584b70b5100660d5801912b9096e1c382f704f206b412d42798f1a1ac43c7876f0f161e241b9801900da0c3c1ee83b304f1096e11a811310b21fec0ff86af0032096c1b986bd0d661ae435b833d04c60c3c1ee855a85ef0724492804f00ce0bdc0d681d085ef1e343c7876f0f161e241b98263061e0f741d984db0ab2166c2cf857d0b0e173c17082f709b20b2c1ac856d099507460ff8235022605cc2a4854d03a10e1e0ff86eb0db61c3438487070356098c11a8113070e1ab40e4804f02e6151c2a94387861e06ac0ff806d00aa26e41c441a983fe08d408981a884b707fc00c86bd0d661ac41318235022623b2100c1ff0e261b7437682630711074e2148481050e265419a41cd84c615520d4c1d31325031623684290902048c161848304321034228843f0882113c229842b0526047412d837d018a1da439c87450e5a1d940d482350b121d2c1068a44818b085c24086c9043207343a087350d961d5c394875f0eb608040d48311046a1cc42c483b70e921c8410680c504a21c941388288839b) (q (ReplayFast.packedGroup 6 0x25640858411038628641bc81d107d60fb403481cd128e11920e8c9590822147c1b484dd136907361b8824500d1070e018821a81bb2564017810b0822037413f84e304de099c260845f08ca01a4190833c81bb25640e189df01ba02ea0e1c003021a26fc01b40dd92b20de408688fb016a03740f880050746017c4ac802f081e104424e8363080a11ac07b845d0796112a06ec40f130902ce4ac810d0216298c10381ed09f6077424e824b0981026e01a89d106462642034c95907c628b202fc959005e1044034805f123e0dec196840507da026c1b8409d8c2e199c037864280bf070c034805f000602cc04e8213006e083c05a409d838601a405980a3013a2564017841106fe10141f5837101ba110423041c1880a06de1f58508816702cc03488d301ba070c04f805f12b200bc0db844108ae0dc425f8405146e27a20dbc1c300d2027c02f8959005e104425783ed036d02ce03480b3038601a402f808912b200bc00180050452023c1f581b7880a06ce1bc89e88167070420889250b7602a2034c00312b201a41bd80b281bb0434087841113ee0744271809b88821172034c1cd088202244ac802f00060434002810b021e104403481bf029609fc14e891f05f101a60e68441011200bc001810d000a043c2088069012e27dc100845e812f021c18481ac80d301a40e684410386013c0448959005e000c20884b504a609fc271845f08ba1334222826904de247c1f584b3098a00d428f8405061a0cc406e81e90362025c2e684f30b5e026c0d9801d0cf1025e4bd84d70c46124430b4069839a11040e1804f021a042c08785d70c6e06d403481b7099a1114318831511b616bc03389f7116215d413488eb053101a631b831b036a022430984b50c4e01a404b85050b92148c1b684b90c6a0f54130436d92f618e20e6c02f06e210142358371039a070a17cc08713ee1182111c2f906d1073620782e7088d070e044802f00060434002810f0822070c221844506e207341118405042e021c23081d113ed088e0e681c3088a0db4001895901670dfc05941cd8216043c0e08a39039a0934123822286db25641bd836c86bf0d7c202437192b20f8c4a241cd8386111401781c106520f340e6840486db2564017832512462514202434185a2202a111c95906f202f20e1c10f0216088c22081c314160f3412682470986256419880bc80db01b430e85e700d2192a19ec405078e09c61bf8a188447042c0878411081e111c1278a5b050e278411182018112001425d84b901d502261d38088832f10141bf8200811302244e681968403029c05281c513a106ee086810f0375065e044895914121312044c9590c0e022403c895907de00bc12d8404811309c44ac83ef005e1044044819706fe10141008341067a27e41b44201821625640cb808906fe0db42da80d10062080450780bc86db0fbc13b836d09320da21b6c3ef005e101419e81088603000c05940c792b200bc20784cd018e05fc224837911c10b0628d80f0854f000c101c03305c1065e0018089016700cc272810d000600cc085814d040502264ac83ef005e247c0448281032e0422044c95907de00bc1bd8405064a0cac48f8003081e0014208830106d20b041a0808904e611740598593088d02ce4a483a7021a042c0a68271000a130c0748481054e0a2405780b304350d064ac83ef139a26944ab430192b20fbc017837b06021012138c959021a07c424e820104e207ac105820701690cf6001841105f60aa2188c05110590b86086810b0299088e208822308bd0a9e12882a6844711040e182230981065e00180050822065c4a842d18952175c52c85f28587043408589bd142618ba101c9bb0be5014e1a2840480a30144029863c8403036c06c84c480af015c100869880af080c34e84910cd5014e02880530c010146161805100ad0b0e2e980550c110a66315862d0aae18a206ec40f053217942f180dd0bd10a9e06d82a680af1794029c05300ae1762079c05301e500b6086810b038a00b40a442b9809e236a14ec003021a042c14e42a781b2130a14ec21500660532149c1b908c109e6086810f08220c8c0dd846084c708f41d7893684b70bf4001800508220224197846080db096c30a806d0ba9096e037806b0bb50926018824884b3000c197832b00690926086810b007108ee04f89e08453000c00280850646023a10cc3b1075e182210bc40f063a0c8422341bb8376069a109c003021a042c42541ab83561a9c2f8420d881e042c124891103b9080e24784930cdd080635484950cd907fe197845c83930db40e4867683d3103c14a86850cfa1a4c06ec28b01b907661338a3c83a70c8c01a41cf821628420e4c37106de1a320d6c2fd080905c60d68550823b081c51e40dd821604340b88811027a21ba063c4cd091a1054243821301ba091c0e4844303860a240e881d304da240427d81cf07ca0c8422885a108262454001802f080a17441c5837d023a00dc15588f90cc619dc06385f8839f03740e48415091a091c26684870426070c14481d1039d074e26682d083a309d413484c0839f105426684870392123406e82470426070c14484e308ca10a452241b3836611a20e6c4c307ce13020e4c48d082a133424381c90b220cd20e4c4cd082a123406e8247090e084c0e4828909be13044c58a568393) (ReplayFast.packedGroup 6 0xfac20182fb06d1026e00d818d012f0fac017825b1381020e183807d8586202a00dc07d0036020c0d685f505c2191c001810d000a07a400f87fe811303cc0ec408380fa020c04085f50c2a030c04486428107005c03e806707d600bc1bf8097080a19140448321063a0c8c321864f0c92176c0da89b70a0e13cc46f855701de190405686028037006c1f5835705da00bc00188d70272026c1ab82ed0036235c495807d0c8e06b42fa808300f60af2041c01f03f2019c00c8003000a043c04285db02060c640d880990a1a0784407880104f608b410f822b0c8901f600d835705da000c03e808311ae04e401a81ad09c9020e03e810d010606b417082d10ff906b61f5802f035903ce00c810f053d025e03383eb003200bc001810f06fe10140478321063a0c8c08180e301b2193c01a85db045619343018219042a268411680f2810700bc0018005010601f4019837f012d08a61418a3c80370434114801b13da028404482a506460a62152c10d03e20fac01789c0811304344f680a10006042c044803681430fac0178003021a042c1bf89df04161014050897680370fac017801b035b0dfc0d6401b8452000c15286430cc617dc03e80330bbe006c40942a5854a01f403d85f5057b030c30a42a5800600cc14cc80705c20b42114c02f06b60c12047c02f000600140478229133506ae35381ab0bf50a5e1f3846484e32594202426f821a043c4f6857484cb10b40868972810301ec040803284c7106c42483c113d5097615f8918836f0aec14b417f86ce0d7a0bdc52101e1050e21889ef06ca05fc19a40dd82860bfc215896101ba000416d839d066206da0a1c14305fe10ac0bd83fd04c625540b9800104ba0b5a131c3fd02860bfc215832b08c2171c19a8365148105ee19b839d072e267420240dd85fe10ac154817b06c20cc406e82d484bb0c9c534424b90ee21040c7886482870bfc1d441418282050c144411582de14c4277401d82de0b7c0ac85430a7a13fc2b188cf00b60a3400e81148157029c17b80aa82ff004c0bf421b801a086a11ec437086a208a025c04b074508d61ab838f0549088e00c88e284370d941564205893613744ea835d140e11ac1cc42018b5605620ffc52f0a6a04a20fdc2df0b46279a0d4c37f035107be1348a2883db0ca40d441e98c4e001a080c3df0201010e021808e83bb01dc46a41d1884a14cc0f141cf807a25d20e4c01308660aa44d382aa826f0af41ad82aa826704dc0998a23050207ba0a9c1530179067600c842b12e5061e1c0819c82ff0ef40c3817e838f0a0427e41c186a6237203fc3a700fd06de17f833282f305e453a4077807a01da0b8c33b02e106464d9892082ff004c4794177867607220a6c42b127504861df8a7681bb0e041e240c7883a048205fc3c90a7d02ce0c8817680d3042c0d1800680bf07ec102866c80330064034805f07f6031a034c01900be05fc059801912b200bc03440b392b200bc20881c107fa006402f80c680d30c9c20281a91305006600c8959021a042c05f806906fa08044f680898412052a034c0dd0166006404481b900d1037605f80b30032256420883eb036e1194124812f040102fe059801901122564086810b021e104425a81cf017e01a40dc83cf07d60f8c1b881b708ca071c13481a7087e03740a540bf92b20dec1bf80b30032000c086810b0822053405f845d042600cc350845e817f043400c810b12b205341bc81c7124d02ce00c808912b200bc1f684e309ba02cc1438215041e02fc2028379017502ce4ac84dd00320fb4059837f06f6070e10982e082e3070c1e884790cb502ce0178411080a05c405941cf806224d20e6c379066d06e60178003000a104420281cd0436043408781b8839b0bf40ff8096837309a42bf406980d200bc0f6840482e311bc0dc822308c102fe201802f00060434002810f03d2147c1b440b3821a042c0a5401992b2042c0018089003202cc05f81dd0496073c26184c109ba07341bf827d02e2298c017810d000a043c0f481d0839b0cc450c40bf803205c408580b314c602244ac802f00060434002810f04fe00c4108820113a207a40e68235017e17da11aca47018617ca0e6c1cd0c2507a648f837b139e10141b480870656069c4e341cd842217c44f1861882e3042c531808912b204340878411096a0f3c1f583e307da0dc403481b708ca03444c58269034e10fc06ec067046a186c342890312f5006602f808912b200bc086810f082212d406e891f03d20ff41e783e307da0dc403481cd036e119413481bd087e0a240d3801903ea019c11a81710ca908d612e82350202149c29485870b9e1364345823d0d45097630e8621075e08f416483950b0908d6132825d0d161aa4351866f061e098c10583770bfd05c630d863d0d0a18c411a826502e107a64ac80dd06f600bc02f840f080a0c94195844a838711fc1e840dd838611b406e81c3050e25640178411036e10144ac810b06f209c206ec1c3050e03741fe840303a1070e06e895903860dfc0f48283039a0742130c003006a0964129c0a104f1086e22f832108c907a606e81e9038507b602f840f082211ac22e831d089507a64ac837f0a3e07a4018820106d207b4057844c840310444fc41ed8112256400283e301cd07a64ac841103a20a241f583ed00d209a423241c381ba)))) (q (q (ReplayFast.packedGroup 6 0x183c50d402d803200bc05a805f080a01ac01680fd04da041c1f1809680d700144cb405f868e02da029c0b900f6014c02f802f080a0064274841106ba01ac251822909a501ae200835d12ca0d141c6405f87ea0f9c03e4053805e017c029806b07de026c202406b866a014e02f806b003212140178a43080a014c1c284d304a202d2029c02f00a501ae1f783c680bf01ec04080b9003200bc207800501ca09442698085080a02841e3848b023a00bc00c80050102039412884d301420dfc1b58477003602a402f809d015601ac34484910d1501ae00d810d021e1044035806700de020c50081a68157188c248862480d7095408084f700d5027633984910ce901ae03580c30bf901ae0fe84a680bf00bc00c80050102039412884d308ee006c33385f70cda1984337861707ba017c03582570a4a13c4253406b8c2e006c333806700d602740dd85de8153104425088a48143104424f865d12ca06aa042c07b074201f2040c019021e0f0a03ec019000a043c07380eb04a208aa03dc0b9003600bc002841104fe0a0403d807d010210140478085012f0434208849f03e206aa047c00507ce09b4075408587c603ac0f784648107194c32884910c850206017801904fa134c1a2807b0502285c2008081014e042c086827f0502000c01981490681020603e801b00060694021407d803609dc2088a0480f700bc03d810704e101ee05c807b050209fc00d8005082202bc07281ef143501ee017801904fa134c13f801b081e0014208848b015a071c50d80e480cb2784230401f82e2007c32b405585020a14115402d8032043c11f822a803f05c41e8847b0d1d006e00d831f005e294c200801b803601ec040807d042a00b4042801f00ca0eac041808f0cee17ac34e867f0c7e0c5c02a83e501c6038430f860d07b6172c1b581b880ab085401685eb0cfe015418b869507a60ebc171868d11ce02bc00b80f50c19023e047866f0672038c0668624811f0eac20884a5042a00b4047849506720384188408f87b2198c2ef86650c760dbc18980550b960b8c054408380fa007c03d8215003200bc08680050216043c18e808f080a04841f980e70486020c1154065805e019418e808f080a04841f98a2e811f259403d406580f6019403e401f80f601f400f808f00cb03dc032401f803e01ec017831d04e1023e00d895b011e021404b80cb0cc9025e047807b00fa08540168081012e178c2f785e10bd20dbc18983d9016202bc2ee85d3045e0ee41604097803e021403d8081005e028433786930cea0e1405880af04aa101432f8611064207dc11783b9012e1a92050c08f010a01ec05083b9019602a633480af0c09028604783d9010a01ec05086630cd2048c05788df01de1812050c0cb011f007c040801b08220214252807b00fa0854016802f0bd619ac34e867f0ce2097c047868d070a02c42028659015e0c840fb822f0c1a1a5c1dc8097836a07ca047c5eb0cee0c6433f840f052a042c087817707660a2c047863f037e046c0c5824d049e196430681130d35023e00c810d00aa06bc1188831103620cc26a81de810b01f40408411003604340f8812f093e092422f407d8036104403d896500060aac207808501ae03cc00f835100f9021603d8965003200bc0018005021e00d4191840507ca0fcc00f80e7048608ac07b82810612029a040c07b12ca006c03d83f10102021413f802f000610140e980d6810b006404288d9041628f2042c02f0716274c130840481030fc403d801b003200bc0868215010223c41c5808503d62362042c10d0216020e140814a8103020c03d801b000a020413b80e5015e0cd2040c07b042a020c00c845b07e2006c086800503d6236412d8109010202bc072408380f6085400c840f021e09b44d0845504560914224407b80f6020c04283230539021600d88b9005e182c2024083838601ee00d833500f6022400f8097000600dc0178085080a0d0c041407b812e006c047807b0355025e001803706021044001801b05560064002810f064602a414082850456007c1858109074a03aa00fc00507ca0fcc075401b805e000c1f5801b003e10141bf8379012e285c0cb4097805e0fac00f840506fe0c02047c2d1000600d4405401f803e0c8c1f5801b08060c8418e8301000600d4207810b021e035c13f8287050603cc08481cf0316112a00fc40f07d600bc086810b003e0dfc10a840506420c740a581bf0895020618e83210216043c04080f901ee28ec52a4081821602f40688216803f0fac0178003003e10141918202803f006c1f5802f0006100c1bc8a17032e080a00dc10d0216006c0c6801f03e227b4050809704120524040835d011d025e086801f03e227b405083eb005e2704042c003006e0c8c1a0401f803e02141f5802f05fa10141bf8212803f202c20782e1035a025c00d818d134e00bc16881b1064601ec0bf80ab14be007c0618618815704342fc867b10de0ad4439409787d600bc081840506fe025c17080ab1016076452385f283b30b840d88a4714bd06c647a85f6815700bc1f58103080a0de404dc33701b606ca04bc02f07d6040c202837f0426021600d818d07d600bc0018085012e040c202837f06f200dc10780ba810b06b4143801b031a0fac0178003000a0b8404d8103080a0de40d98a170156021406d83368207) (q (ReplayFast.packedGroup 6 0x2202006c86b001a10cc0098a61129202240218889067621f4414843905be0a442b2811512d2215200dc475111d0036435800d108e044400d8889083e00da00dc4190026010c41482df086604d4405801b01260294157828d127a15840b484f90042047a052c97f133e0d6c1814037802610cc09b803703920d3415d801b13fa0cd2050c439086a218a04ec0311031025621c843511010236046847308e222b2046c8a908ea22aa03fc2df1281006e1ff801a80fb00f4513401d8862007203cc27f038d00ee20e8150803b09fc273400d801a21ac0a2887c803703ec4c6400d90aa00340a1886a801b10ac00d800d003a25c409b825d029a0d5200ec00d008610e400e840910d620a444482df012a16fc100401d801a10e44358829114a229c08a8986803710ac01d801b10d610e40098829114a229c0998475031a22dc0ac401b9016007401d84210872006c414886b02de004c09985b9141a06540d08289069a082c537401d9112108401d882910d6007400980788077010c009886a8073027403e803b00fe026c09e808d0072229203ec07d013b2984444407d80fa05bc01d807f0096226c16f890700da202a03ec08910f900ee03f804b1126226c01d8829011221f421c89cb14c2297445288891146109403e409b9052014c4054097839e01d40934095887207ea047c8b3119e04a200bc049002d020e07b803d074e25644c48a090b3901fe423808f12b201fc4ac8357074e21f40c784390106272c4f88893043a0bcc49580c902b9020e43e8439114a109404a88a308e2169c4598082812b067426680071202224c227822705ba28fa047c04b1135022603f8958810f105c4c240398072088a042c2df13f5020e43e812d114900260048004810301140cf816280fb11c4018406f856a24c403782a080f30634099406f8ad60cec2bb894e8007000c0ee406d800625e2035c003121d019600180de80bf000c486403b800600ea02bc003029d015600188e280a7000c45d4051800623fa021c00311a900e600184dd093600e41ab835d05da235c021818d14ad010e21d8321073212fa01cc003040900de0068971057e269c154401b8036250a01ac00311c900ce0e580ce80630b7c4a6402f827a04aa016c2831189007e001841280370d941b0835b08360d2c13181b7080900660ea8146802f000c2de4007800625ca002c0070007000c0178019000a0c941948035064e006c208829300320014001802f064a0ca401982f5006900160028411003600b4230845d04ea00bc1298018800b104400d802d08c2117413a800505ae007c001840f021a042c087803713ee019c04389e10062018c06d80170bce17b4164889a802f006c0018005021a1044016846108ba09d4087803713ee021c085840f13c2018c06d801f00ce00c4017801700320c3404a88db0a0a1a1c34f8583058900de52a802d805a00ba00fc02f0032006c001810d02161044016801f064a0ca40198035042a0a4c0a5401f806e013c00f840f0216043c4f08648806f013c00d840f0216043c20882dd00c900be00c846b05c200ba018c68111b61792017c01b0822117423082750032103c085810f005e0ca411d8278805f00bc00c840301ae07d407982110416291c00c830d0c6e175c315862d0c5206d412a822f0b8100be017880b0822006c2308019021e117413a810d13ee103c1688325089500be523801900ce006c2088461061a18dc2eb81b5005e026428685b308cd00be2eb86370032103c085810f05a20c9415c89e0805b0064001810d02160cac19782590066085401c401f831a006400d841108d6118200cc043003e00b400d802f021a043c20880d301aa101401b8a7300320fd4139845d037a0a2200cc10d003e043c01b8a73005e010c01680d5080a00c400d801907420fda01bc02f008600b406a8405003610440028051006e0a5c0734037805e010c01680d5006e1012028c02f008600b406a840501f2014406c83e900dd014600d841108ca006600c8005021e023c1f38904808700b40178043070a10141c280af01ae03cc0354043866a00c6017802d06fe10141f7800507c603ac00d841107da00643078464803f00b400d8019005e000c002801f06fe10141f783e30086183c075401f803e00b4017800512ca101408283a101d5007e02a803101e600b4029801b003200bc2078005021e104404484a300be119402b8269131608ac2448243048201b4071810500f20b6c202874d070a0bac00f8051106d01b600c801b0822015404484a300be1194016802f0c1e25940b0405f8036006400189d9097a183c0214055805a006c00c802f00060e2c20281050086183c017802d07160582018c019021e0152016c02d005e017c016803107f611f4258405f880a0e0c01783370742031201bc411134500b6029802f081e042c016805f01b600dc03684870176286410381ab07c628aa036c037005a017c06d8a37030e025a01bc02d00be036c07b80530036000c002841100fa00dc040808705a21fe403688b1041a02ec51b826f09462032040c01b000602944af804280fb00b402f80db01ee014c00d8003081e042c15381c5014e010c03e8a37090e02ec1078a1880fb04bc0d5405f80be00bc037840500f70734305406f800a18cc075405f805a03e400d8019021e104406c80e10456) (ReplayFast.packedGroup 6 0x10b422c89ae806b013429b4029811200a2019c199000500a6014800d006600e401a8029001a02cc019c2d9005d00a60198029009e0884001404f949e00a2019c029009e10e4019880080a305040c181d6809f00a440a8033885a00cc0074041949e003a019c419026900a643082d9087221d2013c4070a5601442ae401b800e005e44982d9018a00dc00b801b004e00a44234027884e009c49784ed0169009e04e88448037031401b8427002e019c038805d00da109c03880670fea006c4044017802e009c0198169142a246c07b893f024e06cc0f640338066005c0138037069e16540e588c3108d00ce00b8047004d005e0628037004e005c1d2891a802f11dc01c891b071e20a40198057002d00ce0b788c701b6056c52482b3076e08cc0bd833e804f031401b8039004e016c019804f008203dc1d280a8809f01040aa806b015d00ce21385a5119e20a40b78119039614ac16e80ec805300f40194027818a00dc213805b0b4a233c2058029004e013c01e803301350176027809a8053109c2d288cf0052209c0b7892f127221140368808805300a400d88288053109c2d388b30b52150420585790a0615b40c7892f05e600a44ff82cd0a8a078c525816d02d601cc1d783d505660ac412a81f90ab5016e01b805580720082023c0f700da02aa01bc00d10a900ce07b84270b5215042058503031e24bc2a28169043a01840e78091006d00ae03a809f02c2039a013c13d056a00cc08b401b884e1694467840b0af213fc0b7852d13020b7c02d805d059e24e408c813b05de02641d882370a3a03c200cc01b0031007e03688048033015c446401385be0bcc484400d80b2007c0098087004e00640064013883a004a00cc88f08e6222a006c419001a0124034400d810e009c43b8087004e0064443801f111e10d400688bd00da210200cc00d003200ac1dd80848057021c013800d00d6210400f888f00be21da013c4190056003402189f50312009c093402b80560eec06e800c8057004c015801f016d00ae00f82d9005e003403680070056210c45e88788057003403682d90026023400f802f0816158c2bc802b107a032440c402b881615e44b1881f0599004e1a781db1226246c06781c1017600ac032400d80b2004c066800d0026007c023802e801b044403b841f010e049400680771116007c4478473100a001c44285a70ad2015444689bd06b101de20c800711260494006801f016e01c44054047874a011a009c419002501be00385c5112d004e0928013000e0292009c007010e004c0378427110901be009801f010e049443b888f1082092c21b80c70126222a02fc4371179005600380de8027004c0218125000e0052009c125001a001c00f805f00b200bc0468013017a211c092800d003e0bcc45e80d100ed0166003807e8027004c003805900de034a06fc015008502f644a88991086024e23988bc811b007c01780bd01190166009883f1042220c40182df0126232c45a85ad08160e441c982f10a02158c4688059138608e415b80f081a7004c3fb80d30fe501be15a806f08160bcc2b189c3102d017e003805e81bb006404240a58092029206dc43905be13ac16740d981ee00f4518859c81a70bcc4c0401f8832007c52e8223114a11c4451401f8096007a065c00710f1007e20c801f0112032a068c2df1212202a067c34f027d033602280688197001c449889b10fa031421c8963081601c42b185790192026e04d884681930b7c4a585b6818b021c44440b3809600e4429408d811a21ea02fc01500bd029600a8004812b1a441b4408d917a2112042c19300920b940b38175044a0a2203fc4271125003e0078002806b10e4427402985e6232200eca6b0669004611e8011087220d2005c3e90211000e42a8847006a000c00580a71406007403f808504ca02e40178029113602cc04a80a48053023403b8013005202f2059c89b05e626044144095905200a443e4085806a222203fca03001602244a4833b111210b4414887d113610e40424077905611cc417401d8016017a001c847014e00d406182f3085a099444480c510160ad403b853100fe01bc2d88a7108460b7404a80a500aa20a400e80f7127e000c016843d08ba27340e74095809225bc059882c80ff0ad42038435012a28844b7856700fe20ba062c29b12b225241ab833b11f2242a061c2d9113502ce21680b302ca26c40cd815702d222fc09840bd913a11cc45040b98092064205bc055011902d60b788268163285411a891a815f03dc1d280e901ce09ac01640ad942e25ac2ca40ab869e054a054c0e7125a29b200fc421003d029e0038892805310e42188085022a0cec2bd8029066d00d62168034802f005c44f4085822a0212052c423114900be04a802f10f500b6115823f005901de2b7857b0aca0a3a038c2b514cd014617682dd121100ee198836907de039a007c00f00a100de07f8070802308f44124007800e0044028402f887210dc4504029871e0b3a00bc4751141001e00380dd113500361a7803a800f2934003800d00722152003c42b000e10ac00b836500aa0cd419d89ef071e0ab4000821b006a229c44484351182292416e882900ee03dc49f806302e606140144017908e003442a808d114a229c21281e5086a00bc0e8880b002e21f2010c8a708e6228a009c87f08e6))) (q (q (ReplayFast.packedGroup 5 0x21ac00a800b017e1034003886b00160f244d9804f03360a240b381e7097a0ce403d8094802b0034000886b1362002c006800110d609fc0bc804e801b002c435801d00ce099c50e400b806621aa002c00d002e213a001c04301ee00f40028349068e000c0058063002a04141734015807a03dc021800506920d1c001800b00c61d3403681cf1312039c090808b02be09a4016400b807a00aa001c005068e0d2402180f7007a020c001800b002a018c01280a314f2101412383a10302036200ac00500160d1c00d8181010600541208a32802b00542ce401b868e03dc01e80e7002b0e84173400b807a00141a38349000e03dc00584050742263c01d83388007005401e80030a9600740c4828100f9002e0938329127d001601f8035003603dc50b80ab00160604002403f807e002e2ca8a170422010c07b803d0016049c49f804b0652039c0d483348017002c07b8152801725242ca824701b20e6c1d08a170086001c07b803d00a6009406a8063080a23dc193800b00f2011c0e7826d08c5002e115800a809703dc01e8127000a01d447780d7050226a2023c9cd08c500d62ca8a170422010c02380ad11d608fc04b4005807a049c0128004803700f405680f70b2a09f411f800a8023004400d40178022005a018c011016100be00884ec805300444634027802200c2011c0110b49002e074800b01c9007620c88e90306014408f40138b4e00460038011005e219c02d8011004e10e40654011804e00bc0148407006a0ad4009801105960a342b0856905460d5c00e8959014100760148035056a009c00882cb051a158427c84070ad20a8c0608023027210b42e189690005004601380350052101c48482df143e0cec00982c70096252400e80108097009c01789490141004e0448027086a00bc009803310d9004e025817d007e00d40138435058e00bc014840700b6020440e801300bd012e0be8572806b00d40078a4f006b009c21a802f006a021c43840358112009c21c802f010e217a013c035001e009a01ac41912a6009e013805d005e012c0324027804e016c02e4027806a0134017802705a62192013c02f0052009c003886680bb21a4017c08705b200dc01c802f0092018421b843500ba0b6444382d9005200dc20382b510f629940ff406185b200dc01c88a100ba0b6401b80390052101c03481ff0ada158c0308029056a275a034c2d9006e00e4017405d80d200dc01c805c80d310d416c80071121019e0cd89f2806b00d4019406590ba10dc4364061911e10d444340518832014202fc839086a20ea02ec007113100a606184350052229a02dc033034602e2027c0330336) (ReplayFast.packedGroup 2 0x246c004838f1126202c15a8029000620a2000c015010e000400980390031005e00080130072005c23b8020802f005400b8001002600e402b82e8802f00040098039000e005c44c8475144a01ba00bc0c3001a00c200ac00100aa004e01b80008017002c000400d80b20002005c023011e004a000c00d0002)) (q (ReplayFast.packedGroup 1 0x29c00080c3001a00bc0248009004e000a004c0c3001a0004024802f0026002c043801f1081000e009800d0016026a000c001002a005c02280c3000e) (ReplayFast.packedGroup 0 0xc0038001000a0104435400380060044000887c80070444007886a8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14404 : (runProg 6 (evenMask 217) (s14404,get4 s14404 0) p14404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h9 h25 h50 h52 h66 h75 h89 h105 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u16 := (R (R (R (R Z6509 u25 25) u52 52) u89 89) u116 116)
  have u80 := (R (R (R (R Z6510 u25 25) u52 52) u89 89) u116 116)
  have u64 := (R (R (R (R Z6511 u25 25) u52 52) u89 89) u116 116)
  have u128 := (R (R (R (R Z6512 u25 25) u52 52) u89 89) u116 116)
  have u11 := (R (R (R (R (R Z7347 u25 25) u52 52) u75 75) u89 89) u116 116)
  have u10 := (R u11 (R u9 (R u1 Z408 1) 9) 11)
  have u13 := (R u11 (R u9 (R u1 Z417 1) 9) 11)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u74 := (R (R (R (R (R Z7242 u10 10) u25 25) u52 52) u89 89) u116 116)
  have u77 := (R (R (R (R (R Z7438 u13 13) u25 25) u52 52) u89 89) u116 116)
  have good : Claims4 f s14404 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6818 u25 25) u89 89),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1425 32),(R u112 Z2478 112),Z4130⟩,⟨⟨Z344,(R (R Z7642 u25 25) u89 89),Z344,Z344⟩,(R u96 Z1645 96),Z2984,Z4606⟩,⟨(R (R Z748 u13 13) u16 16),(R u119 Z2019 119),Z3380,Z4993⟩,⟨(R u118 Z1131 118),(R u112 Z2279 112),Z3675,Z5442⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6973,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u77 Z1500 77),Z2575,Z4234⟩,⟨⟨Z386,(R (R Z7711 u25 25) u89 89),Z386,Z386⟩,(R (R Z1788 u3 3) u33 33),(R Z3047 u121 121),Z4702⟩,⟨(R Z933 u66 66),(R u112 Z2064 112),Z3458,Z5079⟩,⟨(R u119 Z1192 119),(R u105 (R u77 Z2334 77) 105),Z3763,Z5493⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7118 u25 25) u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1547 96),(R u118 Z2775 118),Z4370⟩,⟨(R u11 (R u9 Z516 9) 11),Z1851,(R (R Z3153 u117 117) u121 121),Z4907⟩,⟨Z1016,(R Z2162 u10 10),Z3521,Z5343⟩,⟨(R u96 Z1241 96),(R u112 Z2377 112),Z3869,Z5600⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7572 u52 52) u116 116),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1580 32),(R u119 (R Z2836 u117 117) 119),Z4470⟩,⟨(R u77 Z654 77),(R Z1948 u54 54),(R u119 Z3251 119),Z4959⟩,⟨(R Z1090 u117 117),(R u105 Z2226 105),Z3633,Z5391⟩,⟨(R u11 Z1377 11),(R u48 Z2411 48),Z4006,Z5671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z6831 u25 25) u89 89),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1444 96),(R u49 Z2496 49),Z4154⟩,⟨⟨Z349,(R (R (R (R Z7691 u25 25) u52 52) u89 89) u116 116),Z349,Z349⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2994 u121 121),Z4638⟩,⟨(R (R Z775 u75 75) u80 80),(R u119 Z2023 119),Z3394,Z5013⟩,⟨(R u118 Z1140 118),(R u112 Z2286 112),Z3686,Z5464⟩⟩,⟨⟨⟨Z174,(R (R (R (R Z6986 u25 25) u52 52) u89 89) u116 116),Z174,Z174⟩,(R u77 Z1512 77),(R u119 (R u113 Z2612 113) 119),Z4262⟩,⟨⟨(R Z404 u80 80),(R (R Z7730 u25 25) u89 89),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1814 u97 97),Z3088,Z4726⟩,⟨(R (R Z959 u3 3) u17 17),(R u112 Z2071 112),Z3465,Z5318⟩,⟨(R u32 Z1203 32),(R u77 Z2341 77),Z3769,Z5513⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),(R (R Z7126 u25 25) u89 89),(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u96 Z1557 96),(R u118 (R Z2782 u117 117) 118),Z4386⟩,⟨(R u11 (R u9 Z524 9) 11),Z1873,(R Z3181 u64 64),Z4942⟩,⟨Z1036,(R u105 (R u74 Z2169 74) 105),Z3530,Z5354⟩,⟨(R u96 Z1247 96),(R u112 Z2387 112),Z3880,Z5610⟩⟩,⟨⟨⟨Z308,(R (R Z7580 u25 25) u89 89),Z308,Z308⟩,(R u96 Z1600 96),(R (R (R Z2865 u52 52) u55 55) u64 64),Z4486⟩,⟨(R u77 (R Z669 u73 73) 77),(R u118 Z1970 118),(R Z3260 u128 128),Z4968⟩,⟨Z1095,(R Z2240 u75 75),Z3644,Z5402⟩,⟨Z1404,(R u112 Z2431 112),Z4022,Z5760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z6842 u52 52) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1451 96),(R u113 Z2514 113),Z4186⟩,⟨⟨Z353,(R (R Z7697 u25 25) u89 89),Z353,Z353⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3006,Z4666⟩,⟨Z883,(R u48 Z2035 48),Z3433,Z5023⟩,⟨Z1175,Z2303,Z3715,Z5473⟩⟩,⟨⟨⟨(R Z188 u66 66),Z6999,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1521 32),(R u113 Z2616 113),Z4278⟩,⟨(R u74 Z501 74),Z1819,(R (R Z3103 u116 116) u128 128),Z4803⟩,⟨Z984,(R u105 Z2110 105),Z3496,Z5328⟩,⟨(R u32 Z1218 32),(R u48 Z2352 48),Z3830,Z5542⟩⟩,⟨⟨⟨Z261,Z7503,Z261,Z261⟩,(R u96 Z1561 96),(R u119 Z2819 119),Z4410⟩,⟨(R (R Z591 u10 10) u16 16),(R (R Z1897 u5 5) u33 33),(R u118 Z3202 118),Z4946⟩,⟨(R Z1040 u116 116),(R u74 Z2177 74),Z3614,Z5374⟩,⟨(R (R Z1328 u10 10) u25 25),(R u48 Z2403 48),Z3974,Z5620⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z7596,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1604 96),(R u49 Z2895 49),Z4530⟩,⟨(R (R (R Z694 u10 10) u13 13) u16 16),Z1981,Z3333,Z4972⟩,⟨(R Z1117 u54 54),(R u48 Z2253 48),Z3656,Z5422⟩,⟨(R (R Z1410 u75 75) u89 89),(R u112 Z2435 112),Z4054,Z5842⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6890 u25 25) u89 89),Z158,Z158⟩,(R u96 Z1458 96),(R u118 (R u113 Z2555 113) 118),Z4214⟩,⟨⟨(R Z378 u16 16),(R (R Z7704 u25 25) u89 89),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1763 u66 66) u97 97),Z3031,Z4682⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u48 Z2048 48),Z3439,Z5035⟩,⟨Z1186,(R u105 Z2327 105),Z3759,Z5481⟩⟩,⟨⟨⟨(R Z193 u66 66),Z7099,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1533 32),(R u49 Z2700 49),Z4310⟩,⟨(R u74 (R Z508 u73 73) 74),Z1840,Z3134,Z4860⟩,⟨Z989,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3510,Z5333⟩,⟨(R u96 Z1232 96),(R u48 Z2363 48),Z3861,Z5559⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z7525 u52 52) u116 116),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u32 Z1576 32),(R u119 Z2823 119),Z4446⟩,⟨(R u77 Z647 77),(R (R Z1922 u97 97) u117 117),(R (R Z3235 u55 55) u64 64),Z4955⟩,⟨(R (R Z1065 u5 5) u17 17),(R u11 Z2209 11),Z3618,Z5383⟩,⟨(R u74 Z1352 74),(R u48 Z2407 48),Z3990,Z5631⟩⟩,⟨⟨⟨Z334,(R (R Z7634 u25 25) u89 89),Z334,Z334⟩,(R u32 Z1636 32),Z2958,Z4574⟩,⟨(R u77 (R u74 Z703 74) 77),(R u119 Z2009 119),Z3352,Z4983⟩,⟨Z1126,(R u112 Z2269 112),Z3668,Z5433⟩,⟨(R u32 Z1418 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4082,(R (R Z6737 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z6820,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1430 32),(R u112 Z2481 112),Z4134⟩,⟨⟨Z346,Z7659,Z346,Z346⟩,(R u96 Z1648 96),Z2985,Z4614⟩,⟨(R u77 Z764 77),(R u119 Z2020 119),Z3388,Z4995⟩,⟨(R u118 Z1134 118),(R u112 Z2280 112),Z3680,Z5455⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6974,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u77 Z1502 77),(R u49 Z2589 49),Z4242⟩,⟨⟨Z392,(R (R (R (R Z7720 u25 25) u52 52) u89 89) u116 116),Z392,Z392⟩,(R (R Z1789 u3 3) u33 33),(R Z3049 u121 121),Z4706⟩,⟨(R Z934 u66 66),(R u112 Z2065 112),Z3460,Z5108⟩,⟨(R u119 Z1193 119),(R u105 Z2338 105),Z3764,Z5498⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R (R Z7119 u25 25) u89 89),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,(R u96 Z1548 96),(R u118 Z2776 118),Z4374⟩,⟨(R u11 Z518 11),(R Z1865 u116 116),(R (R Z3156 u117 117) u121 121),Z4937⟩,⟨Z1017,(R u105 Z2164 105),Z3524,Z5344⟩,⟨(R u96 Z1242 96),(R u112 Z2378 112),Z3875,Z5601⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7577,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1581 32),(R u119 (R Z2837 u117 117) 119),Z4474⟩,⟨(R u77 Z660 77),(R Z1950 u54 54),(R u119 Z3252 119),Z4965⟩,⟨(R Z1091 u117 117),(R u105 Z2227 105),Z3639,Z5396⟩,⟨Z1378,(R u112 Z2428 112),Z4010,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z6833 u25 25) u52 52) u89 89) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1445 96),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z4162⟩,⟨⟨Z350,(R (R Z7694 u25 25) u89 89),Z350,Z350⟩,Z1723,(R Z2996 u121 121),Z4646⟩,⟨(R u113 (R u65 Z866 65) 113),Z2025,Z3395,Z5014⟩,⟨Z1142,(R u112 Z2287 112),Z3688,Z5465⟩⟩,⟨⟨⟨Z175,(R (R Z6989 u25 25) u89 89),Z175,Z175⟩,(R Z1514 u89 89),(R u119 (R u113 Z2613 113) 119),Z4266⟩,⟨⟨(R Z405 u80 80),(R (R Z7731 u25 25) u89 89),(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1815 u97 97),(R (R Z3099 u116 116) u128 128),Z4738⟩,⟨(R (R Z960 u3 3) u17 17),(R u112 Z2073 112),Z3467,Z5319⟩,⟨(R u32 Z1206 32),Z2348,Z3773,Z5514⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R (R Z7127 u25 25) u89 89),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u96 Z1558 96),(R u118 (R Z2783 u117 117) 118),Z4390⟩,⟨(R u11 (R u9 Z528 9) 11),Z1874,(R (R Z3184 u54 54) u64 64),Z4943⟩,⟨(R Z1037 u116 116),(R u105 Z2170 105),Z3564,Z5356⟩,⟨Z1307,(R u112 Z2388 112),Z3881,Z5616⟩⟩,⟨⟨⟨Z309,(R (R (R (R Z7582 u25 25) u52 52) u89 89) u116 116),Z309,Z309⟩,(R u96 Z1601 96),(R u119 (R u118 Z2869 118) 119),Z4490⟩,⟨(R u77 (R Z670 u73 73) 77),Z1972,Z3318,Z4969⟩,⟨Z1096,Z2242,Z3645,Z5407⟩,⟨(R (R Z1407 u75 75) u89 89),(R u112 Z2432 112),Z4026,Z5767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z6850 u52 52) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1452 96),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),Z4190⟩,⟨⟨Z354,(R (R (R (R Z7699 u25 25) u52 52) u89 89) u116 116),Z354,Z354⟩,(R Z1759 u97 97),Z3009,Z4670⟩,⟨Z894,(R u48 Z2041 48),Z3434,Z5028⟩,⟨(R u119 Z1178 119),Z2309,Z3735,Z5474⟩⟩,⟨⟨⟨(R Z189 u66 66),Z7000,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u32 Z1522 32),(R u113 Z2617 113),Z4290⟩,⟨(R u74 Z504 74),Z1820,(R (R Z3104 u116 116) u128 128),Z4816⟩,⟨Z985,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3500,Z5330⟩,⟨(R u32 Z1219 32),(R u48 Z2359 48),Z3831,Z5543⟩⟩,⟨⟨⟨Z262,(R (R Z7514 u25 25) u89 89),Z262,Z262⟩,Z1572,(R u119 Z2820 119),Z4418⟩,⟨(R u74 Z605 74),Z1899,(R Z3207 u128 128),Z4951⟩,⟨(R Z1041 u116 116),(R u74 Z2178 74),Z3615,Z5375⟩,⟨(R Z1333 u10 10),(R u48 Z2404 48),Z3978,Z5624⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7599 u52 52) u116 116),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1606 96),(R u49 Z2898 49),Z4542⟩,⟨(R (R Z695 u13 13) u16 16),Z1990,Z3335,Z4978⟩,⟨(R Z1121 u54 54),(R u48 Z2255 48),Z3661,Z5423⟩,⟨(R (R Z1412 u75 75) u89 89),(R u112 Z2436 112),Z4058,Z6719⟩⟩⟩,⟨⟨⟨⟨Z159,Z6961,Z159,Z159⟩,Z1463,(R u113 Z2556 113),Z4218⟩,⟨⟨(R Z379 u16 16),(R (R (R (R Z7706 u25 25) u52 52) u89 89) u116 116),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1765,Z3035,Z4686⟩,⟨Z920,(R u48 Z2050 48),Z3452,Z5036⟩,⟨(R u119 Z1187 119),(R u105 (R u77 Z2328 77) 105),Z3760,Z5483⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7106,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1534 32),(R u118 Z2771 118),Z4322⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z1845,Z3135,Z4861⟩,⟨Z990,Z2136,Z3512,Z5334⟩,⟨(R u96 Z1235 96),(R u48 Z2364 48),Z3864,Z5567⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7533 u52 52) u116 116),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1577 32),(R u119 Z2833 119),Z4458⟩,⟨(R u77 Z648 77),(R (R Z1923 u97 97) u117 117),(R (R Z3236 u55 55) u64 64),Z4956⟩,⟨(R (R Z1067 u5 5) u17 17),(R u105 Z2217 105),Z3619,Z5384⟩,⟨(R u74 Z1353 74),(R u48 Z2408 48),Z3994,Z5633⟩⟩,⟨⟨⟨Z335,(R (R Z7635 u25 25) u89 89),Z335,Z335⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2959,Z4582⟩,⟨(R u77 (R u74 Z704 74) 77),Z2010,Z3357,Z4984⟩,⟨Z1127,(R u112 Z2273 112),Z3670,Z5434⟩,⟨(R u32 Z1419 32),(R u112 Z2473 112),Z4098,(R (R Z6800 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6829 u25 25) u89 89),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1432 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4142⟩,⟨⟨Z347,(R (R Z7688 u25 25) u89 89),Z347,Z347⟩,(R u96 Z1649 96),Z2991,Z4618⟩,⟨(R u77 Z765 77),Z2021,Z3392,Z5001⟩,⟨(R u118 Z1137 118),(R u112 Z2281 112),Z3682,Z5456⟩⟩,⟨⟨⟨Z172,Z6981,Z172,Z172⟩,(R u77 Z1506 77),(R u49 Z2590 49),Z4250⟩,⟨⟨(R Z401 u80 80),(R (R (R (R Z7721 u25 25) u52 52) u89 89) u116 116),(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1791 u3 3) u33 33),(R Z3051 u121 121),Z4718⟩,⟨Z936,(R u112 Z2067 112),Z3463,Z5199⟩,⟨(R u119 Z1194 119),(R u105 (R u77 Z2339 77) 105),Z3765,Z5511⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7120 u25 25) u89 89),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1549 96),(R u118 Z2780 118),Z4378⟩,⟨(R u11 Z519 11),(R Z1870 u116 116),(R (R Z3157 u117 117) u121 121),Z4938⟩,⟨Z1018,(R u105 Z2165 105),Z3525,Z5345⟩,⟨(R u96 Z1244 96),(R u112 Z2385 112),Z3876,Z5608⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7578 u25 25) u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1582 32),(R u119 (R Z2839 u117 117) 119),Z4478⟩,⟨(R u77 (R Z665 u73 73) 77),(R u118 Z1956 118),(R u119 Z3254 119),Z4966⟩,⟨(R Z1093 u117 117),(R u105 Z2229 105),Z3641,Z5397⟩,⟨(R u11 Z1380 11),(R u112 Z2429 112),Z4014,Z5737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z6837 u25 25) u89 89),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1446 96),(R u113 Z2506 113),Z4166⟩,⟨⟨Z351,(R (R Z7695 u25 25) u89 89),Z351,Z351⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z2997 u121 121),Z4650⟩,⟨(R u113 (R u65 Z872 65) 113),Z2030,Z3397,Z5020⟩,⟨Z1148,Z2292,Z3708,Z5466⟩⟩,⟨⟨⟨Z184,(R (R Z6990 u25 25) u89 89),Z184,Z184⟩,Z1519,(R u119 (R u113 Z2614 113) 119),Z4270⟩,⟨⟨(R u74 Z497 74),(R (R Z7732 u25 25) u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,(R Z1817 u97 97),(R (R Z3100 u116 116) u128 128),Z4741⟩,⟨(R (R Z962 u3 3) u17 17),(R u112 Z2074 112),Z3488,Z5320⟩,⟨(R u32 Z1212 32),(R u48 Z2349 48),Z3774,Z5520⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7495 u52 52) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1559 96),(R u118 (R Z2785 u117 117) 118),Z4402⟩,⟨(R u11 Z531 11),(R (R Z1894 u5 5) u33 33),(R u118 Z3189 118),Z4944⟩,⟨(R Z1038 u116 116),(R u105 (R u74 Z2171 74) 105),Z3566,Z5362⟩,⟨Z1322,(R u112 Z2389 112),Z3884,Z5617⟩⟩,⟨⟨⟨Z310,(R (R Z7587 u25 25) u89 89),Z310,Z310⟩,(R u96 Z1602 96),(R u119 (R u118 Z2870 118) 119),Z4502⟩,⟨Z671,Z1977,Z3326,Z4970⟩,⟨Z1100,(R u48 Z2243 48),Z3649,Z5418⟩,⟨(R Z1408 u89 89),(R u112 Z2433 112),Z4030,Z5773⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),(R (R Z6857 u52 52) u116 116),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u96 Z1456 96),(R u118 (R u113 Z2553 113) 118),Z4198⟩,⟨⟨(R Z375 u16 16),(R (R Z7702 u25 25) u89 89),(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1761 u66 66) u97 97),Z3018,Z4674⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u48 Z2044 48),Z3436,Z5029⟩,⟨(R u119 Z1181 119),(R Z2319 u13 13),Z3756,Z5476⟩⟩,⟨⟨⟨(R Z190 u66 66),Z7015,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1530 32),(R u49 Z2698 49),Z4294⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z1822,Z3105,Z4828⟩,⟨Z986,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3505,Z5331⟩,⟨(R u32 Z1221 32),(R u48 Z2360 48),Z3854,Z5550⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z7516 u25 25) u52 52) u89 89) u116 116),Z263,Z263⟩,(R u32 Z1573 32),(R u119 Z2821 119),Z4434⟩,⟨(R u74 Z606 74),(R (R Z1918 u97 97) u117 117),Z3223,Z4952⟩,⟨Z1042,(R u74 Z2180 74),Z3616,Z5381⟩,⟨(R u74 Z1347 74),(R u48 Z2405 48),Z3982,Z5625⟩⟩,⟨⟨⟨Z331,(R (R Z7606 u52 52) u116 116),Z331,Z331⟩,(R u96 Z1607 96),(R u49 Z2904 49),Z4550⟩,⟨(R (R Z697 u10 10) u16 16),(R Z2001 u55 55),Z3337,Z4981⟩,⟨Z1122,(R u48 Z2260 48),Z3663,Z5424⟩,⟨Z1413,(R u112 Z2437 112),Z4066,(R (R Z6720 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6970,Z160,Z160⟩,Z1466,(R u113 Z2557 113),Z4222⟩,⟨⟨Z380,(R (R Z7709 u25 25) u89 89),Z380,Z380⟩,Z1770,Z3044,Z4690⟩,⟨Z931,(R u112 Z2058 112),Z3455,Z5041⟩,⟨(R u119 Z1189 119),(R u105 Z2332 105),Z3761,Z5487⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),(R (R Z7107 u25 25) u89 89),(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u32 Z1535 32),(R u118 Z2773 118),Z4334⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z1846,Z3147,Z4867⟩,⟨Z992,Z2153,Z3517,Z5339⟩,⟨(R u96 Z1236 96),(R u112 Z2375 112),Z3866,Z5571⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z7567 u25 25) u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u32 Z1578 32),(R u119 (R Z2834 u117 117) 119),Z4462⟩,⟨(R u77 Z652 77),Z1924,(R u119 Z3248 119),Z4957⟩,⟨(R (R Z1068 u5 5) u17 17),(R u105 Z2218 105),Z3620,Z5385⟩,⟨(R Z1355 u89 89),(R u48 Z2409 48),Z3998,Z5637⟩⟩,⟨⟨⟨Z336,(R (R (R (R Z7637 u25 25) u52 52) u89 89) u116 116),Z336,Z336⟩,(R u96 Z1643 96),Z2962,Z4586⟩,⟨(R u74 Z715 74),(R u119 Z2013 119),Z3372,Z4990⟩,⟨(R u118 Z1128 118),(R u112 Z2274 112),Z3672,Z5435⟩,⟨(R u32 Z1420 32),(R u112 Z2474 112),Z4110,(R (R Z6807 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R Z6830 u25 25) u89 89),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,(R u96 Z1440 96),(R u49 Z2495 49),Z4150⟩,⟨⟨Z348,(R (R Z7689 u25 25) u89 89),Z348,Z348⟩,(R u96 Z1652 96),(R Z2993 u121 121),Z4634⟩,⟨(R u77 Z766 77),(R u119 Z2022 119),Z3393,Z5012⟩,⟨(R u118 Z1139 118),(R u112 Z2285 112),Z3684,Z5457⟩⟩,⟨⟨⟨Z173,(R (R Z6984 u25 25) u89 89),Z173,Z173⟩,(R u77 Z1508 77),(R u49 Z2591 49),Z4258⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z7722 u25 25) u52 52) u89 89) u116 116),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1812 u97 97),(R (R Z3078 u52 52) u64 64),Z4722⟩,⟨Z941,(R u112 Z2070 112),Z3464,Z5317⟩,⟨Z1195,(R u105 (R u77 Z2340 77) 105),Z3767,Z5512⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7122 u25 25) u52 52) u89 89) u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1556 96),(R u118 (R Z2781 u117 117) 118),Z4382⟩,⟨(R u11 Z522 11),Z1871,Z3158,Z4939⟩,⟨Z1029,(R u105 (R u74 Z2166 74) 105),Z3528,Z5346⟩,⟨(R u96 Z1245 96),(R u112 Z2386 112),Z3878,Z5609⟩⟩,⟨⟨⟨Z300,(R (R Z7579 u25 25) u89 89),Z300,Z300⟩,(R u96 Z1599 96),(R (R (R Z2864 u54 54) u55 55) u64 64),Z4482⟩,⟨(R u77 (R Z666 u73 73) 77),(R u118 Z1966 118),(R u119 Z3255 119),Z4967⟩,⟨(R Z1094 u117 117),Z2232,Z3642,Z5398⟩,⟨Z1395,(R u112 Z2430 112),Z4018,Z5754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6838 u25 25) u89 89),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1450 96),(R u113 Z2510 113),Z4170⟩,⟨⟨Z352,(R (R Z7696 u25 25) u89 89),Z352,Z352⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3005,Z4662⟩,⟨(R u113 (R u65 Z875 65) 113),(R u48 Z2032 48),Z3399,Z5021⟩,⟨Z1160,Z2295,Z3710,Z5472⟩⟩,⟨⟨⟨Z185,(R (R Z6991 u25 25) u89 89),Z185,Z185⟩,(R u32 Z1520 32),(R u113 Z2615 113),Z4274⟩,⟨⟨(R u74 Z498 74),(R (R Z7735 u52 52) u116 116),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1818,(R Z3101 u128 128),Z4744⟩,⟨Z967,(R u112 Z2076 112),Z3495,Z5321⟩,⟨(R u32 Z1215 32),(R u48 Z2350 48),Z3829,Z5535⟩⟩,⟨⟨⟨Z247,(R (R Z7501 u25 25) u89 89),Z247,Z247⟩,(R u96 Z1560 96),(R u119 Z2818 119),Z4406⟩,⟨Z565,(R (R Z1896 u5 5) u33 33),(R u118 Z3201 118),Z4945⟩,⟨(R Z1039 u116 116),(R u105 (R u74 Z2172 74) 105),Z3613,Z5373⟩,⟨Z1325,Z2401,Z3885,Z5618⟩⟩,⟨⟨⟨Z320,(R (R Z7591 u52 52) u116 116),Z320,Z320⟩,(R u96 Z1603 96),(R u119 Z2876 119),Z4510⟩,⟨(R (R (R Z693 u10 10) u13 13) u16 16),Z1978,Z3328,Z4971⟩,⟨Z1101,(R u48 Z2247 48),Z3651,Z5421⟩,⟨(R (R Z1409 u75 75) u89 89),(R u112 Z2434 112),Z4046,Z5822⟩⟩⟩,⟨⟨⟨⟨Z141,Z6889,Z141,Z141⟩,(R u96 Z1457 96),(R u118 (R u113 Z2554 113) 118),Z4206⟩,⟨⟨(R Z377 u16 16),(R (R Z7703 u25 25) u89 89),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1762 u66 66) u97 97),Z3030,Z4678⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u48 Z2045 48),Z3437,Z5030⟩,⟨(R u119 Z1184 119),(R u105 Z2326 105),Z3758,Z5480⟩⟩,⟨⟨⟨(R Z191 u66 66),Z7034,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1531 32),(R u49 Z2699 49),Z4298⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z1833,Z3130,Z4859⟩,⟨Z988,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3506,Z5332⟩,⟨(R u96 Z1229 96),(R u48 Z2361 48),Z3860,Z5552⟩⟩,⟨⟨⟨Z267,Z7522,Z267,Z267⟩,(R u32 Z1575 32),(R u119 Z2822 119),Z4442⟩,⟨(R (R Z616 u75 75) u80 80),(R (R Z1920 u97 97) u117 117),(R (R Z3233 u55 55) u64 64),Z4953⟩,⟨Z1044,Z2189,Z3617,Z5382⟩,⟨(R u74 Z1350 74),(R u48 Z2406 48),Z3986,Z5627⟩⟩,⟨⟨⟨Z333,(R (R Z7633 u25 25) u89 89),Z333,Z333⟩,(R u96 Z1608 96),Z2946,Z4566⟩,⟨(R u77 (R u74 Z702 74) 77),(R Z2002 u55 55),Z3339,Z4982⟩,⟨(R u118 Z1125 118),(R u48 Z2261 48),Z3665,Z5430⟩,⟨(R u32 Z1414 32),Z2453,Z4074,Z6736⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6971 u25 25) u89 89),Z161,Z161⟩,Z1475,(R u113 Z2558 113),Z4230⟩,⟨⟨Z383,(R (R Z7710 u25 25) u89 89),Z383,Z383⟩,(R (R Z1787 u3 3) u33 33),(R Z3046 u121 121),Z4694⟩,⟨(R Z932 u66 66),(R u112 Z2061 112),Z3456,Z5046⟩,⟨(R u119 Z1190 119),(R u105 Z2333 105),Z3762,Z5489⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7109,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1546 96),(R u118 Z2774 118),Z4346⟩,⟨(R u11 (R u9 Z513 9) 11),Z1848,(R (R Z3152 u117 117) u121 121),Z4906⟩,⟨Z1010,(R (R Z2159 u10 10) u41 41),Z3519,Z5342⟩,⟨(R u96 Z1238 96),(R u112 Z2376 112),Z3868,Z5599⟩⟩,⟨⟨⟨Z287,Z7568,Z287,Z287⟩,(R u32 Z1579 32),(R u119 (R Z2835 u117 117) 119),Z4466⟩,⟨(R u77 Z653 77),Z1931,Z3250,Z4958⟩,⟨Z1070,Z2223,Z3632,Z5389⟩,⟨Z1369,(R u48 Z2410 48),Z4002,Z5642⟩⟩,⟨⟨⟨Z343,(R (R Z7640 u25 25) u89 89),Z343,Z343⟩,(R u96 Z1644 96),Z2965,Z4598⟩,⟨Z724,(R u119 Z2015 119),Z3378,Z4992⟩,⟨(R u118 Z1130 118),(R u112 Z2275 112),Z3674,Z5436⟩,⟨(R u32 Z1424 32),(R u112 Z2477 112),Z4118,(R (R Z6812 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14404 ok14404)
