import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s27529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 738678858970333196) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486230763086635018) (lf 945833994053369870) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1648379043718479918)) (node (node (lf 2885804043) (lf 7895990169053459496976) (lf 2885804043) (lf 2885804043)) (node (lf 97318524477583) (lf 93469293740074) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 747687705076613156) (lf 14027448525) (lf 14027448525)) (lf 140204310323383)) (node (node (lf 82209907429036952849072136) (lf 7527055294175667142684) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 7453223270889304653832) (lf 16577454263) (lf 16577454263)) (node (lf 16711885015) (lf 1107976775717945382) (lf 16711885015) (lf 16711885015)) (lf 9445881521099733975230)) (node (node (lf 10404369013426501074954) (lf 9298140884738121613342) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 12819325103) (lf 738667311682322444) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 1126015363751673938) (lf 17114587351) (lf 17114587351)) (lf 3260715))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 738668412871671822) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 7453223277486374420500) (lf 44535388921869) (lf 44535388921869)) (lf 9372026984762365821102)) (node (node (lf 42333143965709) (lf 6198808653873847435288) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 111061479817290) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 891802893152731172) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483)) (node (node (lf 46731190542357) (lf 9371783744745506291740) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 9002776794681489833992) (lf 12416622761) (lf 12416622761)) (node (lf 6107586635) (lf 9076707904856236048426) (lf 6107586635) (lf 6107586635)) (lf 3260675)) (node (node (lf 6375858207) (lf 8043618180232095678508) (lf 6375858207) (lf 6375858207)) (node (lf 1564833) (lf 891789699281633292) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 1126035154961088616) (lf 1810641) (lf 1810641)) (lf 3211591))) (node (node (node (lf 1122313) (lf 7600761199080276983824) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 891801246838079508) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 9002776801278559600660) (lf 43435743043599) (lf 43435743043599)) (lf 16577880275)) (node (node (lf 774704907479523466) (lf 9371927857734559154200) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16308986039) (lf 1126030759531855982) (lf 16308986039) (lf 16308986039)) (node (lf 16443449557) (lf 9002956954059747770404) (lf 16443449557) (lf 16443449557)) (lf 9372081034555501134010)) (node (node (lf 100066162573446) (lf 6420241643651337650206) (lf 100066162573446) (lf 100066162573446)) (node (lf 12819325099) (lf 9002956938666584981512) (lf 12819325099) (lf 12819325099)) (node (lf 1126021967331868874) (lf 909835983359918150) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211535)) (node (node (lf 3020234789) (lf 8043681238323460374586) (lf 3020234789) (lf 3020234789)) (node (lf 1468220762757857351) (lf 1107962482066784268) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16577847527) (lf 3293523))) (node (node (node (lf 92919001325703) (lf 6641584550441164013584) (lf 92919001325703) (lf 92919001325703)) (node (lf 792728653582860428) (lf 1107975676944629796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609439694991) (lf 9002956945263654748180) (lf 122609439694991) (lf 122609439694991)) (lf 1135043461982863540)) (node (node (lf 96216999387275) (lf 9371657643955939688476) (lf 96216999387275) (lf 96216999387275)) (node (lf 16443154597) (lf 9002650693891923230728) (lf 16443154597) (lf 16443154597)) (node (lf 135804116164807) (lf 9224480012531250675748) (lf 135804116164807) (lf 135804116164807)) (lf 2089087)) (node (node (lf 2080612363) (lf 7822257243650597011486) (lf 2080612363) (lf 2080612363)) (node (lf 12685107357) (lf 9002650696090946486284) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 8781596046065551425610) (lf 16980353229) (lf 16980353229)) (lf 3293467)) (node (node (lf 1324087980348203014) (lf 725157614459142152) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1646665) (lf 7748371179367729233934) (lf 1646665) (lf 1646665)) (lf 16846250187) (lf 3309935)))) (node (node (node (node (lf 155655) (lf 3277179) (lf 155655) (lf 155655)) (node (lf 101716168335525) (lf 891801246301208588) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813212455051) (lf 1071934784022577166) (lf 113813212455051) (lf 113813212455051)) (lf 140203907735727)) (node (node (lf 5033517067) (lf 8043618164838932889616) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 1107978977626996778) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432137) (lf 9224119724561060380708) (lf 14027432137) (lf 14027432137)) (lf 9150697582724241866934)) (node (node (lf 114908697059469) (lf 8855220867485170778140) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292327) (lf 8781388844198808289288) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 1125991174495895590) (lf 14564368537) (lf 14564368537)) (lf 1056893)) (node (node (lf 6241361941) (lf 7600842277067709333544) (lf 6241361941) (lf 6241361941)) (node (lf 12819292319) (lf 9076536751577721241612) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 9076870056433054236754) (lf 17114587295) (lf 17114587295)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 6420151563962208682000) (lf 4764852231) (lf 4764852231)) (node (lf 1342104577746755594) (lf 909815644944941070) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 114912724082829) (lf 8781388850795878055956) (lf 114912724082829) (lf 114912724082829)) (lf 111225898279995991998988336)) (node (node (lf 80999653353768227677749252) (lf 8043483061248158040088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 1108000967859552338) (lf 11879702701) (lf 11879702701)) (node (lf 133055538446547) (lf 9076689887159191650340) (lf 133055538446547) (lf 133055538446547)) (lf 1702429936701104186)) (node (node (lf 83418980840616371454885892) (lf 8043708243428550230044) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622825) (lf 891787500258377736) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 9002956957358282653738) (lf 121510733439179) (lf 121510733439179)) (lf 3326211)) (node (node (lf 999903581619609742) (lf 7896044228741662457902) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515697) (lf 909804097522712588) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 1126034055449444460) (lf 1712289) (lf 1712289)) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 6198817656675055681552) (lf 40134925950983) (lf 40134925950983)) (node (lf 26941055082509) (lf 1071945231933227028) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 891794097059708948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1990867)) (node (node (lf 918828892453732493) (lf 6641539521041959993372) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16241868980) (lf 7453115184498247565320) (lf 16241868980) (lf 16241868980)) (node (lf 14832803989) (lf 1071946878650482724) (lf 14832803989) (lf 14832803989)) (lf 9372076526007534436538)) (node (node (lf 117659959279750) (lf 7379481342685233922078) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094124085) (lf 1071931485487693832) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 945864780647383110) (lf 6241869853) (lf 6241869853)) (lf 3457297)) (node (node (lf 99517413531813) (lf 8043744288718243676218) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849094) (lf 9003083041655174840332) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16577781927) (lf 3473755))) (node (node (node (lf 110512261243017) (lf 7822176171160722800656) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 891803996489564198) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 1071938082557460500) (lf 131405532684431) (lf 131405532684431)) (lf 69827109511255)) (node (node (lf 113810124955787) (lf 8043537106642709839900) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996881045) (lf 7305577260705321746440) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577716439) (lf 9002776811174164250662) (lf 16577716439) (lf 16577716439)) (lf 69827243663423)) (node (node (lf 6107144211) (lf 9150422816960100646942) (lf 6107144211) (lf 6107144211)) (node (lf 16980091061) (lf 7453151215494289850380) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 1107996566927245386) (lf 6376087631) (lf 6376087631)) (lf 3490079)) (node (node (lf 100617059360903) (lf 765700456466169864) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593320968) (lf 9002749776382260445198) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 8389533805) (lf 3506545)))) (node (node (node (node (lf 1130630) (lf 3416479) (lf 1130630) (lf 1130630)) (node (lf 97318121808009) (lf 88520082128908) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416439435) (lf 1098956382189486094) (lf 120410416439435) (lf 120410416439435)) (lf 131407411798191)) (node (node (lf 11476787339) (lf 9150485859658302554128) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 1071965573770756166) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399313) (lf 765702103586127908) (lf 14027399313) (lf 14027399313)) (lf 66528440393833)) (node (node (lf 7674638256168252850312) (lf 7379535384781250838556) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 7748380183268449107976) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 9002902914162754109482) (lf 1794139) (lf 1794139)) (lf 2105597)) (node (node (lf 121506572181645) (lf 8855337967672552390696) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 747674510937079820) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 134148204101736) (lf 1056857) (lf 1056857)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 9371630615761105649680) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 1071945231530573838) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432077) (lf 6272640663966070390804) (lf 14027432077) (lf 14027432077)) (lf 140753663541424)) (node (node (lf 86321394720907) (lf 7600770210677578252312) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879686313) (lf 134151224066152) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 909817291930681380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204713140411)) (node (node (lf 116560313385109) (lf 9298140883638609985564) (lf 116560313385109) (lf 116560313385109)) (node (lf 8254890043) (lf 909801898767892488) (lf 8254890043) (lf 8254890043)) (node (lf 138003676356819) (lf 1098971775352242218) (lf 138003676356819) (lf 138003676356819)) (lf 3514795)) (node (node (lf 270361) (lf 7600959373956556062766) (lf 270361) (lf 270361)) (node (lf 14295867593) (lf 945832894541742092) (lf 14295867593) (lf 14295867593)) (lf 1990891) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 7379409277394614468624) (lf 40134925950981) (lf 40134925950981)) (node (lf 97318390292621) (lf 891802896977936420) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967755) (lf 909808495569223700) (lf 131405666967755) (lf 131405666967755)) (lf 8389566549)) (node (node (lf 43432789811215) (lf 7526983236581629083676) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 9002641686692668473352) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1071946878650515492) (lf 1761367) (lf 1761367)) (lf 68727329366109)) (node (node (lf 10330573028833030774804) (lf 7600869293167915466782) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094074925) (lf 1098953083654602760) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1098987168515031110) (lf 8389369885) (lf 8389369885)) (lf 3277077)) (node (node (lf 12081004709) (lf 9371927876426256826426) (lf 12081004709) (lf 12081004709)) (node (lf 127008023060679) (lf 6051198666989325418510) (lf 127008023060679) (lf 127008023060679)) (lf 8121032777) (lf 3440993))) (node (node (node (lf 900812294652502150) (lf 6420241635954756255760) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026049810471) (lf 91270270517286) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 1098959680724369428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1684412239320891446)) (node (node (lf 7600770206283894702214) (lf 7600833263271384809500) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544570728486) (lf 666607518889443336) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973401625) (lf 909818391173873702) (lf 5973401625) (lf 5973401625)) (lf 115457138711701987074490430)) (node (node (lf 6107160595) (lf 9150485867354883948574) (lf 6107160595) (lf 6107160595)) (node (lf 4228341807) (lf 8781316788803793485836) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 9003083075740035301450) (lf 8523604055) (lf 8523604055)) (lf 3211559)) (node (node (lf 1035927981128999046) (lf 88519813693448) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455614601) (lf 747675610448707598) (lf 114912455614601) (lf 114912455614601)) (lf 68727060930605) (lf 3277175)))) (node (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 1125988426924900364) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053955576194228362) (lf 9076897040647423164430) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 140203773255855)) (node (node (lf 1155085) (lf 8043708236831480463376) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 945866983227408458) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12470404365078758055954) (lf 9076563786369625047076) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 9445854497302812229816)) (node (node (lf 679955) (lf 8043618171436002656284) (lf 679955) (lf 679955)) (node (lf 12416639157) (lf 7748398197666958622728) (lf 12416639157) (lf 12416639157)) (node (lf 6376087635) (lf 909820590197129258) (lf 6376087635) (lf 6376087635)) (lf 3195139)) (node (node (lf 990895282853224588) (lf 9371927866530652176424) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 765688909446594572) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1108016358136594536) (lf 1827033) (lf 1827033)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 6420169578360718196752) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204810) (lf 738678859507204116) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 61028331806795) (lf 7453250299084138692628) (lf 61028331806795) (lf 61028331806795)) (lf 16846332147)) (node (node (lf 112711552835723) (lf 8043537104443686584344) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686377) (lf 141303619682412) (lf 16174686377) (lf 16174686377)) (node (lf 134705007206611) (lf 9224281854147646013476) (lf 134705007206611) (lf 134705007206611)) (lf 140204578791643)) (node (node (lf 12282175623) (lf 7379454321087469649950) (lf 12282175623) (lf 12282175623)) (node (lf 11585104751533025091626) (lf 9224281838754483224584) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 999920078253867210) (lf 1098971775352274986) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178765)) (node (node (lf 1319065) (lf 8855364992568851546158) (lf 1319065) (lf 1319065)) (node (lf 1736908) (lf 9224317869750525509644) (lf 1736908) (lf 1736908)) (lf 860197) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 8043492064049366286352) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 141298250874916) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 9224281845351552991252) (lf 122609439695047) (lf 122609439695047)) (lf 139104933028021)) (node (node (lf 81604190059559036492267526) (lf 8043492070646436053020) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685058213) (lf 6051171642093026263048) (lf 12685058213) (lf 12685058213)) (node (lf 14564384979) (lf 9076870031144286797860) (lf 14564384979) (lf 14564384979)) (lf 139105067245789)) (node (node (lf 14563877013) (lf 8043600158137004769310) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 6272532573176966791180) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 9003083073541012045894) (lf 14832853149) (lf 14832853149)) (lf 3522841)) (node (node (lf 10846928735012546469894) (lf 88520619204628) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 963883583378350214) (lf 6125057700878335901710) (lf 963883583378350214) (lf 963883583378350214)) (lf 66527500509225) (lf 3539297))) (node (node (node (lf 106507) (lf 7379481334988652527632) (lf 106507) (lf 106507)) (node (lf 91277957943850287122137102) (lf 1125991177113255974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465225) (lf 6272640672762163413028) (lf 5436465225) (lf 5436465225)) (lf 136905775440055)) (node (node (lf 7600842271574514024582) (lf 9150359765465805717532) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639143) (lf 9224038644374604775432) (lf 12416639143) (lf 12416639143)) (node (lf 5973286937) (lf 9076743931454231822374) (lf 5973286937) (lf 5973286937)) (lf 140204578824415)) (node (node (lf 6107389963) (lf 8043735266125826129950) (lf 6107389963) (lf 6107389963)) (node (lf 8523341879) (lf 6272631652368769122316) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 9224480033421971603530) (lf 14967070927) (lf 14967070927)) (lf 3424553)) (node (node (lf 57727112241189) (lf 1107974028146950152) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211819656) (lf 891790798524825614) (lf 972891882211819656) (lf 972891882211819656)) (lf 69826572574799) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 89464347826477860678582280) (lf 1157515273583230988) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360156401674) (lf 8781596013080202592270) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1648386740299874350)) (node (node (lf 5033287691) (lf 8043564121643404345360) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221927) (lf 93469293772842) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 747687705345048612) (lf 14027448521) (lf 14027448521)) (lf 140204310192311)) (node (node (lf 82209907429036952849055752) (lf 7600842270470639566876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499303) (lf 7748371176069194350600) (lf 1499303) (lf 1499303)) (node (lf 14564384921) (lf 1125991174495862822) (lf 14564384921) (lf 14564384921)) (lf 9445881521099197104318)) (node (node (lf 1286173) (lf 9371927861033094037534) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 738667311950757900) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 1098993765584830546) (lf 14967038111) (lf 14967038111)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 5756068777307456864272) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 747686058359308302) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688525) (lf 7748371182666264117268) (lf 51132458688525) (lf 51132458688525)) (lf 9372026984762097385646)) (node (node (lf 42334217707533) (lf 6346382606463792283672) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 1071967772794011722) (lf 3288703017) (lf 3288703017)) (node (lf 119861130461395) (lf 891802893421166628) (lf 119861130461395) (lf 119861130461395)) (lf 69827377979451)) (node (node (lf 46732801155093) (lf 8043681221830785957916) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 9076563770976462258184) (lf 12416622745) (lf 12416622745)) (node (lf 8255135827) (lf 9224281857446180896810) (lf 8255135827) (lf 8255135827)) (lf 3285391)) (node (node (lf 10551960982613844549646) (lf 9371783753541599313964) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548473) (lf 8781541968785162420236) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 1099009158747635820) (lf 1810593) (lf 1810593)) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 7895909104260166680592) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 909815645347594260) (lf 24741897609229) (lf 24741897609229)) (node (lf 61029271330891) (lf 9076563777573532024852) (lf 61029271330891) (lf 61029271330891)) (lf 2023667)) (node (node (lf 918820095555379338) (lf 6198817663272125448220) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12483739828) (lf 1108019659557224564) (lf 12483739828) (lf 12483739828)) (node (lf 14564368533) (lf 9076743930354720194596) (lf 14564368533) (lf 14564368533)) (lf 9372081034555501002938)) (node (node (lf 117658348617862) (lf 6862963501421172195358) (lf 117658348617862) (lf 117658348617862)) (node (lf 16845889723) (lf 9076743914961557405704) (lf 16845889723) (lf 16845889723)) (node (lf 6241869909) (lf 909835983628353606) (lf 6241869909) (lf 6241869909)) (lf 3244303)) (node (node (lf 2751766533) (lf 8043699252721969889338) (lf 2751766533) (lf 2751766533)) (node (lf 12027664488512367419398) (lf 1098955282677858316) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16040911047) (lf 3342675))) (node (node (node (lf 110512261111943) (lf 6862945479326081286160) (lf 110512261111943) (lf 110512261111943)) (node (lf 846773498580123788) (lf 1125990077601628196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405532717199) (lf 9076743921558627172372) (lf 131405532717199) (lf 131405532717199)) (lf 1117027414004367540)) (node (node (lf 113809185431687) (lf 6346436651858344083484) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154581) (lf 6051198663690790535176) (lf 16443154581) (lf 16443154581)) (node (lf 14430134471) (lf 7305676356389798494246) (lf 14430134471) (lf 14430134471)) (lf 69827243729007)) (node (node (lf 3959676957) (lf 7896044219945569435678) (lf 3959676957) (lf 3959676957)) (node (lf 16980091067) (lf 9224011624975863758860) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 111057923014730) (lf 14832738461) (lf 14832738461)) (lf 3326235)) (node (node (lf 100617059377319) (lf 725160912994074632) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 738668411193950222) (lf 44535120453641) (lf 44535120453641)) (lf 16846250155) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3309947) (lf 155659) (lf 155659)) (node (lf 92919941079177) (lf 909815644810723340) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 1098956382189453326) (lf 129207314784459) (lf 129207314784459)) (lf 132507191861423)) (node (node (lf 9597722763) (lf 9150422809263519252496) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 909835987185123398) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948557) (lf 7305676355290286866468) (lf 16174948557) (lf 16174948557)) (lf 9372063017957162926262)) (node (node (lf 114908697059465) (lf 6862999529118679597084) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577388711) (lf 9002749773083725561864) (lf 16577388711) (lf 16577388711)) (node (lf 16711885001) (lf 7453376411968333201450) (lf 16711885001) (lf 16711885001)) (lf 1056889)) (node (node (lf 4093878285) (lf 9297942731852075089960) (lf 4093878285) (lf 4093878285)) (node (lf 17114325175) (lf 9224110704167666089996) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 9224444009022999085138) (lf 778329) (lf 778329)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 6862873421732043227152) (lf 4765048839) (lf 4765048839)) (node (lf 1342104577880973322) (lf 945844441963970574) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14832738507) (lf 9002749779680795328532) (lf 14832738507) (lf 14832738507)) (lf 111225898279995991730552880)) (node (node (lf 81000833945388945089052676) (lf 6198817661073102192664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 17247862888) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 9224263839749136498724) (lf 1744981) (lf 1744981)) (lf 1702428837122097210)) (node (node (lf 117110136316053) (lf 8043735265026314502172) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 9002902895471056437256) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 9224317886243199926314) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 1318945) (lf 8043618181331607306286) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 909804097791148044) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 9076897093423981297774) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 6346391609265000529936) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124849165) (lf 1125988427461771284) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 891794097328144404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007157)) (node (node (lf 1171471) (lf 6715326497336932417564) (lf 1171471) (lf 1171471)) (node (lf 16241868982) (lf 7748263089678137262088) (lf 16241868982) (lf 16241868982)) (node (lf 134705007206549) (lf 1098968476817358884) (lf 134705007206549) (lf 134705007206549)) (lf 2072701)) (node (node (lf 1253401) (lf 7895990176750040891422) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 1098953083654569992) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 9224317901636362715206) (lf 6241820749) (lf 6241820749)) (lf 3490065)) (node (node (lf 98967590600869) (lf 8855419042361449857082) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393167559) (lf 9076870017950147264524) (lf 118211393167559) (lf 118211393167559)) (lf 15503777959) (lf 3318163))) (node (node (node (lf 756688309946753158) (lf 8043537100045640073232) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941189349391) (lf 909818394999078950) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297862) (lf 1098959680724336660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827109511223)) (node (node (lf 113811198697611) (lf 6420241642551826022428) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702322458773) (lf 7453151213295266594824) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650887) (lf 891803992664358950) (lf 16577650887) (lf 16577650887)) (lf 115457138711704186634747966)) (node (node (lf 6107144203) (lf 9297996769550045495326) (lf 6107144203) (lf 6107144203)) (node (lf 12684992669) (lf 7748299120674179547148) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 1126010965705162826) (lf 8523604059) (lf 8523604059)) (lf 3178789)) (node (node (lf 127005875364007) (lf 891801246032773128) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 9076536752677232869390) (lf 14027399367) (lf 14027399367)) (lf 7584194637) (lf 3539313)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 88520082161676) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314768011) (lf 1107963581578444814) (lf 129207314768011) (lf 129207314768011)) (lf 140203773452495)) (node (node (lf 13624270987) (lf 7600977371862391160848) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 1098987171535028294) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 765702103854563364) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950812216)) (node (node (lf 7674638256168252833928) (lf 7600896313666168111132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 747672311913824264) (lf 3825541145) (lf 3825541145)) (node (lf 6241869907) (lf 9076689890457726533674) (lf 6241869907) (lf 6241869907)) (lf 2105593)) (node (node (lf 846764701413179532) (lf 9371846801737359360040) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516153) (lf 7305676342096147333132) (lf 516153) (lf 516153)) (node (lf 729121) (lf 135247849947240) (lf 729121) (lf 729121)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 5829873768000938803216) (lf 13355786375) (lf 13355786375)) (node (lf 837765199746654346) (lf 1098966829294845966) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832738445) (lf 7748380189865518874644) (lf 14832738445) (lf 14832738445)) (lf 1153054011731607728)) (node (node (lf 112709673787531) (lf 8043492068447412797464) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686289) (lf 141303619682408) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230484) (lf 8781559996377811468324) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139105067163835)) (node (node (lf 116560313417877) (lf 9371927859933582409756) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228341803) (lf 8781559980984648679432) (lf 4228341803) (lf 4228341803)) (node (lf 138003676356811) (lf 1107978974741200938) (lf 138003676356811) (lf 138003676356811)) (lf 3547567)) (node (node (lf 270353) (lf 8043681231726390607918) (lf 270353) (lf 270353)) (node (lf 14228750536) (lf 945832894810177548) (lf 14228750536) (lf 14228750536)) (lf 16242262246) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 7526983229984559317008) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460059301) (lf 909817295487451172) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 909808495837659156) (lf 114912858300559) (lf 114912858300559)) (lf 139104664576213)) (node (node (lf 43433863553039) (lf 7600770212876601507868) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622757) (lf 9076428662987640897544) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 1098968476817391652) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658288700)) (node (node (lf 10330573028833030774792) (lf 8043591150937750011934) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 9224443968341068857352) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 1107994367903989830) (lf 14832853205) (lf 14832853205)) (lf 3424537)) (node (node (lf 1368103) (lf 8855365006862502707272) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 666610817155891214) (lf 118210990497927) (lf 118210990497927)) (lf 66528037642313) (lf 3473761))) (node (node (node (lf 900812294652559497) (lf 7600833256674315042832) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026049810447) (lf 1071947981584711718) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125265038) (lf 1125981278891245588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1684415537855774774)) (node (node (lf 7600842263877932630150) (lf 7895981168451274506268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639143) (lf 8781316786604770230280) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 909818391442309158) (lf 5973385289) (lf 5973385289)) (lf 140204578889967)) (node (node (lf 6107160587) (lf 7600977379558972555294) (lf 6107160587) (lf 6107160587)) (node (lf 4228341791) (lf 9076464693983683182604) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 9076870052035007725642) (lf 6375989279) (lf 6375989279)) (lf 3227943)) (node (node (lf 1035927981531652230) (lf 88519813726216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 747675610717143054) (lf 119310502125705) (lf 119310502125705)) (lf 8389500973) (lf 3309943)))) (node (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 725160913396727822) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053962173263995018) (lf 6125057704176870785044) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 9372026984762366017742)) (node (node (lf 15944059559941) (lf 8043744265628499492880) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959783715651726) (lf 111057654333473) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1522263958689046546) (lf 9224137738959569895460) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 1153058410315055288)) (node (node (lf 1220629) (lf 8855274910680699322396) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 765686710423339016) (lf 12416639145) (lf 12416639145)) (node (lf 6376087627) (lf 909820590465564714) (lf 6376087627) (lf 6376087627)) (lf 3219847)) (node (node (lf 1302559) (lf 7527055302971760164908) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 765688909715030028) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1126030756914511976) (lf 1827025) (lf 1827025)) (lf 3522881))) (node (node (node (lf 1368199) (lf 6641530507245635469328) (lf 1368199) (lf 1368199)) (node (lf 1053944579064422538) (lf 747686058761961492) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 44535523106831) (lf 765693307493105684) (lf 44535523106831) (lf 44535523106831)) (lf 16443662547)) (node (node (lf 112710479126669) (lf 7895981166252251250712) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 135250735710316) (lf 16174686353) (lf 16174686353)) (node (lf 16443416787) (lf 945846088681275428) (lf 16443416787) (lf 16443416787)) (lf 140204578791611)) (node (node (lf 14429905049) (lf 7600815249972386922526) (lf 14429905049) (lf 14429905049)) (node (lf 12685107371) (lf 945830695518486536) (lf 12685107371) (lf 12685107371)) (node (lf 1126021967399051474) (lf 9003083058147849257002) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244301)) (node (node (lf 1319057) (lf 9298086850338686091310) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 76973062553612) (lf 1630279) (lf 1630279)) (lf 958573) (lf 3195219))) (node (node (node (lf 79791760605864921497911300) (lf 9371657637358869921808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 141298250907684) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717255) (lf 945837292588253204) (lf 131405532717255) (lf 131405532717255)) (lf 136905641074869)) (node (node (lf 81605370723237347941498886) (lf 8855148809891132719132) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685058197) (lf 7305550239107557474312) (lf 12685058197) (lf 12685058197)) (node (lf 14564384967) (lf 9224443983734231646244) (lf 14564384967) (lf 14564384967)) (lf 1153060609606975676)) (node (node (lf 14563877001) (lf 7379535385880762466334) (lf 14563877001) (lf 14563877001)) (node (lf 8389107741) (lf 7453124193896525578252) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 9224471024023693590598) (lf 14832804045) (lf 14832804045)) (lf 3162395)) (node (node (lf 1324087980348211239) (lf 91270270689318) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1035941177416278150) (lf 6272631653468280750094) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16846282987) (lf 3211631))) (node (node (node (lf 2885787659) (lf 7527055287578597376016) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510375) (lf 891806195512819754) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465169) (lf 7305658340891777351716) (lf 5436465169) (lf 5436465169)) (lf 136905775308983)) (node (node (lf 1187857) (lf 9297933718055750565916) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 6125057697579801018376) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 91266713714726) (lf 8120901657) (lf 8120901657)) (lf 140204578824383)) (node (node (lf 10404224882845128212490) (lf 8043744273325080887326) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 4228243487) (lf 7305649320498383061004) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 115455969525842) (lf 17114587355) (lf 17114587355)) (lf 3457321)) (node (node (lf 26940786663433) (lf 1125988426656464904) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9002902898769591320590) (lf 1663051) (lf 1663051)) (lf 69826572574767) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 89464347826477860678565896) (lf 747686058225090572) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486237360290619402) (lf 9224317870850037137422) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 140203907735783)) (node (node (lf 352267) (lf 7379517363785671557136) (lf 352267) (lf 352267)) (node (lf 105015105904807) (lf 1071950180607967274) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948559) (lf 9002758795676143108132) (lf 16174948559) (lf 16174948559)) (lf 9372063017957968363702)) (node (node (lf 79724190736521) (lf 7895990175650529263644) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388711) (lf 738665112659066888) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 1071947978162143270) (lf 14564368585) (lf 14564368585)) (lf 9445881518900173848766)) (node (node (lf 1946329101) (lf 8043555127638289121320) (lf 1946329101) (lf 1946329101)) (node (lf 17114325179) (lf 8781388846397831544844) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 1126015363751706706) (lf 17114587343) (lf 17114587343)) (lf 3326251))) (node (node (node (lf 4764803079) (lf 5829855753602429288464) (lf 4764803079) (lf 4764803079)) (node (lf 10994520702001000833034) (lf 765700456868823054) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 59928551710733) (lf 738671709728833556) (lf 59928551710733) (lf 59928551710733)) (lf 9372022478413690945710)) (node (node (lf 42333143932933) (lf 6862891440528599253016) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288670225) (lf 115459526295634) (lf 3288670225) (lf 3288670225)) (node (lf 133055269994707) (lf 8781541981979301953572) (lf 133055269994707) (lf 133055269994707)) (lf 68727731871803)) (node (node (lf 46731190509573) (lf 9150485866255372320796) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622837) (lf 7748524298456525225992) (lf 16711622837) (lf 16711622837)) (node (lf 8255135819) (lf 945849387216158762) (lf 8255135819) (lf 8255135819)) (lf 3293443)) (node (node (lf 12819095695) (lf 7379517380278345973806) (lf 12819095695) (lf 12819095695)) (node (lf 1548465) (lf 9002902897670079692812) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 1108016358136594540) (lf 1777873) (lf 1777873)) (lf 3260743))) (node (node (node (lf 40133315338247) (lf 8043483056850111528976) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926403964965) (lf 945844442366623764) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556239) (lf 7453376399873705295892) (lf 61028197556239) (lf 61028197556239)) (lf 16846315731)) (node (node (lf 918828891648401546) (lf 6346391615862070296604) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133053390700724) (lf 5460866824533992112136) (lf 133053390700724) (lf 133053390700724)) (node (lf 134704738771093) (lf 9224317882944665042980) (lf 134704738771093) (lf 134704738771093)) (lf 9372081034554964132026)) (node (node (lf 117659959279768) (lf 8043555122140730982430) (lf 117659959279768) (lf 117659959279768)) (node (lf 16845856939) (lf 9224317867551502254088) (lf 16845856939) (lf 16845856939)) (node (lf 6241869901) (lf 9224281872839343685702) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 3020201989) (lf 8043708259921224646714) (lf 3020201989) (lf 3020201989)) (node (lf 1468216364308684806) (lf 1107962482066817036) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16040911015) (lf 3391829))) (node (node (node (lf 110511187435657) (lf 7379454313390888255504) (lf 110511187435657) (lf 110511187435657)) (node (lf 846771849111306380) (lf 765703206922960934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131406606491847) (lf 9224317874148572020756) (lf 131406606491847) (lf 131406606491847)) (lf 1135041812513849524)) (node (node (lf 96217938927759) (lf 6862945485923151052828) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 6124985639985762959368) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650899) (lf 7748398214159633039398) (lf 16577650899) (lf 16577650899)) (lf 69827243728959)) (node (node (lf 6107160605) (lf 8043618172535514284062) (lf 6107160605) (lf 6107160605)) (node (lf 12685058221) (lf 6051198665889813790732) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1071967769371410506) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 127005338443943) (lf 738678858701897736) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 738668411462385678) (lf 48933166964745) (lf 48933166964745)) (lf 15772246187) (lf 3457393)))) (node (node (node (node (lf 1161938600137375748) (lf 3342715) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318121824393) (lf 945844441829752844) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221707) (lf 1107963581578412046) (lf 120410282221707) (lf 120410282221707)) (lf 140203773485263)) (node (node (lf 11476770955) (lf 9371783738148436525072) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 945864784204152902) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432081) (lf 7453250307880231714852) (lf 14027432081) (lf 14027432081)) (lf 9372058511608756486326)) (node (node (lf 7674566190327676371080) (lf 8043591149838238384156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 9076536749378697986056) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 891806191687614506) (lf 14564270233) (lf 14564270233)) (lf 1056881)) (node (node (lf 85837127663781805736230924) (lf 8043618178033072422952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 6272640659568023879692) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 9224471030620763357266) (lf 778321) (lf 778321)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 7600743184681767469072) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 88520216346638) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980237) (lf 9076536755975767752724) (lf 13758980237) (lf 13758980237)) (lf 111225898279994892218925104)) (node (node (lf 81000834017446539126980612) (lf 6420178589958019465240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 130852689133672) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369429) (lf 7748542328248197529636) (lf 48933972369429) (lf 48933972369429)) (lf 1702429936633724986)) (node (node (lf 98966516727957) (lf 8855419025868775440412) (lf 98966516727957) (lf 98966516727957)) (node (lf 1531963) (lf 7748542312855034740744) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 93465736970282) (lf 138003542139083) (lf 138003542139083)) (lf 3449251)) (node (node (lf 270367) (lf 9297996778346138517550) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 8781559983183671934988) (lf 1450145) (lf 1450145)) (node (lf 1925351) (lf 9224480056511715786868) (lf 1925351) (lf 1925351)) (lf 3195211))) (node (node (node (lf 40133315338245) (lf 6420178585559972954128) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926403915789) (lf 747687708901818404) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 8781541973183208931348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727597867093)) (node (node (lf 25839664226311) (lf 6862900449926877265948) (lf 25839664226311) (lf 25839664226311)) (node (lf 1482805) (lf 630578721601978376) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 1107975676206317604) (lf 16443416725) (lf 16443416725)) (lf 68727732084845)) (node (node (lf 31337759285257) (lf 8043564129339985739806) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 1107960283043528712) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 108858899759174) (lf 8389369941) (lf 8389369941)) (lf 3522833)) (node (node (lf 11544101029) (lf 9150566947541339553850) (lf 11544101029) (lf 11544101029)) (node (lf 127007486189767) (lf 9224443970540092112908) (lf 127007486189767) (lf 127007486189767)) (lf 1108016365720617126) (lf 3375457))) (node (node (node (lf 900803498022609030) (lf 9150341744470226436112) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189316623) (lf 945847192018108454) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1107966880113295380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440148023)) (node (node (lf 113811198697607) (lf 6715389547731715719196) (lf 113811198697607) (lf 113811198697607)) (node (lf 9002857885867424645268) (lf 7748299118475156291592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 891803992932794406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457138711704186634616894)) (node (node (lf 6107389981) (lf 9371783745845017919518) (lf 6107389981) (lf 6107389981)) (node (lf 16980091053) (lf 666609717644263436) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 1071967769371443274) (lf 6376087583) (lf 6376087583)) (lf 3309861)) (node (node (lf 819750800968704134) (lf 909815644542287880) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14564270279) (lf 9224110705267177717774) (lf 14564270279) (lf 14564270279)) (lf 7584194605) (lf 3211639)))) (node (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 1071945231396356108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053962173398221003) (lf 9003083042754686468110) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 140203773452463)) (node (node (lf 13624500363) (lf 7896125277042280857616) (lf 13624500363) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 1107994370789785670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 8781415881189735350308) (lf 1728595) (lf 1728595)) (lf 113643749955258445145505848)) (node (node (lf 172051) (lf 7822257242551085383708) (lf 172051) (lf 172051)) (node (lf 8120639529) (lf 747672312182259720) (lf 8120639529) (lf 8120639529)) (node (lf 6241869899) (lf 9224263843047671382058) (lf 6241869899) (lf 6241869899)) (lf 2105585)) (node (node (lf 990879889489035404) (lf 9298086847040151207976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516145) (lf 7453250294686092181516) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 137447141638248) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440961))) (node (node (node (lf 1171591) (lf 6198808649475800924176) (lf 1171591) (lf 1171591)) (node (lf 1053944579064430763) (lf 1107974028549603342) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 990906280989769868) (lf 747678908983590932) (lf 990906280989769868) (lf 990906280989769868)) (lf 140753663295664)) (node (node (lf 95118293049483) (lf 6420223625954293252120) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686381) (lf 135250735710312) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 9002920925262728740900) (lf 14564368595) (lf 14564368595)) (lf 139105067032763)) (node (node (lf 954862087519273109) (lf 6346436652957855711262) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8254906427) (lf 9002920909869565952008) (lf 8254906427) (lf 8254906427)) (node (lf 138003407855819) (lf 1125993373519118378) (lf 138003407855819) (lf 138003407855819)) (lf 3178761)) (node (node (lf 1319071) (lf 9150485876150976970798) (lf 1319071) (lf 1319071)) (node (lf 1671368) (lf 8781596011980690964492) (lf 1671368) (lf 1671368)) (lf 893033) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 7600770206279531741200) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 945846092506480676) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 8781559987581718446100) (lf 131405666967751) (lf 131405666967751)) (lf 139104664576181)) (node (node (lf 25840603750407) (lf 7822131141761518780444) (lf 25840603750407) (lf 25840603750407)) (node (lf 12416622741) (lf 9224002615577585745928) (lf 12416622741) (lf 12416622741)) (node (lf 65426781003847) (lf 1107975676206350372) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672121417788)) (node (node (lf 84628054252200188107194376) (lf 6863008537417445982238) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 5460875833932270125068) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1126008766681907270) (lf 14832853197) (lf 14832853197)) (lf 3473689)) (node (node (lf 30239724216359) (lf 9371873840927309676616) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 666610817424326670) (lf 127007083520135) (lf 127007083520135)) (lf 66528037642281) (lf 3490145))) (node (node (node (lf 1138699) (lf 7895981161854204739600) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 1098969579348983846) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 9076870022348193775636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140204444672215)) (node (node (lf 7600842271574581174410) (lf 8043555121041219354652) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515703) (lf 9002677715489687502856) (lf 1515703) (lf 1515703)) (node (lf 8120901717) (lf 945847188192903206) (lf 8120901717) (lf 8120901717)) (lf 140204578889951)) (node (node (lf 6107389983) (lf 8043699237328807100446) (lf 6107389983) (lf 6107389983)) (node (lf 8523341883) (lf 9224038646573628030988) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 9076897073632771997770) (lf 8523603999) (lf 8523603999)) (lf 3309863)) (node (node (lf 1384489) (lf 1071945231127920648) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 765690008958222350) (lf 14027399305) (lf 14027399305)) (lf 7315497005) (lf 3375481)))) (node (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173576) (lf 738668406630522894) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1053962173398212746) (lf 6272631656766815633428) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 9372026984762366017710)) (node (node (lf 24740152582149) (lf 9371927853336512643088) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959783715618958) (lf 111061479784522) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1522266157712302098) (lf 7453376408669798318116) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 1153058410180837560)) (node (node (lf 15944596496389) (lf 9150422815860589019164) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639129) (lf 765686710691774472) (lf 12416639129) (lf 12416639129)) (node (lf 8255168603) (lf 8781559999676346351658) (lf 8255168603) (lf 8255168603)) (lf 3227907)) (node (node (lf 4228112399) (lf 7895990184446622285868) (lf 4228112399) (lf 4228112399)) (node (lf 1564857) (lf 9002776796880513089548) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 1108019656671527016) (lf 1826977) (lf 1826977)) (lf 3547567))) (node (node (node (lf 1630343) (lf 6862891436130552741904) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1157516373631746068) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 765693307761541140) (lf 52232104534087) (lf 52232104534087)) (lf 2007283)) (node (node (lf 112711552868493) (lf 7600842268271616311320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856885) (lf 137449758998636) (lf 12550856885) (lf 12550856885)) (node (lf 14295916693) (lf 945846088949710884) (lf 14295916693) (lf 14295916693)) (lf 140204578660539)) (node (node (lf 14429905055) (lf 8043537107742221467678) (lf 14429905055) (lf 14429905055)) (node (lf 16845873339) (lf 945830695786921992) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051466) (lf 9076897056040585953322) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3293453)) (node (node (lf 1351717) (lf 8043618184630142189620) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1071933684510949388) (lf 47834058006599) (lf 47834058006599)) (lf 892965) (lf 3227987))) (node (node (node (lf 79791760605869319544422404) (lf 6346436645261274316816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 1071946882073083940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 945837292856688660) (lf 113813078204559) (lf 113813078204559)) (lf 139104664330421)) (node (node (lf 81605370723245044522893318) (lf 9150296715071022415900) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443220149) (lf 7748272096877392019464) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631495) (lf 9076897052742051069988) (lf 122609976631495) (lf 122609976631495)) (lf 1153060609606779068)) (node (node (lf 7969822190145161560200) (lf 7527109338470707314718) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 639588119879991308) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 945866979402203210) (lf 16980353237) (lf 16980353237)) (lf 3244315)) (node (node (lf 1324083581899038726) (lf 137449759055994) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1035945575462789254) (lf 7305649321597894688782) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040943819) (lf 3244399))) (node (node (node (lf 5033271307) (lf 7600842263873569800208) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510351) (lf 909820594022334506) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 7453232293481722200100) (lf 5436416017) (lf 5436416017)) (lf 140204310421719)) (node (node (lf 9346855575561) (lf 9371720694350722990108) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292327) (lf 6272631650169745866760) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 1071947978162110502) (lf 14564384981) (lf 14564384981)) (lf 9445881521099734106334)) (node (node (lf 10404368998033204068362) (lf 8855419026968287068190) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 8523341855) (lf 7453223273088327909388) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 1071972167417921618) (lf 14967070879) (lf 14967070879)) (lf 3195179)) (node (node (lf 31338833174537) (lf 725157614727577612) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033081294923) (lf 7748542316153569624078) (lf 50033081294923) (lf 50033081294923)) (lf 69826438094895) (lf 3473785))))) (node (node (node (node (node (lf 90119) (lf 3244411) (lf 90119) (lf 90119)) (node (lf 97318121824421) (lf 765700456734605324) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 78072574181390) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735759)) (node (node (lf 614411) (lf 7896044212248988041232) (lf 614411) (lf 614411)) (node (lf 96218744414351) (lf 1098971778372239402) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 9076545771971115532324) (lf 14027448465) (lf 14027448465)) (lf 9372063017957968232630)) (node (node (lf 97316511015053) (lf 8043564128240474112028) (lf 97316511015053) (lf 97316511015053)) (node (lf 2023607) (lf 738665112927502344) (lf 2023607) (lf 2023607)) (node (lf 16711885013) (lf 1098969576329019430) (lf 16711885013) (lf 16711885013)) (lf 1056895)) (node (node (lf 4093878293) (lf 7379481348182792060968) (lf 4093878293) (lf 4093878293)) (node (lf 12819292335) (lf 9002749775282748817420) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 9003083080138081812562) (lf 14966972575) (lf 14966972575)) (lf 3522863))) (node (node (node (lf 2617368583) (lf 6198790635077291409424) (lf 2617368583) (lf 2617368583)) (node (lf 1342097980676988938) (lf 891801246435426318) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027432139) (lf 738671709997269012) (lf 14027432139) (lf 14027432139)) (lf 62129856946281)) (node (node (lf 42334217805837) (lf 7379400274593406222360) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 1098993768604794962) (lf 7583703057) (lf 7583703057)) (node (lf 133055538430163) (lf 9002902910864219226148) (lf 133055538430163) (lf 133055538430163)) (lf 69827243499579)) (node (node (lf 83417800140907063963435012) (lf 8043699236229295472668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416524441) (lf 891787499989942280) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961290) (lf 945849387484594218) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3318163)) (node (node (lf 14966579343) (lf 7600878309163263246382) (lf 14966579343) (lf 14966579343)) (node (lf 1548449) (lf 7748542315054057996300) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 1108019656671527020) (lf 1777825) (lf 1777825)) (lf 3293511))) (node (node (node (lf 40133852209159) (lf 9371648630159615164432) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403964941) (lf 88520618999828) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197523471) (lf 7748524305053594992660) (lf 61028197523471) (lf 61028197523471)) (lf 2056435)) (node (node (lf 918828892453707914) (lf 6420178592157042720796) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16241836212) (lf 6051162634893771505672) (lf 16241836212) (lf 16241836212)) (node (lf 16443482325) (lf 90167202086948) (lf 16443482325) (lf 16443482325)) (lf 9298289549712696230074)) (node (node (lf 117659959230598) (lf 6715398556030482104350) (lf 117659959230598) (lf 117659959230598)) (node (lf 1126004373065261226) (lf 74774039298056) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8389369947) (lf 945864780378947654) (lf 8389369947) (lf 8389369947)) (lf 3440913)) (node (node (lf 10773132750418941878276) (lf 8043735281518988918842) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1468220762355195910) (lf 1125976880844734476) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16577781959) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 7600815242275805528080) (lf 110512261177481) (lf 110512261177481)) (node (lf 846773498580074636) (lf 1157518573862993958) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 81371109064724) (lf 122609439662223) (lf 122609439662223)) (lf 2023543)) (node (node (lf 96217938911371) (lf 7379454319987958022172) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 6272559592575707807752) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038151) (lf 765703203097755686) (lf 14967038151) (lf 14967038151)) (lf 69827243663455)) (node (node (lf 3959660563) (lf 8855274911780210950174) (lf 3959660563) (lf 3959660563)) (node (lf 12685058205) (lf 7305577262904345001996) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 1098989367538286666) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 127005875314855) (lf 747686057956655112) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 8781388847497343172622) (lf 57729259986953) (lf 57729259986953)) (lf 1126030764498567338) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 1157540562351046668) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 1125977980356329486) (lf 129207314800843) (lf 129207314800843)) (lf 140203773485231)) (node (node (lf 13624254603) (lf 7600959357463881646096) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 108862456528966) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 7748398213060121411620) (lf 16174948553) (lf 16174948553)) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 6863008536317934354460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 9224110701968642834440) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 891806191956049962) (lf 16711884953) (lf 16711884953)) (lf 2105599)) (node (node (lf 103914386137229) (lf 7600959370658021179432) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 7748380185467472363532) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 130849266565224) (lf 761945) (lf 761945)) (lf 3350935))) (node (node (node (lf 1122439) (lf 8043465042451602014224) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 88520216379406) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 9224110708565712601108) (lf 121509793849485) (lf 121509793849485)) (lf 140753663541456)) (node (node (lf 81000834017453136196747268) (lf 6862900447727854010392) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686383) (lf 141303216980072) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 909817291662245924) (lf 64327135158293) (lf 64327135158293)) (lf 140204713140459)) (node (node (lf 116558702772373) (lf 9150566931048665137180) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094124075) (lf 909801898499457032) (lf 4094124075) (lf 4094124075)) (node (lf 122610245066955) (lf 1071950177185366058) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 270365) (lf 9371783754641110941742) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 9076707888363561631756) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1990887) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 6862900443329807499280) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 765702107411333156) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 9224263830953043476500) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867061)) (node (node (lf 25840603766799) (lf 7379409283991684235292) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 8781280757807751200776) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1125990074984235044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727732084797)) (node (node (lf 48929945329673) (lf 6862999530218191224862) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107771) (lf 1071931485487726600) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 1071965570348154950) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 12080971941) (lf 9298140900131284402234) (lf 12080971941) (lf 12080971941)) (node (lf 113812943986823) (lf 9224470992137856385036) (lf 113812943986823) (lf 113812943986823)) (lf 8121098345) (lf 3408225))) (node (node (node (lf 900812294115631238) (lf 9297915697060171284496) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 25841409253391) (lf 91270270484518) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781587041621250719886) (lf 1125981278891212820) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 69826975031351)) (node (node (lf 6420178585566483398790) (lf 6862963500321660567580) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 666607518621007880) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 9076689888258703278118) (lf 5973401685) (lf 5973401685)) (lf 115457138711704186097745982)) (node (node (lf 3959676947) (lf 7600959365160463040542) (lf 3959676947) (lf 3959676947)) (node (lf 4228341815) (lf 666609717912698892) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 1098989367538319434) (lf 6376054863) (lf 6376054863)) (lf 3162407)) (node (node (lf 1035923583082487942) (lf 945844441561317384) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512009) (lf 7453232281387094294542) (lf 13490512009) (lf 13490512009)) (lf 68727060930637) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173604) (lf 1107974028415385612) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 981897982156300426) (lf 9224443971639603740686) (lf 981897982156300426) (lf 981897982156300426)) (lf 131407143362735)) (node (node (lf 909820592747806859) (lf 7896134284241535614992) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8781505959783715651750) (lf 1126008769299300422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1522266157846528083) (lf 9002776810074652622884) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 113643749955257345633878072)) (node (node (lf 5570207763) (lf 7896044218846057807900) (lf 5570207763) (lf 5570207763)) (node (lf 8120639513) (lf 7453250292487068925960) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 7748542331546732412970) (lf 8255152219) (lf 8255152219)) (lf 3162371)) (node (node (lf 990895282853224596) (lf 9298140890235679752232) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1056831) (lf 7748398199865981878284) (lf 1056831) (lf 1056831)) (node (lf 1827037) (lf 1099009158747635816) (lf 1827037) (lf 1827037)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 6346382602065745772560) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 1125988427059118094) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 7305676346494193844244) (lf 1695823) (lf 1695823)) (lf 16577896691)) (node (node (lf 112710479093899) (lf 6862945483724127797272) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879653521) (lf 137449758998632) (lf 11879653521) (lf 11879653521)) (node (lf 14832804051) (lf 9076707901557701165092) (lf 14832804051) (lf 14832804051)) (lf 140204578857179)) (node (node (lf 14429708441) (lf 6420223629252828135454) (lf 14429708441) (lf 14429708441)) (node (lf 8254873643) (lf 9076707886164538376200) (lf 8254873643) (lf 8254873643)) (node (lf 9224371956933029675210) (lf 1071950177185398826) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529)) (node (node (lf 1319069) (lf 8043708253324154880046) (lf 1319069) (lf 1319069)) (node (lf 1736904) (lf 9076743917160580661260) (lf 1736904) (lf 1736904)) (lf 958569) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 7895918111459421437968) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059277) (lf 90170758856740) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 9076707892761608142868) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028053)) (node (node (lf 43433863667727) (lf 7895918118056491204636) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187381) (lf 5460875831733246869512) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 1125990074984267812) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792886373586534460)) (node (node (lf 10268876937) (lf 7379517371482252951582) (lf 10268876937) (lf 10268876937)) (node (lf 4094009373) (lf 6051171644292049518604) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 1098987168515063878) (lf 16980353243) (lf 16980353243)) (lf 3490073)) (node (node (lf 25841275035655) (lf 88520216551438) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575865450695) (lf 9224038647673139658766) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 62129453998121) (lf 3514795))) (node (node (node (lf 1006739467) (lf 6715398548333900709904) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 1107976778603741222) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 9224443974938138624020) (lf 5436465229) (lf 5436465229)) (lf 140204444672183)) (node (node (lf 7600842271574581174406) (lf 8855211860285916020764) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577405111) (lf 9076464691784659927048) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 945847188461338662) (lf 5973385241) (lf 5973385241)) (lf 140204578889919)) (node (node (lf 6107389971) (lf 8043708244528061857822) (lf 6107389971) (lf 6107389971)) (node (lf 4228309023) (lf 6125057699778824273932) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 9224471026222716846154) (lf 14967070935) (lf 14967070935)) (lf 3326247)) (node (node (lf 22542605918217) (lf 1098966828892192776) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270217) (lf 765690009226657806) (lf 14564270217) (lf 14564270217)) (lf 1957999) (lf 3408249)))) (node (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 828759099802157192) (lf 738678859104550926) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679437) (lf 7305649324896429572116) (lf 1679437) (lf 1679437)) (lf 8855513644349823500462)) (node (node (lf 24740957921293) (lf 5829873772398985314328) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 111059332300874) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1522266157846519826) (lf 7748524313849688014884) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 2056315)) (node (node (lf 29139004497941) (lf 9297996768450533867548) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 8781415865796572561416) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 9002920928561263624234) (lf 67626072694859) (lf 67626072694859)) (lf 3252619)) (node (node (lf 6375596047) (lf 8855220876281263800364) (lf 6375596047) (lf 6375596047)) (node (lf 1564849) (lf 891789699013197836) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 1126034055449444456) (lf 1810649) (lf 1810649)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 7379400270195359711248) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 765700457271476244) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556295) (lf 8781415872393642328084) (lf 61028197556295) (lf 61028197556295)) (lf 16846348531)) (node (node (lf 112711552966797) (lf 8043618169236979400728) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953269) (lf 137447611514988) (lf 16308953269) (lf 16308953269)) (node (lf 134704470319253) (lf 8781596025174830497828) (lf 134704470319253) (lf 134704470319253)) (lf 9372081034555501134042)) (node (node (lf 14429905031) (lf 9297915704756752678942) (lf 14429905031) (lf 14429905031)) (node (lf 138001394393259) (lf 8781596009781667708936) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126020867820241098) (lf 7748542346939895201862) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326221)) (node (node (lf 24741763391493) (lf 8043618185729653817398) (lf 24741763391493) (lf 24741763391493)) (node (lf 47834057990151) (lf 1098955282677825548) (lf 47834057990151) (lf 47834057990151)) (lf 958501) (lf 3277139))) (node (node (node (lf 92918464454791) (lf 6420223621556246741008) (lf 92918464454791) (lf 92918464454791)) (node (lf 846773498580123812) (lf 1107975679092113444) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131406606491851) (lf 8781596016378737475604) (lf 131406606491851) (lf 131406606491851)) (lf 1135043461982863572)) (node (node (lf 87420906365067) (lf 9297870667660967264284) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148056213) (lf 639585920856735752) (lf 12148056213) (lf 12148056213)) (node (lf 14967038163) (lf 9224471005331995918372) (lf 14967038163) (lf 14967038163)) (lf 1153060609204125884)) (node (node (lf 2080612371) (lf 7600896314765679738910) (lf 2080612371) (lf 2080612371)) (node (lf 12685107373) (lf 639588120148426764) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 945866979670638666) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 1324087979945549830) (lf 725156514947497992) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1035945575865442438) (lf 7453223274187839537166) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040943787) (lf 3285391))) (node (node (node (lf 122891) (lf 7822203192758487072784) (lf 122891) (lf 122891)) (node (lf 131403519221931) (lf 945849391041364010) (lf 131403519221931) (lf 131403519221931)) (node (lf 7583965201) (lf 7748380198661611896868) (lf 7583965201) (lf 7583965201)) (lf 140204310323415)) (node (node (lf 82209907429036952849072140) (lf 6862972507520915324956) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564855) (lf 7305649318299359805448) (lf 1564855) (lf 1564855)) (node (lf 14564384969) (lf 1098969576328986662) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106302)) (node (node (lf 10404369013426366857226) (lf 9150566932148176764958) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 12819325111) (lf 7748371178268217606156) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1098993765584797778) (lf 14967038159) (lf 14967038159)) (lf 3244331)) (node (node (lf 57727112241161) (lf 725160913262510092) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500821782538) (lf 909805197034340366) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1648386740367253550) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p27529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c4618181489b9302246e44f0f8f4e0f2272dc6ad1cb6127a786c30305951e163c286ad0f1e2032785c3c90f4300343d088050e313ace4028eb29e131b8c30147db900a1f6a6f9ce2f03c1296e2dc8df314b52aae55585bb156616f46f98a589e0f14942024def811237ba782c425048e275272ac2ef03c137f610581cc93ab395411448938116098a43dc3f90769214e43d889301ae214a441c9d310b2035c44149d381a2034c4a649b1936227542fd89d2911f2524447474381ba00346fe87429e0706bc090831302a9194e32985b29e030acc0874eff8c0210046f687e09dfb15ec3824efb85fe0b2c1c181409d5b12047564ef9891215542d5462b8e1a18aa77bc491021d3bd615982629de705240a2802f06460572778c35b0da93bbe27f857f090616aa776c03501dd3bae0d6847701ae1d262ca8749034538ee0068e3b02f53ba631d84bf094d3b9e3bb81de862b02340084205862a08123a5c7d70e9503fe153847f01fd260e271814292db0fbc1da49218c6e16ca470c96d126624840ba88e092db260c4b6816513a13b961f7806e930705b40b189829dc718f42d94ee1866e08a276fc5c30c353b7604a8e109db700b47634ed9812a004276bc09300211dee3f3877a8ea71fec3a94ed58f2a0e62769c1b102aa040c768c7530ff61d1a3c5c8190f151d5e3eb87569d9f024c40847498ece1f32397c72f0e911d9e40c87668fdb20143f64ecd8416073a765c157028d1d3626683b88e671ccc3a64ec980620042408c0370021203e01e8010817302e4008462d854e11fc31647f786b6154434b86d70fee1d66408880e8c471ccc3ac46218c4616b43104ec781220042762c083080137ce31e8df29d87127c3dfc00d0f7e1f7c3904ec18b860f7a401c77f0f791dbe02d876f0e6b200c39a4e2d9c460f1a3bbc7771c5a0f1a75fc03d07bd3af628f849c91f70e0c0d448ef8562072410a435986b20d3c1a588fa86b323bc1ac891e9d77157c0cb4eb987960fe275bc2ab03c608720cbc1b7032d25be4b78538915b034c06888ac9d6b18e42d94eb38f420f1a758c505099d393e1378e4e8d17120c2bc8eaf0d1616ac203850507713a8638a8ea08c6b1c5431a4eaf8aa615541dc4ead880e11b2458c8b1019e22f23c9c79307313aae16486490c7a133a345c4830d1616aa4b7c4a3094a191429e494992de034c068894892df25bc06789b09d533aa41cc468b87da11b21e7c3cf00211a1e34385af0d151fe632182c88fab1ccc3ec472d8e5a1fe205fc1b70ac602fc0cc47c590221f12398c7310faa1652754c791102f206440b4ea7998a148465c4ea58a161a6a751c7bd0ebb1fbc3ae42fd8686191c17e82c49d43123c31a4e9f86860bf474ec6470595280e5018a01075d3a6e15883650392097274cc1c9043d1e263fd87889d2f18fc2d94e958bc616ca749c5091d1d3a462e585b29d1f14341db4a3d947628f41d74e8d8afa14e2745c5610dbd299e5328a67075d0b961728e898412073a743c5db1ce13a1666f85bb19ad310661e85bb18813a0e20f84029d030b7c0964def880237bc1144e7f8bb617142d94e7d840e0eba70dc25b04b20eba3b8ce1b0ee139ee3d787bc9cf31d8473bc7cb101539d606e8e6b0f4539ce6dd87ac9ce3170c2d94e6f8bca16ca736c5df1cc939ae3f787429cd309a47304e678bca1072732c5c10b651c6e3d0871b0f5a1002730c5e31cc1398e27084a88f1b20643c64e61868a08ea72fc5db0b651d962e18cc88e3f1d0c38f877303b91bc638386f0831b1c242a88399031a1e4c40887648fcb1c3431583990fca1f9c3cb4e5d897a129a391c005000606043af87230f62101272dc7bd100f1fbc4034e59811a09540604e578c8616ca3dbc8190f6d39566f78df49ca7023c21680c29ca31df41134e4f9c8e39366fb877c9c970bac0e84e498a46387a714ce2907891e9e3e587a69c8f0204722c26f0455390e0458dd69c830fe41db4e3f822a006471ece15001a38ee6fe875c9c73055c0974e15822a385271bc0931bad1cae39587849c6b1e0c393c00d0e4b1c9c3924dc9880a37bc6e44e339bbe0f12718c72b0eed38be3bb83c91c5b1cac3d44741900a1d02715c4e3007a0522714c7a70f961dd2713c4ab077138961e28e2387c20ed2710c49f1c3b38741e44e1f89aa0f246d98e1d8f42386e40287ba8f5f1fbc3d74e198c8e16ca70bc42d07711d6e3ad874f90061d3a70ac18502fd384e1fc8e11805e0042707c02f04391f063e587c09c1b101c1dc4e0b8fbe1efa704c02b03bd381e13882269c0b009c13b81e09c070454094c185003204a23b5c8030ed51ce640187389c03100c6ffc00d0f5e37f63f7871c9bf704140168df9811603ca6fbcdbb03b937d604484029bd3022c6f44ab98b6e2ae26f9c7130e220b843304df19bda10126f7c7831bdb1f2c3d94deb810e10126f4c0390021379e08283f89bcb10fc6f1c4051bc30f246efcdc50f593776045810501e5376e11e82269bb3138c1ef4dd7806a00426eac01d010e09342128dd3830a02ba6e8c08b1b9f00b40084dcd811600426e5c1e11b7a08aa6e4c0850455371e3c1822a9b8b20143d0477f8fde1dfa6e1c4e3095137066db8dbf83c236f63be8dbb900a1dc26dcc43f079136de0428271045536d61f083b69b67046424f4db1805607826d7c5c90d09) (q (ReplayFast.packedGroup 6 0x9a458a4f979ec6107c01f85cb09a20f7c21b80890772148408c84ab1f2b10147c9ce7b09393bc67788f629f23176c75a4f8f8efe3c0a755c5211d553e1e73d84049f071efc24d4eff81123bfa7b1cf631eee16f477e8f871f063e3626a85b519413bfe2008eff0f6a17b47c5c72b044d3e261f783b69f073e0c7c3c2710d8a341a73ec3eb07b51b16044841f0bea17ac113877d0f061f6c3e08e7d0c011b0e36285b10d853e0e13880891f063e1c01e85b50112089c12385ed17023bfc2228dcd17c53e1e3c18ded1f0b14842014f838b6a09c420f85f50bd625b41138b050efa008c6dd87db03c219be33785fe9f0316d46644f7f84e6089a7bece0b09353dde2de8f769ef73d1c6404f7989020ed27bbc5b519013dd621f83c08ed31da41cc4de3886e378a7b9c26f004e07827b8c02b078d3dbe1db83b509fa156c2d54f6d82ae01c27b1c5f71ec61f5a7b5c3e109560eda7b1c5b51ec53d9e19682ef05953d8e7a48f630b7a3284752c02b1d4a3d9a7b4c0190e4d3d9e29087d91bea1eec20f8e2d9b8a38b27b2ce0b0fb13d8e26a85bd19413d263238e869d9b09bc1134e7d87fa0ee424bc4ab092d386e1f383c69bc31f046f6852102323d22557c1f503990b9e2da8ef101123c041738d4f09aa14843ec87bd0efe1ebc6fa84050b76107c21285f5086e11046cb8bbd044e30241708269011603cc1dc83b51d9a042426083f885fb00a42208de108010b9e7808aad155e3bc42e58e7d0a421f643de87af1bea16ec2128d97177a0b8417382fd1c36074273ec647155a2abc26883030fee051c74f81f1058e0cf41918e7c9ec300843934f5f8f863d7600a87289eb7176c70c4f59867a0b227abc5db1d13171475a42e785ce3a227aac48d02213c3617481d09e070cb4114443388660ee2780c5db0b8a3862778cef11dfb16d42de8cc89de316d47784ef78dc21892778c5db0b8a16f42dd85b30c72332a775c4d1086e0f7a759c52107b60f7421b84d11d571014752ce7b0fb1341e29087d91cf637d2682c29303dd33b61b686de97e7008407e80130e3a1cec0564b15860607ca3fbc6471e191f5e04482210fae1fdc7528d0519063acc29087d90f761ef46e287af1bea10142db841f1a0e3b2c1dc83b519da141426684c707c211041e38bf3003e009458a82e11d56073c0e88dcd067a08441314ecb8bb6170c75a4eb39a0a176c26a8ced0b863ad4756c5b71a0d3a962da87f69d170d7c1314cfd86f63baa458c731103d1fde3eb8089190233f467d8647116214843fb87d90f7a1dfc3d784030bea08a419682c891630b843f748ad880220661f0841f0769201675987188fa700a43e947f78bb6135467585c31d6a1fbe2dd8cfe8fcf0fbc019806c8fbf109420047d98a4236ca3ebc5bd0b7233ea3e9c44107911f46339849f0dc2144436447cb8aaa14ea0d7c7090fed06360d7818c8f3b22b4458478f89ee3c0a377c7091de11a5e38586968d2b1c2c34a46ed8e0e1bb2375c7070ddd1a4e38386ea83671c2c34941038366040a0aac1b102a905460d8815082a706c40a946d38e121b4a36bc7090dad1b5638486d48c531c3431447878f3a1e1a3b4c7d70ed11ca63c787288ec71e3c3b1473f8f1e1cfa3b0c7cb0ec11cf63e5873c8f731f9c3dc47c790321f1a3afc7df0ebd1d463ef87508e771fbc39d4737900a1cda2cac7d90b291f3e3e985948f9b1f442ca47998f9e16523cbc7cd0b290e663cc83988e2f1e5c1cc400d8e2e0032394c72900191c6638c800c820306cc08041a3835a068a733c5791d591c3e3878efc8e271c4c7524dd983763c0247dc1bb1ded03fe0d980fe8c5b1c3431648ef807a37623fdc1b511f51c5619088ee8e231c4474541138376044a086c1bb021904460dd8110821f06ec0874195836e06520c9c1b7032506660db81988c671c5431946318e2a18c2317c7150c5d05760dc815c8dbf1c4436f469d8e261a72382c70f0e091a6e389869a8d331c4c34c41a9836a06a2381c70f0e051c0638787008dff1c3c37f46fd8e1e1bf236ec7110db91b6e38886da817f0dac05f47d5812a399a3cac02f1d95080e10183990f2a1de63fd87788f370e642ca87d50f35357e2de8d5e9ea716e47a8c5bd1ac53d0e7a18cae8f231e441cc4f4f87321e743cd4cd38b6e334a7a6c5c308d23d2e01c83de9e9337d4713c49d083e389a7a3c5b90b6a320a7a2c5b519793d0e2dc85b5196111be26a851f08de001c0048f41880a11d673d849e88df135428f846f00163882237c4d50a3e378a14fc4750b3611ba14cc299073e0a7a773c02b1dcd3cfe2f186450b653c4601d8f109cef00a46f14811812220423d9c6ad1cee1eca79ec029088e3882390c72100193cee01d81489e7303f406d4f378a46127279ac5df0b653cce32485b28e8b1f2c3a24f318a4636ca38ec71d00193cbe21684189e5b12841db49718d2219c2448c97101a22242795c1ff03bd3ca61e486710f4a1fc63ef87f090131f7c4044f278066004242bc0d301ae215a792c26f0102376a791c3c91e4337143be4f1f857a074278ec21d039d26d64b889b5019e22423eec3c90c021f743d14f1b805638a46d84f159e2a0f223eec7ef0fb93c666ff84049e2f1b8c3564e1580f23852783c0871e0d1c9600687250ee937ce0158df29e2b1e8c37187ef0fba180a789c2430451) (ReplayFast.packedGroup 6 0x1e863d083c48e7f0b24163832d05de37022fec0f901e20ab408945f580462c922f5c43f08010b9e17385eb0b6a1b1411085ed18023d7c31c82e103a2073c1588df88bdb1b1417385b50b7617b42fa8209040e17f41708ab315621f5c74f83ae8cdf1cfc3da45fd811237843c186471e0517d604481cd047a37843c187f3044e09a40f781ed0b960bbc7d18eab0bfa19ca2f6c5b50b761b140448ef503ea2c541388fa1044e17b42fa8de11a0e1dd43f0866f03b52c560448cff162a378431c87831e053bd604481cd039e08f458a82711f6d2c561708cfe8bd7111413985ea955f1b4c3ac8792937338d4114448b8e761c72173c48b05ce1b1433385b50c8a16ec7de8d968fdf08f4557448b85ce16d43f78ef50d8a176c32285b30b8602247df8fa7044e08ac11e8247065a07340e88f5b0916185430985bb0bda3a8458a844113713e9e36280890efa1e0c6e28ded0b763a8401588ad1f4e3f146054fbf8d8a19143338fbc8fdf16d436285db0c8a16cc2e286670fde19147de4ef58d8a199c2dd85b51f7e09bc7d38ef5048e0b8458a4ef581121b142ed86450b66170c33385bb0b6a3efc1378fa71f823a84605802b1dea07340fa82df18d604547e38dcd065a2efc11480191c693f1e3228b1505960bbc0ef80190e493bd633386c50b7616d47df85db0c8a16cc2e18fc11d4200ac1378c0b01123e9c77a832d04521e0c7e2cdcd177e0b7c7b28c6a9f8704543934ef581121b142ed86450b66170c33385bb0b6a3efc1378fa706ca3a840158c0b04d208847ad8613162a026477a80f703360b2c16f813d18d63d8c00c8185022a1444390875f02f93f0636286670b7616d47df826f05c23e9e2da85bb0c8a088433381cf03a20ac47d38c0b1f8237341314fc183a20d7c32282c89f4f12ec7d383b69f7f176c32285b30b8a33fc7dec4bb076e0b847d3c1cf0cc60ca43894b15977e373460542e785ce2c547d34ecb86ca0aa41d74e898b860f6a58ace8905ce2c5436280891f7a07d42da8f5f1d96351c01581dd0ee61dfc113823d05c207427dec6c505ce073c1708f5e9eb71b2436085571f3d3a2617385b50bb63d7c7448cf4941f283c50683ae85cf2c5417386c5011216ec2da8d9705c2074411e8fb685cf3d6c7da82e69f7718e432e86c69eb72c547ad85c31d42170c3628fbb0b6a192c7d18d069f7702242fa8fb7844e3e866f087829d4316ec2da8d5089173a8415c83b5091618d27b4c41f12d93d662dd85b5177d1f5e32382d91eb10b9e17387d69bf33734164833d04c5377617081ce962b2c546ee8df91f4d3d9608a8f689bf32c546ee86c50bb616d47af8d470c723ad42e28cf5005637e43be8dbb05c2073c16381f505de077a6fcc0891f4122b601488ac9bbb0b9c3eb826f04d21b142dd85b51f6e3e8c6ee8df907c20ed420f8d069bf33ecc7b287a49bbb02246838eab083e109421b83b9076a2e7c2828df91bba04241fc4fa3811213546a88de10c723e8a7dcc2bb092618d27dbcbf91f6b13547524fb389aa3dc27d2c1171ebb008c7ae4b15962a3e947d3c5b51af93aa675486ea9f4b3b2c7afc5bb0b6a35fa58acf5f05ce1f5c58a85af0d8a02242dd85b51b2e37847d1c7831f430b84781c1d1059208f47814f8b864208727afc2e70b861f5c58acf5b0d8a02247af85bb0b6a365c75a85210232100c3d88e0b162a3dde255849c9ebf022420f896d077212ac2dd85b51b2e2d2426685210232008c6348f5f09393bfe2dd85b518153a8675082b9056a073258ac64705c20b2452cc6b30cc91b1636285bd14b216d458a85eb087e00f46504b1584e209cc640803717c529662da8a590b7a1b1458a8f770bd53bf67c587b4962b1b142de8fa514b209c41398efd0b6a3bfc1238c81162a3dde21f8ca0962b37bc19687f694b32c542e58fa50d8a29642f5843711dd296658a85cb1f4a16f4362866704d209cc0f781f3063616d42dd86451f4e2f8c52c8a5719963ddc1ed83df07da0fac38984dd0b561b6432f4f7794ae296422b8fb29dff2f8c6e68b80962b16d47d285bd0d8a3bf458a8c8104e22f8c2da8a591f4e16ec32280891f4237347d18b810f6a091c7c54efd883e3e9c1dc45eb81123bfc2f585f50c02089c39587e28d8b1b1477e4e7f85de0b1a362c6c50c8a39fc7bb4fb38c8a129c25284d71f2d3ec622a8e7c9f5f1b1c360838b0e1d3eae36486bf06c61b7a7cfc3690dbd3e7618f86988d8b3ddc36285bd197e176c2e286c51f3d22b622088ac9eef16f47ce8f771f4a19142da8ca11f4e3eac25385111bea3eb620f83b89f5719143d68dc5094a13447d4c3b707c23dc27d3c5b50b7612ec6654fa58b6a16f43628cba915b22b41e24fa3894e0ecc288841f1be93e762de8f9d0b6a1d946648e5f8c8a397a7d0c64507da0fac6658a5709763e5c2534f9f9d6a33062dd8cc09f3b1b142da8cba9f3714442688f629f33085c0354f978a5614c42d54f8d8d8e1b7c1cd87049efb12ec1dc4f638c8a12a2778c10701812c5622282731dfd1b162de86c51f1a341c2de8ef10d8a3e3420f85bb0b6a332c65083b507720f8425584cd1eea30943d281171ef91b1658a8d07162a3d8c77885bd084a107c01f85cb0b6a1b144b68b8104d209cc0f781f317c60c6c10f808b056e0ac40624b159ec600fc2e58ef109a20f7c21b8f971dfe))) (q (q (ReplayFast.packedGroup 6 0x284a517c5b5145d42760dd81b5075a0e8407a80f1006e0a5a819c4d102853fc60a08145007a13b27ebc03501e128564f783e7154903b685590a7213a16741d581bb036a0e9c2d483ad074206e4003807500fe01e44fe8a0f216240cc29a8a09140a42cc50a87030c6642d421b80ed01de09a47eb90b703ea07743ba806d0f4e3fc285bc1bb037201aa7ebc079140a282450885a7075606d40db85a9075a277c10e83f903fe0f9c4738161127103b65028a091422169c1d585a9075a00b407689df043a0fe40ff83e71fad42d65028a091422169c1d581bb036a16a41d680f1005a277c10e83f903fe0f9c4c9898f0bf22642859c1bb036a0a3423180f4a16306ec0da90af8072117407850ad87c201b2855d0a5213927ce4f985bd13c9429e04290a7213942a60dd81b70181429e03c8a07214b06ec0db8e52a147428c04480831449428e53e80811451428650f85bd145d427e0dd81b701854276850909ea137427484d50a1810e42824c1c1b50372260a850c1bb036e01e45058e591543294c2de8aa0a13f021c0428a7ca13b022403d8a0aa137281c03e8a7ca1331d4c76a509786b61b4a84ac1ff14ad424e31e82c6a123033c50f508f837606e40fa805300e6277a846c6bb0e05422e323833d0d813fe618e81f09bb30c8418c81f081ef154c2bb8ff881eb03d400780f684cb01ac03884911bb1098613083a504c9422601484411e153b46153847f0c55054e18b84fb02a63b44080508789fe13b2842c0cf06f6068a75bc31b1d6d420e18b81b2a10300bc0a4413d8c9204f4165907f870606a426f907e827b19241c4813d035241fe2be84a89e6f046479b507d885a0ed283dc5b10b5a07cc0f882c705960e04155832105ba0eba12dc5590a75096612c825b075d1a0e1c585810d061c1283cc09308ba106230fc3df0c3e18842ed90109a0b00dc2e28d04a0ef17742318418a0eb00ec18481f2a0e70acc0e64485890a18ba2c4c6db0dbe165c2ab87050d910e461c88589035141c614283aea0bb095411b8239200a4172837c5e5071e0e147ec506d8bca0e1c1bf8fd89f430e3c7d0505f8d861b2431c86dea0b702542f2905b03a2073411c835d20bd41ae1b18238a0d316141c587008c37186c31282af0c69419e1dc841b076a14142bc8553090616aa832c5e5209e1f541ed83df1df315dc77c50638b062aca82ec2551fa2416482e81d09f2b147c7ca4fc19f821b4a82ec35d20b941862ef8236a0bf17947ed82370702417615583aea0b7074419081cc8427084c0e7505984aa3f4419081d0a05700fc81550558416415282bc0370b8a0a4c0f95055839a0d940e7505389d6051a828c03f07bd413e04a8418a09b1a1434685010d393e862c28fa0a0970c9c0a050498062083c0f64dc18b9637027a0c51f1e81411e26a8eaa892714d47b142b984760d7c11b42b584f60ae415a81ef001e08da15dc493057618ca77cc4ff1df141162228404867f0cfc11c504388560fb42d55041812a17942e5803f1fb207bc11b837f207f0c6c81d503d853e00fc2c3829f08e2172c241813d07b93f6e2f28fdaa0770ac41af83aea06700dc8195037837606e40189036a073061451d4fe9836a06e47f45037841601aa740c1b703723a0281ac3450a7540ce14380eea00f171c803503181021ca2817c1b7037204ba816c649094940ae2e583daa05312f41dc83b7094a129c1fb85771df1409e27e90258afe16aa811c5350835408632382c88cdb36ec6e2802b1ee219b40ef501f85c20b1280ec647058d406e39281dea0330dac0cb4aaf8a021a6a2c9c58f0b22164c3518375155d405e272864109494056194869c86230c4432781b2a02316048085013827a03da808c38b0d061c02807c50f06560572806c50f0a061a1a805c63d05ba0b12804ceb50dbd401e01e84eb07bd1fee2c187fa8cab19541b485b30bb61b72732c63f1cc940160468237070208e2765c5550ab6129a088c0c701860acc0884a5b94b63b2a7b7ca5b1edd3e5e52d8f969df3296c77c4eef94b63bba345ca5b0d1516ae52d85aa875f296c1d7500380520f12800c511086e10727ffc5230d593ff67f789809ff7059448f49af8bba16ca4d6c9ad135e1a844d549c388ba10724bac2471f4d25162ba837d0f35249e493897502c6270a4a1c8c5128a05b44a14ff9894214e27fbc4a107712aae06880cf1df90416082806c94b7296c5554ff5866e08aa7f9c4bd07713fc61f083c49fdf273c0b189309fdb065c06449978d9a265a7f5c525066e37227f4c30302813f9e04680c49fcb1cb43e64fe3807e07c27f0ce0b09393f7e04080da9fbb1b8c72d4fdb812a08e27ecc09504753cbe0478f2e9faf26444c985fb130d3f561f08ab894b716d452d4ab9888200a47198ec494b72ae42da8a5a9fa700fc1ee4eb3810e3aca7e8c25503993f3e0e4825e9dcb00cc7724fcd83f207727e5cded1be93f2621b8df29dfb022477e84008f0b1e141154fc784ee009c0ee4fc580660f727e0c7590f3137c66f887829f7f02242004bf380ee2fca7dec0fd10bd3c8679082269f6f082c01881ee9f4f01ec1134fa3804a1e827d0c6190e093c0e0ca819906ce04c277ac59f0b321424281896e9bf3154c29e4de186d6098a6e0c03f03e52c5614c829b007e0aac0f84ab3871a06a2558c069064e05723ebc3ed076d) (ReplayFast.packedGroup 6 0x97c1338217011a079411d44f5836e06ec42282a709f60c5c385864b035613d228ec6151d69145e0db81bb108a0eb42d482a112621a8c497831709f618d449682a70e16168c1d386dd0dbe18e432581b511b20dcc0d586c90bc6176c198832f09eb3d3c40083978b9e1a5a198ca851502189c54142a1836a06dc46c83730d460d3c198892f0d960c5c27d82a10d861c240db81bb108a16740d585a9075a0e8431a892d054e11fc7a78801072e1a543f286670bee1c121cbc1b7075a16a431a85cf12590a8638481b7037621140da88d9040616740d585a9075a0e8455e83970e0223842ba82a10c6a24b415386271d510a860da81b711b215d438481bb108a06ac150892d054e11fc7a7879b10021b4434b42a1836a06dc46c85750e1206ec42281ab0b520eb431985f70dd6207440f88210e5a3d3c34b82a10da2241c398860b08f624a21cbc66704062af438481b7037621140da81ab0b520eb431a8ab7125a0a9c2e985ef1e9e248c493880109ea0ec44954331869e1c2436581b5036e23641b981bb108a1a8c10185a7075606ac2d483ad06621b0c4708abd0c6a1a6c34e8ab7125a199c3258627054e1a4c40d88210eb23d3c369830f0a9a243432d892a86631b2c2d3859d07560e8419887050e021a642ed86390d8d0cc60da81b9072d080e2ce81b5074206e434f82030e020cc41cbc6770cea0512198c2030b460e9c34f86dd036a06dc198839702ea05b435288de872f1a7c2ce83a10e02199c38181bb036e1fac1cb85170c52059441e847f08f6246c30389128a2f188c27d83170b460e9c34f86dd0f161c2428e8517037606ac0db85a9075a1cc43ff863503661b3c3cd86cd02ca20f4153891a8d9b06ec0da884f054e259a1cbc5a3074e1a7c36e878b0c4616741d087030bee1c0433386cd072d1fae0da81b712d2059448e478b836a06dc7fd46cd837606dc314816506f620f447f847f0c12246a314c1bb036a213c23f847b12ce181c4af4623836a06dc0dc88a502ca22ba1cbc39507260e5c28e8517036a06ac0db85a9075a13ec39887ff0fd218d40d986cd0c52259c0b2891a86631a7c2ce83a104061c0c2fb87010cce168c1d386dd037606d40d585a9075a06e431a88a90662259444489cf117e27344e5870906b60c5c27d82a708fe1e2c39986231e9e067419ac0ff030a0542198c1bb036a06ac19883350d46058c4bf898110b21fac4be48a9837606ac0db81b9123224c44978845115224b419883350fd71c2418b84fb054e11fc7a7878b90021fac0d986cd0c511bc60b1855113011a8e0da81b7037222cc0b188a88d431c2c18b84fb1fca1a52101c5a3074e1a7c36e81bb036a06dc2d483ad11c21a8c350888904061bc415389ac8de306dc48c85a3074e1a7c36e89cf0aa20d6c0da89650aea0df438381ab0b520eb43c58f4f10421bc433388b1135b18d44e548b1835606e445f81bb1112169c1d5847f0f3613ec34d89cc8f1706d44b2857506fa06e445f81bb11121c1c2d383ab03560c3418b830f137e27344de86a7139611fc34d82b30cce19ec4e386f1139213bc45846a78b520eb431a42038b460e9c34f86dd036a06dc47086a30d4224644e7855112ca15d41be81b9117e06ec44487070b3a06ac2d483ad0bee18cc4e585fb08fe17e44d689c5040611ac23880cb0d4e1d2238bc76703451a9e27884f913920f2c4e042f182021cbc38b42038b460e9c34f86dd0d461a842d483ad0bee18cc4e585f90376222415386e3036a25940db8919139e15441ad857506fa06e445f870703560e84353864b15760a740e98203131a078c4df830d0f221e2c1784203854e014c1898f4f0406205431386d6957717dc0dd88890b520eb431989cb054e06dc48c835b037222fc0da896503562aea353c5a3074e1a7c36e86a30d4227140dd88890b520eb431989cb054e06d44b281b71232273c1ad857506fa06e445f87070b3a06ac35384731577032c3b489bf0bd20c1c55d4769861a1da40d146a7836a0eb41d081b908ba0a7456186cd0d4e2aea561c1b503722b0c353c4eb06160512351c1b5036e1a9c3518ffc8d4306d40db86a11ff73fec4b550d3885a3cbc20d90790d160ed27bad0bb00561ea41e2471b887e0edc1dc83e1083e1c6c7ba50d1822a046461150cf871e185414e85c90e0943361548266a19715640cb50198ab24062864c33b0591431e08a8c3a9d9b020476650c5864604ac861c50902b91936139860089eb13d432681b2a09f179482742b3864a196c34e41138566044a860c4c1098e16aa85fc5df051a08ea85ec0850e5142ee01587289d57021c75550b987ba120c1ef50b58836120420e4f0580f63c127e2c3ef1f8942ce01084451e3142ae3da8404a14f0b8431e8664a07f0a2c13e83ae882f10b420b50278bc23eaa7f0c37f03a240fc0e74e0d8902191476586451ec6409c2534a118bba1072207c55d0ac20ee2076c03901e1001e2d1859d01da1254003853881df0a5c0774007881e03b42888a11086e383425584070016001c1da83e1078a3f843d24e0d9c1a2842847c3e1211d103e508840700ea103c03c8a2f837606dc0618a08881f2844203840f20f228bc7ebc07f00f227f2517c1bb036e01d40614a1180ea2844509c1bb036a3f5a508c1bb036e284c51680771ca62842509ca2f037606dc72980770b6a)) (q (ReplayFast.packedGroup 6 0x80c361819d957a2b043138ab682e706ec0db811b02ca20f4353891b08fe06d408088e10e0e05cc2b686230406169c1d581ab074e168c2fb86eb103e067c36e878b0a8e1cc427d87eb033a1a720cfc3a70b46176c82f419d8c96206c3ac881f035606dc2a386d30e620d5427b890b0cb62452080c1b7023605942d483ad020218d448d4101823606d40dc8101034206740cf87ea833b06ec0db8165107a23fc067847f0e1a15b431181ab09f606740f18796833b06dc0dd81b5074e168c2a385430a26247c48a86dd0dbe1abc0ce861301ea12ec51541a1823605940db810111fe06ec41e856d0c4616741d385a307421c1438181a10cce18fc3f584fb0366151c48f86df0c96420c3fa81e38ece4212080c173023615b40b286230b3a06dc1d385a3075a0e8408087050e06199c31f81a10fd613ec0d98547123e1b7c357864b033a420c86787f501961c5a0d9c11b0c4613ec18b81bb036e059441e847f054e1c340b9856d03560e9c2d183ad0d421e6c39885d50ffe23940d9864b0dbe1e2c363835906aa178c7e7890a834306d40dc819f8c16099c0a24101837606dc0b2883d08fe1c342b68623035617dc30786150c32244c068819d02021fac133891709e21d22080c4fb020106760db83a70b46151c2a1891f122a062e32986de820306ec0db883d08fe0a9c38685a7035616a439887970b2a1fa43db87330c56113408085d3077601041fc891082e706ec0db811b02ca20f40b881730c46080c0da839506fa06741bd837711c223fc48783390c16246c3f5847f02a6010c029804b0e4e23943ba851d03c607642a68a790c1e1bcc314411b823616a41d689ad0372046c45f81e5139a13ec18b8205036e24640dd8889036a25941d581ab075a0a9c23f81a1033e0d4c1ab8187031626f44d08ed30082014c74c898c834306e445f81bb111206d44b2819d06f60ddc0a989ab137e01040298eb71319067e0cf847f054e1e6c1cc81890eae05420cfc2a70342067c1cc874b0eae0cd20f2c205023606e445f81b7037622240da89650406169c15281e506260c34187898d137e26f4353860b1396238423f8575202a06e445f81b7123206d44b281ab0c96196c32c89c71fde153c27b8fc0840b046c0da8965040606dc1d385a90b460eb438687070e1227744e588e11fde1abc31986052011079608d82d1054a07940dc88bf036e24640dd8889036a259410185a7075606ac1cc87930eae1d64150898d00a61e3c4e382050d390a8608d82d1054a079410182a085a306d44b281b706fa0ddc470860b137d0a960db811b123206d44b283a70b460d4c1ad89bd0cee3fba150c1b9117e06dc48c81b512ca169c0d583990f261d5c3ac9015040a271c27b812102a1081632586571fde154436941e58376222415386a71395046e10181bb036a06ac0db86a303ca058c1a688590236162c2c8858f09ee13c427d897912f625fc102826711c20a8415282d11e9d0a962d381b506260c3c49e89530cb64052150c5a7075606d441088150dda199c34c864b0cae0e5a133c5a7075619d434d4205836a06dc1b7837512b2182c470411b836a07940b181bb10b20d343518203075606ac0db83a7054224f402982a506260dcc47082f112fa1c3423f834b06de2564305897f0baa099c76981030236047c3a389530e5a1de434b82050c9606f4176426786260a9402981b5036e0e9c1d68099013e06144a1815504ce1d540de877b04090d2e18982a500a60e641a5874b09e90bc60dd81b510b206ac2d483ad0c66181c19c897701ea253423d89d306e2275c17843738d460c4c0dd81b502c621641528053069a06ac2d483ad0e0e0dd41a58f4f07320614410874b0206163423f86eb12fa17dc31942a1836a07940b181bb10b21a8c10181ab036e0e9c2d1837305420e4c1868317061e25644bf89530d4e25f423f860b11c2193c333867b12f615c4376881f0e621bc433bc6590dbd193e2d383ab0d35182e2d383ab0cee1a6a150c1e502c606d410181b705420dc41b78375129a256447081e3067225f428e89810a9a183c30586298b3a0e8438086470d8d182e37986098bd22af22a6c59d075a0e842a6451d8b3a0e9c2d183a10dba1b7c357851d0e0a1a0475a454d8e0a1c0c14b863f0a2f178c36343398b520eb43048632854307940b181bb036a216415082d1854e0b42150c1e502c60dcc0da834d0406169c0d58f4f102a0a844a9833912fe405432586590de20e5e3698980867307940b181b503560dcc1a686a712fa1e443c68f4f102a20041d385a306721b7c3258396867307941a68163040606d40db83a7075a1bc44c086ef0da6193c2f889531286072412f8221067113d60c2810286e706d438682d18d4e25f2150c1b503ca058c2d483ad05421c3431a897c85430794351811f069a06ac76a875302a1079635183ab037606d40d581b7074e168c1d681b911b221141b982a112621b7c32581e50cb2195c486813512560d24187812309ee27641a588e90d4e24b41538ed50ea61e240aa82d1008206f410f434b80a60a9484c815483cb168c1d381b7054224c436e86df0c72192c0da88d906e606ec42286a30b520eb4497831709f618d449682a708fe145c35784f506960d2447a890d0b66079447480530baa1a5c3fe82e10e5e099c04c810283cb0eac1d383ad0392) (ReplayFast.packedGroup 6 0x1fec0a041b38b920c2c0f941a18c860c1c163419f8c7a198a0cec2a9052906365fc8c09087e2ffa0c5c5ad084e0ed4241841882f31af42bd870282e70e9c2d186b10db904a6094874f001905b6047841a82ab06ec0da89771132033c4db41538b82248208dc6411cc504062318a1081ff11d42014063888a09cc77e404b8b4e0eac0dd81b5035606dc1d385a30372080c08d810102ea05b444f88330d4e236c386847f00c603fc2fb804b11c2067c1ba86dd0dd6237c40d88170a8e0d3c3ac87970da613ec325869d11b9012e07f85f700c606dc08d810102ea06ec0da816d10661a9c46d847f0e1a05dc0bc81ab074e168c0b9804b02a63b443f487310a8e150c46f88d50dba1b7c357865282a7046c080817502da05cc07f8063036e06ec0da88330d4e236c23f82a70e1a06e444f82030b4e0eac0d583a70b460eb40a986670de61b7455e88df0a8e0d3c2f887990f9a1cc44a187590e5a1b4c325869d11ba0c5c2ea83110732230c464836f0392232c182821682a706dc0da85a707561a6c2e788dc809706dc0dd81b5106611fc15381b9113e169c1d585c30b8a170430a86130d36231c07a88d311ba034c51a8a27145a288c2e985d5005619b438c804b02a503fe0da81b90b3a0e8407f81550e0a19fc340814482ab03fc2d681b7023604040ba81b502da1a9c46d8203074e168c82f819c81ff018c0db811b020205d40dd81b502da20cc35388db08fe0a9c38681b9113e080c1d385a301fe1b7c46f8547069e055447086c306ea2af42f788d1031613dc27c88d50762233a0c5c1b5037206dc44f85a703561e5c3cd8817061a0c5c37688cb11ba199c7ce4155836e046c0808175036a05b40aa88c90b460e9c36f88df069e151c03181bb10661a9c46d847f054e1c340dc889f040616740d585a9075a0e84382870302e618fc36387990f9e17842f187590e5e1b542f785f111a2250c21a825f0132072408180531185055608081b5023605d40b681b70b460e9c36f88df069e151c03181bb10661a9c46d847f054e1c340dc889f0b3a06ac1d0830f02aa1c1433381730f9a1e6c396836f0622232c30588dc82e706dc0da81b9113e13c427d88d704ce23720aac11b020205d40da81b702da168c1d386df11be1a9c46d82030d86182207fc063036e046c0808175037606d40b688330d4e236c23f82a70e1a06e444f82030356192c07f88df0a8e0d3c36988130e6213dc27884fb11aa235c46e865b04ce2324470830f0b2503fe03181b7023604040ba81bb036a05b441986a711b611fc153870d0372227c0d583a70b461b7431c80ff0cb2197446e88d50b663a5418b84fb0a861abc39888e106ea0e64197833081ff168c1d386dd00c606dc08d810102ea06ec0da816d10661a9c46d82a70e1a06e444f8203035616a41d683a111920d24187815511c2417c1ba85e10bc60e647a7874b10421bac2fd88c70536032c07f8099086a098c46880a3128505562d183a70dba18e435785b280c7046c0808175036e06d40b6859d0742159c2b5851b0a3215a446b88e111a6078c0db811b020205b40ba81b50ad2234c2b588e1074e168c3098063069e0d2446f88c90caa1b7a031c101023605d40b681b5036e15ac470856911a6186446383710c2618342fb81b9113e159c46b826711ba0c5c2c581bb10661a9c46d847f054e1c340bb81790406169c0d585a90fca0e642e985d50e961d5c46788c307960fe40c5804100c6404454b810302aa07cc1e0801914f242ec3d44101837606d42d483ad0202213c0d986a70236188c0b987eb09f606ac0da81b7020223342a481a1031a23842b587310fd21ffc18b81bb109e259c0f286970b7618b20f2c1b50202046c0b987eb0b9e259a0c6c11b0c4605cc3f581b5036e040446685490b3a06ac2d483ad074206340f286330e0a259c33385cf0d4107962d483ad0c6a06d408085f70342046c31181730fd613ec0db88cd0a9206ac0c687310fd2259c36685cf0c55063608d81730fd606d4080859d0742159c28d85190ad2258c4af818d12ce07943068613040a062c380867d0b65062e379818a840b06d41e5845b12b6174c54e418b8b4e16741d385a309da1914363818b094d07962ce83a103c71c14381867f0cfa078c2f085b283c716742d4846b09c22a620c6c5a9075a181c3194173834206d4080811b036e078c0c681730ace15ac4b1826711c106860da81010b520eb438681a0831b06d408081b7119a046c31185a7075613dc27884f912c2258c4ad826711c21a9c36681e50d361a74159867b0cae253c4aa878b06aa047c1878379031907960da81bb109e06dc46680a1076225720f1c1b50376213c2d483ad036711fc0d04173823606d40db8101119a15240d587310f32204c3e28172834318d44b34173823606d40db8101119a152431182030b4e0eac0b9864b0d3905ce0da81b7119a0e9c2d1909712d61b7c32b8961024212ca080c11b0c4606ec0da81ab036e0e9c2d181b902ca15b441e810111c21c1c353891b08fe05cc36e86df20be192c2f081a10fd6195c32c8915121604d42a184f702461e6452187c50a4212c20d0c1b702360594353891b0ada06d408088e10e0e06ec41e847f0b460e9c0b986df0c961b7482f85e10c460c5c27d85cf03562a7434b85151fc905ce0b981b702360594353891b0202)))) (q (q (ReplayFast.packedGroup 6 0x992493c12d0262157c0cc49238c7a0b2230ec53f060616bc0f842b58bbe171415a861c92433a9c29285231959247e14f903d0b0e2acc6e0491d8076050248dc4df0951246632484a68acf146c2b3475b9c2a1d6c70149158c8613ac2e3890b860e1a32483d01709ca0c1c0d09081218a051246cc9070405153e179803b0a9e242c46c49118c860c142e4868c921f1eb43ed8f08921b3abc29d490b85ea0c8c0a049078a76155482748ff862e408410148f58c6a1882474c3890595239612982d903a1233610388cc91c3192416348df806e07b246dc2d911b5237632182ca91b70cec16145658aca066246cc5af058d235e2b1819891ab00ec18181ec91a3190c73648cf86820d1438048cd849e0732465c63d05c20b1c7f082c8919318ec25348c38186121c0718110917f00f426d815d028122ce31d84bb0949159e27e856691630f9c7d148af8aa613f42bb85aa913f227c1db48ad86320c7c33048a98fb239ec34948a59df210ac777841c913f0ee477c84a6913315e42d548899cd63ce242cc2eb039d0dde3d487c30a290bee2e482fa83630ddc0d845738ae633f23b4c1190ed119ee041867a80cf170c033462d805218b2058c4fd01611b3e01886ce8693024c1a443578bc20d5a2e9c5c50ba5213e32085408bf7178c2fd427f811a09fa41ec03b1fd120860dc81b7025e28ea40fc0391dad207638c8dbb1ee5206e2da8bc4902b116c760417b82f604b2409c08d20b91cb6049845d00721cb2400c45d1e951a8601c86a08fff10fc1cb47fd886e187a300c27103ba175c30047fb839e074410482588feb1c1c38486a88fd713547ee46ad9dee1ab23c3c6371cd91b5e0428ee084f31b5c13c878710291fa62918d448fcb1dd47e347dd86020d523e7c5211bd51f2e2c086fc8f8b1b8c3c247b784de300a3ccc07100da0adc10b479384e61cfa3c8c02700fe1e3e3928e048f1b3a8c70a478b80f62d8a3c4c0231e551dee29c804a8ef3021c03f8bfc8ed314847c986928eb309cc1154757811210123aac08321651d3e7058f368e8f1dd40ef473f810a3fd2399c3371c8d1cc62c087028e5f0bbc0a2472d87b60d241ef4429810210a20c1c51103051c5e2af81108e1b094c78646cfa06e1b3a385c0850ddf09c439387750f061bba259c5e11d2d0d261a4845d096641e2378c2710ddf089c3f781dc8dd709540e846d58bc608ea331c52508050a9e33182a70cc11b4e2f08e188da3191c74a46cfa0aa3edc1058dfd03e2073c15483871bb20eba366cdd914b51b2e1c28704864b199432f8325155d0a4e2f082928d6307e401386a48853009c2144183883e0b420bdc18302f51abe1b081928d4f091411346a58e4a3f1a233c46708ae16aa351c26f1f99193e29087c30f6a1f6426883df086e37aa311c77503c10bee13d82fa8b1f01e45ad42fb850a0bea24cc4d1093110a6393864e8527163c299852d0851019e7a684690526415c68280670c46404a033cf4d08d20a4c82b8d052026019c1ed458f883a163c20d46a188ba0d248324697849a2fca34ac1ff03b91a4e0438f84893b12bc24e466f884a375433784028cfb021c220860f215519ee2208e768cef13443e9444b8f2e1edc22543bf877e1f622eacb8319262c1c66885d517c9100671984008ceb091c057466d8de61b22167c079059e04a232cc19306c20dac11c465387c2194a32bc0770e4d04162828509020919560148e750789072e10e81ca8ca703ec037464f8f063b32316c273088e1f72315c02900fe1c9a314c53308e5188e15b86048c1f00a4307461f9c3a126a30cc0fb01b5183e03f87288c1707e4704460989aa0f1a303c1f500d518160f781f30636087a2fdc345047117c62908087096117561468dfa8ba70a240f945cf89aa0f22060c0c1018a158c0cb459589a20cfa227c4e307b910a604784290b56113c20c4593860e051a2c8c41d083215dc3e5458f88b210a2063c0c11eaa031a058c00f0a0613fc09780b100d91636192869c8b1710642bc853a88eb06b423a457185da0d1418c832e885f0e1c52d4429885210ba2b5c37f070237022b3c41d216a40922a7c03b05f2412c0f8454d870207ca17dc3af05f6083c0f84549837206dc09642a5811a0a921c7c38f0e05150e23685790afe086a2a0c305058d14fe18182c68a3b0cdc6db451b8aa6156c20d45158792400424f450d868a0c5a1abc53506ae383420e44fb8a42021c70042a584ae0a9227ac2690c4910be21785aa89673be420e427f84a209fc11b44b18f7e127223fc2710e7d11ee04188ac88eb1c1c4a241b183621da2226c0832111105e04790d2872f021c82343958b86187a1c9c3eb20850dee833841885fb020c17e42a189020a821bcc08913a90dd62ed8e6486e741046e0436f899a0eda10dc6490951086610d83a904310d6e04990ae86b3023c20b43578bc2408a1aac63d203d0d4e01581dc85a3179416841b3807606ca0bcc38502f10ace28382b2869f024485f434b807a260a1a4c09321610cfe2e590508673172c7e943358bca3f62198c50d15610cbe32482ca862f192416443138a221344254431183e207cc104820720e10bc6243810e85a3025420d42a786da157436e42a58bc60cfa150c4830769099e22382771be5081619d903e840715042cb853e83cb171401d828303e5078e00781570f2a) (q (ReplayFast.packedGroup 6 0x6e40a0809b1e6602e4031809b001e06e40da8142817316741d385a3075a176c13189611291018e0dd809b001e0eb41d082970b3a16a4076846b202613441778f330c92097c11e877b012e02e408e82bd00c603bc53e8a8b14d62a8c13784471be504767fb804a80c70eb41d0829705de0af435981cf03ea03bc08e8a6514e629a4538806313ba18b41ea85ef1375047601381df0eea1dcc3d3877f0fa63b3453d40ef944e28c45128a23005611fa04dc0ed0b4e16740dd81b5037203bc04d80351dda284c30886170282050c1838f3309d9040e2ec89f0819b09a47e440a5805606d40dc8dc51b760f246d884d10e5d026e04d8a2905fa29ac13790a3047a089c04d8a2905fa29ac13780ed15161df46dd835303ea029429b89ec814b06ec0dc894e81370bf4076859d0b5211b41d0819d2146097c04d8a27144600ac052841f213e27f451690a304be08f4066804b065a08a474087831eca286a066c59d0b4614e47be85b71465029612f80ed21460e840ce859d0b5211b417e809b1446029428884030f6a3a040088a1b022a3d7401789e0814b289c01590a3047a012c19682290f06428c12f8e811436045439380151c22278204dc23d037606d40db809b088229a4766826f0f0637b4052884d107203340b28df4819b169c2d4841f1c260ed2052cecd0f0637b41378441036a06dc0dc879d01a2231c0528403083e028451740a582d210a408e8e811481026e11e80a501aa12bc6f78efd1f7e2aac1a6837104de09ac06687ad0f5e29a46e281030136059c38e4103836a06e43ce900313b606ec0da81ab03720f8402a847d13ce040c039874b03920e641878950895f03540dc81b50f3a08f420f909f01422814504802b1d9a09bc3be8dc51b760f14847835281ab06d40db8903019e234a052c23d037606d40db887d10aa210413780d514d212bc20f909f140a02941da83e120061ea40af8728895f058c6f742fd81da16742d4846d074206741d581bb036a06dc1d383ad037229f45338a7b144a110445e882d095e030c20f8ab905fa3b141f084d10f5a36ec0a282ef1c1207d402c807313d122f60da83a7075a06e43ce8263037606dc0dc80c3083e2ae41f0805513d221de017806c895f0e9c1d6826281df16742d480ed08d642741d683a1052e08f40dd81b7074e06e413180c3083e00440778063151629ac5518a29088e09dc76688bd10fa1df46e29003005e01544f640639382289c0318a9081df0eb41d082970b3a16a423583ab03760e9c0dc8a7d150a299c53d8a2513ba09dc55c802f117a21f402a89e881db06ec0da83a7075a0e8413184af0072022c07680ee895f097c740877b095e08f40dd81b90fce21da449c77d1b76076243bcf49150a292451889f5022a00542148a728d1f269c43b80d1128d03b60dd81b508d203b229bc1ff153912be1d383ad101e224c4078075047a14dc12f8e81007a17dc2ce81b50b5206e42388a251446286c13882270efa1e0c1a59007028605043f687c1145628d426882ef022e126c33884ab095e1a3c4be8a328c0f181c4f045378b3a16a42fb80cb08e20eb41d08297047a06d40dc803d0696050417789890a6e0cb44fb815507aa032c8518a83004e07843b9877f044a29f42908a7e950729ac2908a6c93ef16742d185388a6f16742d1804b204214da4c4c2ef07aa032c851825f047a06ec0dc81c900d627dc113877d0f0636ec6f682bd1c0a012c535851120890f561d583a7075a0e844c443d1836a06e41e883d5028527de2ce85a90bee032c23883ad07420a5c1d583a714fa27a4533844504ee220a4c4c27304ee299a441c1bb037222f443e8053131105560dd81b5110605524eec43f088a289a4eccdf1044d1dee2ce85a30a7a252212fc3a7075a097a116c59d0b4608b43bd49d5888e0f224e9c3ab075a085c85b49cd8b3a0e841a28e610da2191c36082cb0c2a27324e7c20103fe29324e6c6810e09272e4f489e708fe27d24dac021004e279a428c1bb036a214234ec5a707561a740dd81b513c227c44fc89f70d2226d24e4c463052d271e1378352938b08746ee494980960e9c1d08346911f38d436b48519292223c43c80d710a1223e0dd81b5111d27064e08a31144609c421f8efc938311040318efd04de29ca4dfc159098a04ba3ebc9bd08661f5c2d549bd898613242d549b7807a414a4d6c643058d26ae158821c934300b476b498d870a0d1a4c1c55b099d260610482d3039d079e2d781e7058d25fe266819e92fb0b840cf4211842241cc03948e98c920e0c47449799de614240a249778af6086a4b5c5c9060a259a4b4c6db0dbe14ac2ae891892cf07c415581f292cb157435f491186c60d1a2c6c7050e1e160410d45018c8636bc48885010b19150632185408c3b00ec30e4961811e14f24aec38707020e741cd82ed0c7a0b2a4adc389028d256601a814692ab00bc0a0433d867a40823f4c9550fd234fa4aac5210a4a352a4a9c08f0021253e017806a91af249c0c941d783ae1c9a05dc48d01760e9408740bb8176235a4a6c08d04aa08ca4a2c24f128708440e6493d804e1d1c32bc0270cad24c61588de08abf157c26746cf8b961b3a25cc4b9119104e609c8010925f01ec00c8718925b0464393492b84e20772217c3190bf610bc730492985ee0b541634291852241d2132c02f02ae) (ReplayFast.packedGroup 6 0x22044ce80d1013e37cc50441a3907a2aa45448a77146a3dcc3ba87c10a2236ca04dc59d0b4614e441e8007036a06e41a581a3151629ac015809b006a050c0a084d109420bbc066808b205e0f045058a4313da04540098420813706d441e834b03462a2c5358a7d075a0e840dc829514520ffc268843d02820bbc7b987750f4e3dc41f08617013628a221ec0630696068c1d683a1107a0a545358a7d145209bc1ff84a109a22a2c28881bb036e06e4007802f215240bc4f68a0b107603f44148839024221fa1ffca29036a06e40a1802f0135068e1a58063107a001c28883ab037606d41d385a9075a0e840dc81a314f6299c21e8543052a289422084f707fe1d2c3d684d11b8a36ec0a2814320060bbc0178e0913d2015c02c882c89ef06ec0db841f01460324503443d87420eac1d3883d075a299c1a58a7b0056001c0da81b9006a050c0a084d109420bbc066808b205e281c51f8115003210866da880483470d2c031842109ee068c21e8a088347068c0da834b09ee06e4210803502820bbc0a184a1000e14440dd902f148204543b380f504d221544f580231eca188a42ac1bb037201ac0fa81db07721dd420f8fca8ecf0d2c8178a41036a241c54a81b902820bbc0a184d1107a169c1d581bb075a10dc20287ad0f6a1fb47ae89eb00d61a6c547821712e225f454944f7834606d40dc8421006a05041778143094213440038511037600ac27b8de301e913de1348db10eea1e9c7d440cd806a06ec0da8eed019a03c20d1c42100c620f40d18a05087b022c85441a3836a241c41e834b14d2276c0dc8421006a050c25080cb000e169c1d581bb03560eb441081a3004a279c035869b14de085c4be85b714e9108e1f0861688430d2c0da8063107a14440dd81b70b520eb41d081b90a860a54210842314d2110433d84d10286003c01790a913ce281407e8013108221540af867c88470d2c28881bb036e09bc211843d1bea107c05180c9141110f63d687b51b761cac7b98e4705de0cb41974423800e14442208405014a1eb2210c0630696289c41e8a230056275c0038511037606d40d581b703721e7450d8115034627f4064841f215237d400787b5028605047ae84d105de0cce1e089e0834704542888185003242f438e87210f6a1d743a88df5080a38540be8423084210f41968333034623fc3b382cd0f2e380c27b812690ef29a4077c0ef1c8d21ce52885b9151d212e0dd81b510ca034449c42fd85fa29aa41dc67b14851e760db81b9097a04ba3bdc0f7076d1d2e22087d31bbe0ffa397c3e714dd1c7e38f80da88db28ac4f78a6d0776169c2ce83ab037606d40db85a9075a2a9450a83f9043a07fc432893901fa0344506898f1ca611b2359c1bb036a06e40178955028601ac17784d104d511ae2358aa68c67073472982628c2f06ec0dc88768c2310fc20045f983ee077229bc53713c117be2d483ad0c660eac10e83a1053a21445118a3113c228b44d881ff132217e44c945d994e216d453740b98172278229bc44713e912be0dd81b701fa061441d446b8b7e29521e0c1bb037201ac03681f507c23b9a1ccc1bb037209ac0354371805e050a1a6c9f909ca27ba057c1b5037202ba06ac0190e51028e0dd81b501aa028c07680a71096035c43840ed837606d40db883901ae20ca051c1b5036e028c06880a11189035607680a101a903b60dd81b710e6029c420409b93da026c5454063907a018a04dc09b153902e61f38a2c8137169c2ce85a907760f9c23683f910a1018e031825f01da026c00781b9037602e403581c90b4e16740da81b90286068427642fd8882288a05cc25f01da018c74085a70b52168c05c84cf1c8106761d583ad043902e61d583ad138902be183814080c7097c740809b00ea003c076823d0b4e06ec2d481b90c9206740318a8b14d628a4521802b011604545058019030a3d9438e87750e7602bc20f80b900d621ea05cc1f5039239fc7044063833a169c031825f1d0202e41d585c10d36192404d8075001e03b411e81bb036a0e9c1d683a103720d340a184d105de0bf45328a2314d228f453b808b140a40e400c837100d601b40e483e105920cb4114877d0f06371439e8761078202bc1fe8e1486e329bc53485a7075606dc2d483ad043a0fe44f38ddd07ce29d43488924869b026c00781b50372050217ec5a707561a6c7408075001e06d40dc814309a20bf453d8a2714822a3c54a808b022a28241a689eb00461e246dd892e869b2a3c324823d037606e403581c905920cb4114877d0fda25c454984bb12f90c3e2d383ab037606dc2d483ad037208741fc89eb107e229c02988e685fb13442d381bb0b5206e413581cf00d60af41fc8f2d009509ae1d581bb075a06e40fa821d215a3b9a0cec06301721704324809b00ea003c076823d075606d41d383ad074206e40a0814305de13440ce8a7d14ce29ec5448a81004e19ec22085111e52129c34884bb150d06760ce811d14d219ec3e985110f463e3c025419d823a29aa05cc09b01da08f405c416984de2a1205cc00f00ea02e40da81b9028605a42688a6b14ca29cc53487d307aa3c820b4c1b5037205040a182ef09a20474542826714f5047676680ef9b7a3dca05cc1bb036a16742d4846b075a0e8414b80f5144e28c45128a291446277413880a51ca1018e04d800f036a))) (q (q (ReplayFast.packedGroup 6 0xb04008808f057a0e841d38347043a102420f85e1013e04a41a581cf075a0e8414a90a107560eb410e89b513960ccc5368a71149a281408c8696866706ec0da80a302e605a442f80d1126d05a61ea816882e706ec0da888310ce033c49d41298b9a16ca078c0110812026c02583a1074e0d1c0da81b902820af416080af075a027c41e82950bc206d40dc81410286012c2d383ab0d3603c409485a9075a23d40b986608253169c2ce85a907421c142f783f907a23ad2078c59d0b460e840788705204d03c61d583ad043a0bbc26885a70b52073c31a839507f2214434e8a23037606d40518ee710ca261c49c80cf144d028e0fb9094813f06ec0da83ad074200d40498eed01e2118c41e8296813706ec0da83ad074220f404d809f006a024c77689c901e1027e04d883d074e0e840518649069614d41a382cb05de1084303802b013e003c017813f0251027e41e809b01460d2c29a864907420e9c1a382cb05de10843038407000e144404f8a25146e0cdc199802b037606dc3ce8a1b002a150c206c1151c79027e05181b9036a050c2508607080e20f404d834b0a6a19241d083a7068e0b2c1778421075a0a540038623002240bc047840d082219a41378f730ee61dfc24b8f25013d19a64f48a07147e004c312c115005606ec0da81b90e4e201478587751b6238247b980d701a627a402c88248c47181c20380a3107a026c1a585350c920e841d3834705960bbc1e084208c0f101c051883d01360d2c29a864907420e9c1a382cb05de108418b83ad052a001c2888a2314ca29e419b8607094204fc31189e71c2206ec0dc808f081a10440358a051d36027a311c33700520044410808f002a045471e8a048c0f06ec0da89a912c6033c4434407907a026c05181b5120e14d41d083a7068e0c5c28881b909a240b40a184ab001e007c0178129080e29da210ca7b144e2a5c19b887682530e841d38535068e0c5c81684ab059a0eb414a8007037606dc21089e91ca61e745038a3f0026045409444218c920e841d38535068e0b2c1778317059a14440dd81b7084228dc19b879d14361d6c2a1ce5313f9108629a8007037606dc1378f730eea1dcc3bf84211c8e125c19b89fb01fa004c41c81670e4d125e29a873f1431101e1d083a7068e167438081bb036e288c53289e714f20cdc2038e531409101e16685a7075606ec07e875b111a28ec33482e30d32222a051c83d036a06e405184d1028a050c183803d080e29b453b84d514d1101e0dc81b5014613440a1802f007a051418382ef107a026c20390a509ee125c54484d514f513de51a84d5144d125e003843d837206d42688143005e00f400f8145060e0bbc21e89f9142e3dcc3ba8013125910f626a8f73141227ac3ba80130232195a210cddb2151101e1d683a1052a001c0dd81b714fe28ac4f7826f1ee61dcc3bf822b1ca6101a209c0fd048621c2203c3ab037606d40db83a7075a0e845158a0f04de03f441c81631099028e41e809b000e14442d3859d036a06e405182ef028a3fc40a0895509d6068400f90a5082629b450289e70026101c3d287a91c161ca408b84971041101e534801f059a429420383ff13aa29ca209c83d013606e42d3859d036a028c1778ff112aa05142758141003e068416690a5080e190c165832d082627a44f5842107920ffc29b44218f461dfc7234413907a026c0dc85a70b3a06d405182ef1fe225540a284eb0282007c0d082cd075a0e8414a90a5080e06ec2d4841314f6282413780fd08420fe443c442183760eb41d08295037220a41d58059043a217a209c83d013606e42d3859d036a028c1778ff112aa05142758141003e068416690a5080e104c1e48f71088e0f9c1ff8aac88270bbc0dc85a70b3a06d47f8864305960cb404d83ad074220f414a8141214a007c00381bb0f5238c421080fd08260f9c540826f06a6016441444218f461dfc7238a0688271e8c735879f0e6a1ea40dd81b7002603f4394805b03aa03640af8838880f001c5158a23144a27f44f08a27002602e47b888050f3e045c3b58a1b1d02287c12181a383ee071a051c83d0136001c0da81b901460c1c0578643136e2554165801f065a068c5118a2507fe28c41388dca87ff17742e08e568347169c2d483f9075a0e8414a83b50346101c2e083ff07aa05a453943ff837606d434741a39cae102c1da40a7837606d444289a5019e255a051c09b037606dc72983ad074e098c0dc85a70b3a06d47f883ad074220f414a809b037606dc0518a23140a068c20384110022384409f89e701fa210c43a80a71129068e41e81bb036a027c20680111c2204fc4f3842101fa215c44b40a3834606e42d3859d036a3fc41d683a1107a0a5404d851107fe050c00884ed081a104c20880a3145628946d987bb1b761fb433986e1087a09c451885c30c4910f60dd81b903c2076c01186068147027c5068a071ee61dc46d9409f837606d40db80a310a610f44cd809f120110f606780d312e50ffe1d683a1107a0a5404d81bb036a06dc01e802f027e088c5128a0713d2108407e8857108621d444b80a7080e2252111c1bb07fe289c4fe89e1084210f443a82230486221c78f8a1e887b06e421e88bb00aa014c773443d836e088c121809f143e3c7c48b4421837606dc4828881013e26721ffc1bb036a06dc13789051296) (ReplayFast.packedGroup 6 0x5ce3078115148a3a04171846a82ab06d40dc8307028a1344029864305960d1405187a51c161ea40578035019104a611e81a2819306ec0db81191e6228dc3078013002e286472c8a62814b20f45368f3114f1028e2ce85a300a606d448383070c860b2c1a2853b0372051426880af006a007c41e83c31ee210dc3ea82fc813f36c40158776813700ac392835280c711143e740538252027c04d804b036a06e441e80a3001e01d40a082ef057a1524029808b00c629f45298a6b148628a400e811503b5018e0dd81b7013e018c02980c9083e028c045809b036a012c0dc800f02820af42a4814309a220f409483ab074e0eb41d080a514ca293451e8a23003a04542268a690696341c53640a58146026c02581b50372003c0a082bd0a9204a40528155149e007451f41558252028c04d804b036a06e40078141057a1524029808b014a055400082ef065a088a0aaca1f003a286a052c1bb036e027c03180530192107c051808b013606d402581b9001e050415e854905de050c2688075107a04a41968225069605cc1e0802b02aa029450f8a1b03ae27820aaca3f02aa2892112c225147e29fc5128521022a09760138ec2844b03bc6838a2a844709bc6df8e4683b7009c40e405380a6028c41e8a05013e026c02581b50372003c0a082bd0a9227fc0ed8a0906960e841d383ad075604a4501801d1416050c268807503763e6405041db87420e9c1d683ab00a604a4501801d036a06e4007814105de050c2688075078200ac4ef81d783ee38247e18774814720f4029809f00c6026c025832d101e42a45048a051416281c0528dd713f9028650689df023214840118ec280a7028441e8053037200d409483ab03760eb47cc4053836a06e404f80a1006a05041778099213604a404d804b065a014c13480a303ae279c4f2822b0efa36ec0ed81d983f227c20ebc12903ae29342dc8a6e83af028c0298269025206d40dc809f014200d40a082ef0132426c04d804b065a008c15e854903ae28e47b28dc683af008c12181f711260892051c3ad0742014c13481b50372027c050803502820bbc04c909b0252026c02583ab074e299c4f48a4f057a07dc01181d90eea15247b28a3e80a706d40dc809f014200d40a082ef0286134404c909b0252018c04d804b07560e9c1d683a1057a0b042a4805314ce27a45278a3f03ee008c00981152035014e0dd81b501ea10dc1d683ab042a014c52689e51472008c009811508fe3c2c52e846914a1014e025832d036e006c12180a300a6279c4f18185022a08a447581d70f05014e0dd81b7037207dc81c883700a6228a051c1b5036e261449a816511c5028604f8099213604a4031809b00960cb41d581b5075a097405089e1143e289441e801304860854511822903ee008c3c18985126a05c439340a184ba04a404d83ab037606d40db83a7075a0e8441e82150142299c4f48a4f03ee03f4435883502ca2122050c3ad02520eac12e883d042a0e8414a8223013e018c0dd80a1149a279413780fd0146217a050c1bb036a06dc121825f13ce09bc438894111d60284555425f8376104c2dc826f14dd097609483ab03760eb40dc802f00d620f410b42238252027c550417394f621dc5134169948206145044155822a1132052c44104de391c052877c8253027c03181d1039a026c02581b5037202e415e814081730eac1d6803b1c1d027e1d581bb036e0e9c1d6883d017200bc10e86330172003c04d804b07420e9c1a385e104be42a42d3803d0b5200bc04f8647083a167423983f9075a20f414a85a302aa170430983b70d7e409c32e84bb058e13b417781291446289451a8a2b144e135411141298136012c1d083a70172003c1a386470bc216a404f803d0b3a107423981550c261afc2d1825f2152169c01783f9076e409c32e82c705de12ec1d585c10d3625fc7eb83ad107a0a54196812882ab026c02583a1074e1b4c1a3412982aa04a453d8a69087a2a32094c09f01723f5c017883d08da1354544843d14ed03c65478ab509aa2a9205cc83d013e026c02581b50372050c0a082ef057a0b040088075011e152405c80f10252012c1d083a7068e178420a84d1075a0a54196816902aa42820b4c5a70b523ae20aac3ad074e09741d58215037605545328a7113ce29345378a05048a273c07e885c82ab26d421b815508b60ccc05181df0eea1dcc3d3877f0792391453d4155936a0eb41d58215037606e40b489cb0146261c42f8055116904a61d583ad1e3903c604d804b07420e9c1a385e10172105421b81b503720504177814309a202bc41e809f065a169c2ce81bb0c2e01ac1f083cb09da246425d80f1025221dc53d412984d6400c53b8a6f14ea1e943f8897081e3288c3598a268173026c0da81b9028602bc2d3859d0172185c07884ed07622462078c1bb03721f9a05cc09b015e06e40da814300960504008808f057a15241d083a7081201d417784d1075a027c41e829507f6169c2ce83ab0b4603c41f0821d025217dc74484ed092a24640e784bb0dbe0e540aa80b9144d055602583a1074e0d1c34f817302a90e56534872f13cd05ce0da81ab0666028c1ca81730e12151c2b484790a4e1f243e387b90f2e0f9422443959316265406b893e8667277c4f589e313ca006c3124129875620f41d6809b015e06e40da804b0282)) (q (ReplayFast.packedGroup 6 0x2842d3859d036a06e406b8035015e050c078879d09d9035e0508e81014e028c41e81b50372289c7eb89fd1446287c1a5803d0026008c0fb8a2b028224b417787468143029c41e8053036a06e406b80ed069600f40a184d1014204a47eb89fd1456288c50d8fa50026046401187c31d863cc42888a37029f0d14025412981da03c601e8ec700a5028606b805301963f5c0538021037206d4076803d028613441a580a113fe291400981191d861444291804b068a292a050c0d700a6032c7eb80a7004206d40dc80ed007a0504177814309a20d2c020883d07560e9c1d683a1002a04540788a0f140a02844968a0b1d861dd40f080950a4609a47308a1881e304540538015004206d40dc803d0282050c057834b00a616740dd81b70b4603f40c28833104620fc006814d029e0f2c39a87391082016c05480ab08ee0a8c20f904f0a72012c42288cf057a151442384af06a211d2076c0d7014628245208185107a029c02080a3061d035e05180d700a606ec0db8e5910e5035e02980b9811a203a053c0a301ae028c053883d00a6169c2ce81bb036a06e405c8a0914d227ac0178955015e050c17784ed0f3a3b6c0358a41144e07d408a893c8173028c05381b9036a00f40a0834b00a616742d18ed9002214e4116804b057a03b40e880b881db014c01e8011012201d476c81b9036a050c268834b107a27bc4f389ed13c20464290825c814f029c06b80d90172277c00d89e481b3282400d8a5081af014c04680111c2200f44f540b9807a20f44e940a780a616740dd81b5036e168c0dc8e591d02029c1a5803d02823b640088539045a3c7c02540a79412006452040a380a6169c2ce81bb036a06dc0dc80a3014e0bbc4aa8ff101ae02e406c89e51cb23a044ef801913c5036600e81728173035c05c80a3036a06e405382ef0282007c0a284d1078e1ea42d3859d1fe22554307811502e5035e05c807f107a028c0da81b9014e0bbc0a0801f028a13441e387a91c621e8c735879f0ed61ce439a85a70b3a3fc447082cd001e014c1d583a7075a0e8406b860f022a03b451e80f1019228e407e805b03ea075406c815f039a08f405440f183ee07747e381c704d2292411e906081db06e405185a70b3a06d405382ef0f3a3fc206bc0530026005c00a879d019306ec0db89ff1cb228e205cc1b50372029c1778141006a028c2d3859d1fe225544f0879d143600540da81b9014e0bbc0a080350146169c2ce8ff112aa27843ce8a1b022a20f4511801f028a13441e3879f0ed62384166800f00a606ec0db82251cb242a40948a1e814f032441e80b914da03c4064883d017229b40518a77014e009402985a7075606ec0da81b9002a045406b8a2300fe183c40287a909a20f140a1902d086e0bf400785e508320ec44598a750d3229bc348889081af014c066c0351d8d02e605380250192014c2ce81b50b4606e406684d1028a050c0078035017228ac10d80070f3a286c00a81150e3236ec6d88e0904d207d40fb8e61143e14f40e782bd066902e60dc81b5019a13440a18035014e009402080c9107a028c1dd85a70b5209ac3d483c501ae11b405c83f9044607fc42540d7887615bc0dc81b509a2050c00780530b3a06ec0d583a1002a045431587751b623824134826d04ea035c06981fd1cc203b441287010312061c278885b0e0e1e6a135c07f1c6205543c48e0903ee0a52066c0a701923dc477387a903fe07dc13580cd00fe055414ac22314aa3a0452240cd819a28ac3ce821b1436001c0aa426b814e3b9c0fb8f710f52033405183bb00a6169c2ce81bb036e13b41358a1f0f3a396450d8fd702a909ae2d383bb0b3a028c2768f710f52029c77381ff00fe0554111c79d148d055608a8f5c814f032405183bb107a169c0da85a90372076c1118155028a255426889e71ee21ea47188db104d20fe40534223907a06d40dc822313c2279c12fc03520660332112c02b019a3f5c4024223837206d4017814309a220f40298edb0782288a0edc5a70b3a06d40dc84ed06e227ba0aac1b5037205542688143005e05cc41e89e700fe00a408a81db13be3d9400c81850eea3dd46d880d304d203b20edc053037606dc0ebce5913e50556014883d00a616740dd81b70b460f1c3d187a90eba38c40aa800f005e04fc4f3821b04ce36c428889f504d2177c730823b0a7a0cb415e854913c638540d1ce5313bd055602981a3002202340aa89df003205ca0aac83d0782281400c8154834700a41e387a90c1e04540aa81738f3a278a0aac83d073203c63ce8a3a819b014c0da81b9006a024406682ef028103260dc81b50b4e0eec2ce80a3092a13b40a18035003e3fc4177883d00a604640aa80c909aa13dc53b807f02e61c646dd878901e105ce0dd81b70026005c50b8e5914bd03260aa8119037206d42d383bb0b3a028c24a84ed028600d400f800f1fe20bbc41e8053078e1e943d48e0b0fe238c406486470bc60d1473087d104d2078453b4155837206d42d383bb0b3a028c24a84ed028600bc0078ff105de20f402989e713f213547d987a50f52382c7188f311b6239a44fd40a380a606d40dc8667060e190c0a28955059613441a280a30f4a382c0aa834d1e6227ea0aac1b5120e014c05187a9015e00d40d083ab037606dc1d383ad0742055451581730026005c5078e5914a9) (ReplayFast.packedGroup 6 0x89e0038978844b001c4524223800e1fea10ac0071025081600382fa83fb001c23341fb800e0a4a0edc00706ad076600390c083af001c18841d5800e105a0ddc007040906e60038258836f001c7f041b5800e41ea0d7c007205106ae003903a8347001c82d419d800e0e4a0c3c00720c905ce003837282d7001c1bd4169800e296a0b2c0071edd058e0038f9682c3001c777414f800e3bca0a6c0070d1504fe00385aa8253001c1d7411f800e044c20c841d076222bc1eb411387d6040e21383b48203001c01c809307b222bc20e40f18a3e03fa076c30711b903660498100817b02f408940d7860e4202068c143019f0c740ae40a7800e0fbc27183d907ba16bc05383b71b863b2c24084b5113103262e48e56815f1ca43d483c2814f0f341da40a5801e01b2051c43f1e0d028672a82ca80b3024c83b40578e4e371a02ac8890e39014e00e8ec2809f090c113404b89762322024c07d0fbd01163238345059501061a2832e800f01040228049004e001c05083e100a6024430b89e0808301040dc81b50092007c0a184d1008a00ac013800713c227ac509845d069610dc4f68eab13dd012600380530b3a06d42d181b900920c1c48380af0c8626dc0a28955059627bc007803513d613441a2811913c214ec4fd85231c4210dc29b8441009d01260298049068a012c02a80a107c2014c0da81b9001e02543bd814280ab20f40208053068a40842fd87150bc6001c1d385a313e216e44f28ddd0dbe2732024c00701420f842ce81b50b4606e402481450286185c177800f006a27ec4f080570a7601540b9405781420f8430b8007037206d40a1803513c200f44f589f90376086c0ed85231c9213544bd80d111350156003805301420f8430b807f008a16742d185110a7a179402a877503c209a411d832d214a38fc4ef4055837606dc7b281a28093001c02985a70b3a06ec0db84d10092003c01e8035005e04fc4f584ed13f60cbc196879d13c601540eb89de80ab278403f8019022a103478585110a4a10dc29b804f942227b2024c4d1000e02841f080490c2e27e2024c0a107c2012430b800700a60c544ef4049836a06e40a082ef01420f840248617008a001c05080791eca1dd43f981df020619c2024c2ef008a001c05083e1037606e402481df03ea01cc4f18e8103b22792024c0070eea1f0402089fb13c63cc43ce89ee808f01e47b24045907a1762020c4230141001e05081bb0372010400380470092011406c8826800f013c050883d00a616740dd81b5036e168c0dc800700aa015c02c80a3104620943ce816502c640e4417882b0192281202ac83d009e001c05083e1014a293402a836f0b7e29d202ac0a1075a20f41d58041014a0854076804f000e029c52681bb074e28ec81c8a05019e015427c811f029a048406b886110d21c9c176865b0cba1db4325886d10de071c2f985d1035d033e05080ed00a616740dd81b5036e168c0dc88ab02ca058c45c88b701930d14729853c814b20f4029804f000e010405081bb036e39647408a0520720364076404f8082028441e8053075606ec1d681b90026005c0278015009a014441380c91d020852003c041014206d40dc8007069600f40a082ef0146036405380ed019e015405288aa81db06ec0db81b9106a015445040d9907a0672067c0070696028c0da81b9007a05041778041107a0eac0dd83ad019e087442440cf82be02960b0901a81470284029859d037606d40db85a30372015c02c8823104a05940b1882f206a20aa003c0a100a616740dd81b5036e168c0dc80070146015c0fe805903fe07ec411882502ca058c417882b068a14ec48388cf106215d41be80a514a239647408168814b1c1c05081ab07ca0f8c1118189030e1e6a051c041107a0eac1d6821d000e028405380a301ae1c9c3ba80a514a20f9c52b40a58b3a168c02981bb036a21240db883502c6218c1a2816510d614ec0dc80a107c2396474081691c120bbc7968144814702840538053037606d40db81b900aa2284455816101463964740816902c2026c05280cf13fa061450d40a394a2026c0529090800f0104050883d075606dc1d681b9037a07dc10a80a3000e035c02a88a102d622e206bc007037606dc41a816b10d5028e05081f7075a20f41d58041037a085405380530b3a06ec0da81b70b46035c02a883510921c9c0b1816510c6028c43540d780a616740da81b70b4606e445088ab0e4e058c0b288b71172028e1a2853d0bca025405140a7836a06dc0dc80a700aa22840af88aa814f06ec0da81b7106a057c42440a5836a06e412f40a380a6169c2ce81b503721db43ba81df03ba0bbc1348237047a071c16681a111c23fc2050c0530146028474080a50a920b8c18a803d14a216fc54940a5875a20f41d580a7008202847408215014606ec0da81b701ae032c0108fd7014a282453480d914a203f40fb805b106a212439b815f0e31029606b80cb1fae029c01080a11d0220f41d581b5074e0eb41d081b9069600f40a082ef014a283c5028a01023207dc00b901a814b035c05380fd002606d40dc803d02820bbc0a184d10696014c0658fd700420284740883d01e203b453681190e423b0c7058511029e0292076c1f701d903c60dc81b5007a050c268834b00a6295408c8ec30a22148c025834514c503b63b781de81af))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5e321890a8aeb1784738446b8c8e11aa027c07d009d0d8e266836280cf00dc033437d8aea0df229cc0370a71151601e8544892f191424b47d181023dfa3e4c0251c350d2e017834a814f00cc05347c78b863ec215ac27b05691ade171897e88d311a435b42918b8a0a4213fc5df04fd0b3e00c82ce8d131a242c086848f73022478c47a580760c0c0a3479f851608ea3cec5bd18a51e6e2f28f2e8f2f16f45ea469580461a523c6c299055a401414e4785843e086418d8dc08ddb1bb4121824516bd1dee2de8bf68eef090c1268bf68943111c2208d6c845b0c6c10b41038942040c11647718b7e34423b7c08913b10a4e01582928ed716f467d47698b7a2d1a081c10301ed1d9e2de8af089431284758475b8b7e36723acc5b915990e4e1c98243048a2dba14bc2ab052d0b9e1738cf68eab14446f2474b8b7e35d23a3c1631ec51b2e2c086ca8e631b1c2bd86c0879b0e040b443c78b722d72100c3c704020f32090c4ef02411cbe25e864904e91c7e1fb83b70a1201b20bcc30709ca05e2330c84f060a1724330417991c2192410d902d056605e238ac04104b21432186c03d060e190c07685c7061a16ca389c03d21711c2608c85210ea91c1e16b82dd02511c062f0853508291bb65ab824717c91b6e32084a88db3148c3c68f3686f71b5c19b837a8d9b0ee41da848304d502f61468091046e02f407946b780723a22343c59b0bba1a1a359c26f1d9a009c72641ef807e172c0f745a78b4e2352353c647068a0b2234ec92b1b7a13e234bc6d908691a4604086a6814b055c052468f89aa3882345c0171ec108060fb820118691a1e22f861a878f2bbc1e38ae28cf707dc0fc8b1a82a307dc0fc8b48824304840a84679984a16dc6154673970616d45c0437d86fa1bb22a4c6730a9234b2339c5bd0b6a3242078c11701e119c601d864906061984163416182c20ed222bc45700720fac1ec466d883e3892334c427027d150e2f08f2f20fa385c241854282f30cbc34486870b8205e2330c1e7065d192e3448685070a1cc20f3c96703e637640f342db85b60cf231ac4e3007a033c816463389ba189625b813e818b01e471f40c38186406406243d18c761ad41e846238b7a2c722c6c58d0d7d114e22984188c2f19141b5454182ae25521d7c79502ae15041d79087076d0b96172803b06060b7c0d54421811e10821d3c465074d0ce619c82fd2055132626481308c1f0d1c161449b89aa126a306c2e3212503be1718923058e0cb417780ee83d316bc0f881cf03de07a40e6460785be0b240db82c68be7144433d45ef960e16ec58545d9851e41d229ec5770a79174659485bb165516ae0458ef08b53349c2dd8d288b4f0b4c0b445a38f4e37b423d459d810641122c9c57d1565103603c802b0819149e32385268aff0bd416a82c28adf066c26881488ad3024c4e145418c8624a401885410b920c144b582cb03ce07ca186c5b10b8e0f7c3468585070a18348464151861a05420fdc08f03f5159e2bf81648acb003c2c9454d8b6e34e22a4c5b91925151e255841f0ed11516273845907b1150e2f081d9076214cc20d4539850207b229bc0810eb114b622090028a4f0d1415fc2c9057e0b2a112c00f097a39742d8841b076e0ec425384a30b620892287c31f0cf21c4a1b1c63d0cca248c1b1813289f309c47d342bf86320cd47ed906d02d109b615e82bf1f5d07ae38681cf03a20ac409441e983d207ac13644af8b963f8a1e5c5c3095e3afc1f683ca843b0c9c10e44f78e8a3f7a278c3b102ae1f9c108848d0166043c13584e7006a055c1a5806d034e042c135448f8a5a1adc09f848f1dbd13b618581b3071b2acc0a44309a0ea0c241c6891c897f00bc7b644af807a0f6a084c109018504be781812e892f14d42534491823201e400987208903399c1dc425d8436097448c4477827a241a23ac3031b810d8e1b1856488db0c6c094420580620812235c3430d920e2c16544678db60db48354455896e0ee208fc45b0bba044c2e184b7096a047c09f800f09ba2052227cfbf011237fa224c63b097e129221ec57d035102f624680bc8657143c1958698887710f421d8d0f049a2e4a21ecca316f6091c645443b848a090c5d041e786ba0e0409441ab83a2073c16181e70a9a06aa136c38704d910be25a813e8847003c20c814d083510862ee841d885a05aa20bc43f04e23722209c4b51d1d104626a8f3c880f046476143e5888e09dc38f43e3890604fa1eac49107690f462508664879b306c0ff8c248797139c09f43c783f22b921e1c58309d90f062dc8b26875f160c4aa43ad8b7234ca1d5c5bf1a790e9e22a813e874307dc00b809a8733090c00d8e351f4d0e564ad81a88727309c1238b6486f71e0c3b0817e86d712f413a40b582ae04b405a836b11ad0dce2bc8553096a07f409f814d1ef10dc600783df0b5e1292067c143029214240674357807a113a1a9c5e30bbe1c0a1a8c445121e10121a6c6e3066e09c43c2434b82ae050a199c3370f090c4670b8f2f09561ff2107c20d041e04a2187c63f0bb619b217ec57f076a12040b242fb8c7612ec13a42c187460c8449342a389fa13b213ac27509490a561dc83b7083e3f52149ce2f06a5001e00388ca84eb001c44f426d800e1b32135c0071379097e00387d684bb001c2b34259800e10ba116c007115d) (q (ReplayFast.packedGroup 6 0x1e3e121869c8ac302243dc8ec3086e134475f446f887e11ba29ec4bb1166012c2b0853c8acf00cc2b346418c8202947934785811a384215ac511056909661a2825905910ad6268821a8513009c42141ef8512171401f87ed107e07bc15a87848d1305048318146836b00ec0da4685860a190c2e4803f095e25ac3f680c9043e0e8c6ec832906a60b121c7c5c90d0a1a241c781b281c33a7c07046bb8c860c143fe4595886e165235cc707124513c61758e4b06de01a405f413182ae384426683b91c7204c41b380b689d7056c42643538d120d4a186c4eb061910d64b68f8909e23842178c5a5086902ce01783ef1f1225b442684db0e3e142443180b30422050c07482f0816b02d40e8469987de1a6205fc4cd017e0ee225fcf6b1f650a4e2238277052508b67c18f6b100904e630682e3109e1334098813306c20ee405b8138814b029411684be8d33029425f8641045b0adc11646419e4e1e542a084e700e115ee2e48641202e0c2c36d868d0af637e435c85b2879b082c0188dfd079a07b21a9c685070a1aec1a9898c862f009c3c741b791c206dc18b449d822e1272308c3f71029158e1db841f07c21842107c023105d010628683450082178c32e8e871f5d01ae01b8dcd041a083c764812911be0c8c03541e783ce0b1a0ccceeb1d8501b6284850500d902de2b180b703310cae1ce869906fe26b4849832a8d330e743fc884f06570cac34c85070261128e27184a290e716e46c7418d831a21cc6b284411a9d21ce22384451a8121c62dc8ade8b0b161437e486f805638bc704484587ae1292241c48310890e561ca814290db00ac1f38e290d2921ae0428d1890bf100c73d8ebc8b9f00a42e7468784861aca115c0890455189607b85531d1a0522232c03d09c623bc1ec86870b5e0fac2be86250949117e271803d01a10c760ae831d1c5511462328ec0882b2c4459d81f916050f562ee841508a2117a0b0c08f097a05841eb83d50185058625b821b02c20d6222ac85f08a9218628284ff2059133e2cb8599099d217e25a83ed0765115642f811310c2116422a485f89ae16c41dc83b507d60f5c254463390be41e2068c0d10291155631984bd0aaa15e44b74869806a033a217c55b085d219e01c83d890cb192415f486380660f621ebc4b507ad217e2d6880086f706141bd4633897a128a26bc4dd09ae19a442f84dd09ae19a431983b890c3044c1eb841487a7023c00883d320f909361268bb3048632f2126c247049a2dfa42fc3eb076921761588e8a881f103c36e485b833603d231dc2711b7a1cfa1fac02d07ea042c03645618c760c942b08f7c90af10cc09f485588620ed2429c3a505623fb2219c4b70865091612286b28f333eac3658f8c8693178483c83490f3120561fa813e87c719a425b870107c60ed2270c11f09c11b5613090cd0da91cf63c1873d1ba519a6215866889c3138436544538126114a22ac455027d203e83c85550ad11e6601e845d0a8a109c1ec84db027d1dde322813f02c6246a136c57100820da413646879b86138c2d78ebe891f0cdc08c848e825700cc1f78f8902561e6230dce310e5621022c0c3ef06dd15de03b8b988aeb1dd434a45298232021402b448f8a46396a22dc0190036004c571441985960d74163424d849a09145cb43db970e16dc5c043d78a5e203a08fc45b0b8617742478113023e003c50884190a5e14a40ce813f09ae0f5a08fc11f08b6170c1ed88150aee0ee2247c45b0b8615d42478a11001e0f6c40a85778b8606742c08686891f15d42aa848f0b8614ec2bd86868aeb116c2ee8415091e106400788150aee2432247c03d08b6170c1ed85dd0aea123c20a84890c361be40ce448f88b6170c1ed881509fe1774299848e8ddb1bb45ac877717b521462dc8d80840f081c1048128836b0c0c0da484f85c6248a426c3b713060ed2425c5bd1af521260d080ed05a6211e1a0812881f3024c02c80d908c6155407c81a70a75211628d8505027d0d9619d8365046915960ab856484bb025412e484381061c9a038c157005e029403882b701be085c156c39d0351038638382f280d7003c038806b01c20ab447d46838c8e0b2c36386c30bb61a0a19ec96906d20cf21b1c2e306c521067238f671ee508361068538907f404483483de8a6f00a42238f230a6d20f6220846e8be713541bb45599166012c26885f28973066c2a04195832a156425c47fd8ffa0b1a07cc03501f10db61b690cc86430c6c19088e0907702041378df70e3120e622282731b9119d62128185003219d2179c33d203a0bcc09448358c8e0b2c36382c906d20c640944833804a00ac57d48318a361414230813e87bb0fb426b83dc905f07fc495482d802a2bea415c015161120a6216805888bf117c09f4827864e3fe2412c4451d55208e1ce821e904301dc390c0190e412076212801909f504d67c3849c817f02fc09a481383fe3f1a407c529027d1ff60f382ca8ff700f445f81488fe70c2c79d47f1859206dc4d647ed807e172c2b3cfc507de1fb42b383da8fdb0a8473e44ed807613b21ccc07b07310b3e08a82ce817b177c05e4543811e150a1bdc08506f5103600c840c8667021419943e580560f921a8c08306a10d36042834c820311740804501860a14023f3c0391d8d1f7e00788c289f7046427d45f1823217c2331c0870cc5) (ReplayFast.packedGroup 6 0x2b641f78545076a15a43344393823e2f9c13880470f0625d45f240bb83a6047c14c805b0176044c249826f0ce6124c08f8019184a30a41308c27072618bc313899e89272de400c8c1c8177009c08c884b125a1dd43c180bb08ef191c42040bb804e074c08f829900b62de46488c95183a09dc3528813030a044c0fa8afd07de3b941da8c930c5e02ec31389088767016c650805b023211dc02d83b288ef0d8c1f6c5b7194d0ece5ee8c8b076610ec21443c78b6e2fa21d9cb7b0032307a1d6c02715b1038e047842d1e5e05b46e680e30185016e02d83ad0bc21b321d6c05b011e17842168f2f02da030c1d680e31b990eb61f8805a86db16e41adc5bd1775016e71b805a867b16e462d42cf8b7230ea14bc5b9176107063c1877504e236dc7b38db080b7074c039805a833b16f4633413f8b7a364a04dc7a70f82101a039c0950bc2191c36983450bf6398414b836d0c2a1b0202dc84b00b61dec1e380730056026c2dc8647180214d472e849705f62f4c25582cf1815026e121801b0056046449690bb0f0616e427c8c0908d60ffc606405b909601cc02d809b0382191c425813f003a04540ce413f84de191c015813f07da3f3209fcbb1027e2db20e0c6470b7204640ce801d16da0d8c2df8bbe833b00ac39380ad8eea1e0c420409b8c8e016c2dc80731096070404d8119022a06741dd86d3015a11dc1ad8e10833b0ecc577813f8a6a3972056c1d30b9a02b462d8363026d016e09f807300b6067210dc5bf1a61067632385e10da606740cb853505f60cf4249821a833b0eec36981d30b9a065c056c2fb0ab9016e42583ad003600ac42581190e321cdc1ba84bf0cf602b40ce805b163d12fe01581190e321d042dc8d2f088e09dc35287a101b607d4017865280b703f41f3805a88d71f0c3d48119080d0eb600d811921761f0c3d483ad080f12fc24d418b8c8e178429a804b03150fb63b9877f0d222ecc1b58b6e8137006c04d41c183ee1a1a04dc26f0382026a1f1c4df07c5078e18381e28383070421443b38b722cea152c2ef04cd07ee03c807f16b9065e2dc8d2483170cf4235858c8223135420340738bc20f54380818b07aa01cc04a870103f60a943ac85a50b3e10b41f683b30222130c0cb47598e0213841ea472d8f1a08da380c3d50236074c1ea811f052e01ca259c5c709651a9603f86a48ad300cc26d815b0729062e0c5872c87e7008c0428700869330f42da8c3a80e701cc30983d4833b01fc37c80ac82a316e4605407387aa046c039413f8b722e6208dc5e10ad214cc407845d20f200e41a4819d07b101ce03983d5023e046c4258151055204fc00d80170eb10aa6011802710e104fe08c892d0eea1e0c2dc813f107624ac6044151823604641ea811f00e6212c2dc80ac827f07dc0a882a9159902b658d8bf509ba34ba039c3d5023e074c2f08033015a024c83c845d101e15a42998073027e0fcc1a483d8815b0f5408d85b9109602b4433c5bd180d02b64b6841f07de00cc2a480ad003600745b681d30c8102b61378027023220ec496871d03ea1e0c39d806f0d2203ec5dd824301591c6e00d871a909701e4042807f16b120c613786908d9b10b4797816d0a661b323f2c1f904891e660118ada8e37090c21447038b722e7a154c24309f10a5e04a83450bf6398415482968e0324b43ba86d58f0624ac0e08e06891b009c21481c1107505360c5814c882b009c41d43f18bc2053683e842d1e5e05340b643d58b720f520c5c08f20fa385c797818b10610f562de8d4c8237046c33f435b83a62ec46928c010036090c2148687023a04540fb841505de0f5462d4297853a0e6c36a41378b7e35fa039c03308ba0fc4246886706b603cc09b81a5052e01ca37cc07f0d611a2e2dc8d7c8cff16e442546138bc207521eac1e30595046e36983d505f6170c08d43d585f60f52249c67f0d7d0f5638185350b5e124c24b84fd0d160f5476586f887ab14d42d785e10e020f5430989648e07074c2fb85cd09ca124a2aec55d0a6a086c48c84fd0b5e1be61f186f9204d1a2e2dc8d4e8abb14d448c85af0bc23b2c2ae87010c261afa270c03312a513760fb868b0fc9046e24b84930c8a14d42f0811b09ba1382325c5b9180113863cc855d0d8e138435f450b81220a34830450185ea0b1a1a8c27706a113ae6f68756871f16bc1b585ad0a1a0bec2b8836506d2185484542c589aa099a159c8b30e36012a029c11700a508c60fb878e840b40b438d89188193190c18282b3006207cc0f880c9071e0a14102823120160b1480a85010b321c0a159c305135a192c15983b70772122428583f880d301a427541ef807e07bc2e9483f904e087a143c28708e91d56266836f07720f8420f84008e3713443aa418f887e187c255871a82b300ec35d40b786de13340088131077212241fc859f02b226fc097818f016d20be01b8dcc902b0c0c01d87fc826b045c09a425f84be139c22845958042020c78c85951d851ece7858f9b1e3115ee272857a83cf191c01d830303ce1fda332c7b30ead096612c80448657133435b82e3109e0cac48886648fa713341718a59109d0ad615a87d28c97190c32582ca8f7f02243df8ebc81430cb405047f9859a068227fc3e100e1029670885410f2a01c427f83c280e3029403845559fe6138c2aa88ee80e315043ca858300e1))) (q (q (ReplayFast.packedGroup 6 0xf842968f1b0f5209bc718860b03c634ca0bdc4410c8e0dd42758c42813f148422081d3013e1104708807107c214b43d187af0f9d027e61f864709d50016002805b009204ac00b801d003604340bd809f0ce60d1416d808d109e0c3c5d7409f80b6012400d8017000a06fc095801d021a05ec26a809e837f1bb4564409f8bc600bc0ab83150c8e0d1416d809f1df615fc1348129046a0ac4132417b82f606fc0d48b36837f00bc18a8baf03530c1c022417b89aa1bb45d682a5008904363768b68816338443ca81310a82025c05883910b0606a41e1839d0c7e170482640a5838a070c359400580b6012400b80a5021a00141ba8b36800b016c024812b014a043400e8017037e09bc002817b013f0dd404f417b86ea315a002c01d09a20dd462b86470bb60014001800106ea0d2c3ca81571ad2066c1c88389087a3f343648775065a0af43b0817a837f348458b81e31871043602d80490256005c00e810d15d604e42df8b34821b043413784d50cce016c0df809f8776074c04f41bf803a1e72086c01d00b630e468c81390b6e347a052c05b009204ac00b869f014a07e40df8b330c8e04320dfc05b03f2007425c8267037e35cc0f1c0ed03c638420dfc001088e0a4c1e481bf0f461dfc3e844b9803a016c26884b918aa14d46b944b9803a000c34f84b90c7e043225cc05b03a6315c70884ff097107e600b801d1a3a348458b8c390aca0a4c0fc8d188acb134429ac5651c21029600b805b09aa029429a8b32814b016c26a801d014a099c29a81310e3514d60e1829284cf14d462a40a58cce0eec02d81d31a3a30e413382ef014914d632385348d831dbc3ab81bf0f5a36ec4e344eb89d602b2086c0030b720432187c6f30c7e176c18785578d82155c36f45c78b722ea228ccd8f0d8a3662289c5b91691091600b801d03a62bc4100824489e731243f28c4a88f316e45a641979bda1f3a095c04902563d241ea412b8c8e005c00e801b03a605c42908177032e19cc1a28045011a0b2418c8b71174604ac5674197802e15240568ded1bea107c2dc8d4f12da2d220bbc0630f5a36ec0e18fc682e3016c7a9404988f20124325416f8e5a3f9a06ec26f02ee1d0406e816f02e237220bbc77d0f5a05dc72340498b8e016c23c8d5f08821de40158647009204542798197068a16e462d884f026d01263238441005642ec39385b90f6a02b46928673011a2ec40248d7a82bf05bc0af891289e709bc05687451bda03740b8840488f31d0c2b4444b8a32144c23c84f308951d0e2e3805b0e011c6e2df8d708e0316e42de8d630d470464290867c8b8f171c33f417782ee1d5a2e3c5690b8e0f5435186ed811a19ca351c05b0d46046403f80270e521ed403185b90b7a3d246c746a380fe009c49687750b7a009c68d86a31ac51b362de85bf1add1ac62f884ab0772107c27d46738c8e0962315cf491ac9171e33f856900b6163c1ea862b0ce618ac08c80270d621c6c2eb8f491a6e171c6c746b19e9218b234ec5bd16611a467ad82c88c57046401387290f6a24b4031862a8b9f16fc2e746739e9219562dc8bbc82a316fc0a846538b722ffa320c62b0c5b16e46b2462b8c8e1ac43c880ad05de180e0228d188bf716e46a045d7884a13ea2e3c1f90b8d173e2dc8d7e8b8f24f42d2c2ef0089163e043807f0b1d163608c8115188d14d6013858c80b70f8c02d44a79e8a32ea1f1c6450a6a12a425384d907c502f601a80bc8b1b111c78780ac8ad316e4433455d8b7234322a2c081004e09bc3a140bd88c602f402c4537984e16d461243b38766333228ac5b5160d13e65f485b717c5134e66484bf8b6a334225cc44704ee3c6c32a82ef097111f61f68ca088ef2f8c2da8be488d7171c73743f196f6047c5c243e980f201fc5ab43db970a006461443c788b62b1c00a8b6481b71f043d384d50a29016e71b805a8177004c5c440a19942026e2da8ca280e709c4050805680b70fc4039805b197616d402d8cbc80e702ec02d809b17c62d5c0398019078e2f42039c05b16ae074c0398bdb109600ac496878306fa2fac1ba8be70dda13e204dc0bb07b60fa402d864703a601cc425846b01b6026c1d985b500b60dd466843b38b6a335204dc3db0232026c1d940db84de111c436847701b62e24563844704de00ac0e087a70e8a0f2406e80d789a2066c06b40db83820276223826f00561e9c3a283c501b6027434e84f90bae1df43ed864c88ef111c137811909aa1044149862d0a6e05d42eb865488d7191c02d869f17020064009810d184a2c14664846b06ea3332235c26f0776074c33384d5013f384403880a507c20bbc04f43e983a601cc425802b125a0eca1edc1d300e612fa1bec11905ab42ec235410d84de0464015844703821e9c3a2862b0b9e0f241e280db01ba134c026847d07d21eac40b837d0c06186c3f140bb83a601cc02d81d3017632ec5f08b7f193e323c0898647004e047c1378299197e0f6c23f82d502562c0c10c810d03fe3ef21edc05b191e009c5bf8c23008e0ece3ba878308ed02ee1d980bb1096016c1ed8be3078f0d8c1e343db8c8e016c25f85450aba004c09c83da8abb047c02d81d30aba2c241f786408abb009c32381d300b611fc07782d5025617ba2a2c027125a02b225fc05b092f32441c9c5b5192502ee02d80bb17b62d5c5e883930046) (ReplayFast.packedGroup 6 0x307a0f0c1e303c105c62e086f309ea05c20f1c02b0d6202e20f0c06f194a01bc1ba81c1995206763628ca2832b06bc5bc41718456078419682ef1d39059e0d78c8a82570704122812a82a3191c348413780461ac207dc0270d6102e60378f44816f2dec2eb8ca2815300d405b406f80de02e42dc80050056016c09b8f510152390c1ad40a98c8a02a41b5819c8153090c00d8085030a0454006871d0f660e6439c875d086e09a46e980a907fa03ec42d817c826f00140d78548817305c433f406f80de0f54322800509c602e4252406f80de05c40a8406f8b7201ba05cc6451b8614ac2718457017101be14f8171000a03340ca813700de1914043800503c6059c00e811500e6008c72180a71599078e3228dc30a5614442718005007209c4121876f086e0f6443083eb0eed059e30b8e4316d901be3228271010e01bc624801d022a01cc0118b271ba22e7c0f184251a9901be0378292826f00140b8829f019a065413880871a8e191c09b8c5b003a04540398023167637445d88f6903c504de6a381d3026e008c0b38699167504de23f82e3026d06560438d251a1a191401a84e31b8614440ca801d022a0a9401180a716350a9678c843707b2218422b8746853f16e40b8805b000a35046ae8647035e3464435829f054a008c0538b2e854b1cbc628801d022a01ca149c5bf1aa105c600281af02e20a942dc802b000a0af41498647000a05dc7218bbd06ea0c3a149c01b05250af672185211732006c03e811902221c7469987af06ea043469742a582e216e400280cb00b634647218ba9003601ec54f8a9b0c8e00ac08c90bd00e61ea43e18d6506ea35a426a81111f66126c22583c882e305c40d7800482e305c41528005007200446f48017003a006c0e985b916da1a6456642a582e2006c0028e430e0505c60b882a5061a016c15e80051c8603b4290832d0b722e7c7828d4c857b0c342fd42a582e20c342ae417182e2152415282bd000a00e46e682db0b720c3e5e086c517750b6e2dc82db1e92366413883f303c63da45a642db8d8a3d2428c827107e6078c7b48b46857b16e415e8c6d02f61d6a15ec0050072074c36285bf1e92319c0bd80111b2e1a641f98b4a854b16e46a986c51a990a7e3158d40852700ac358426d8e321c9c6dd86d484cf007400b8aea84cb045c03942458f4e19b210bc5bf179107e62df8ba483c7021c121873d009d01ce3928072825704ac2f541c5810e00ac21f81c10f4e37b46dc83130809070e0428079172906fe35f86cb0d8d06be0488672832f006c00e8b6a832b349430b8c3a82f3008c56e416796763c9c6a3415f8b7a16fc6d141518b72351c7a48d7c821b10fc3e740dd8e521ed43e74005800a15a2067cae10b6e2b7a05cc4b50eed02c621f87b280df3ba4224884f05c60f42020c5b717f50016002864506d602c40378017003a0104002805b15d616fc2ac8af48163001430b804100de006c00e8017158a2ba412280b915cd01be06e8041000a074c058806f022a08040868441009216e432290c7027a1c54022800f05de21bc26880cf0949043608a85b9021a3122037c07f004e02c4002806f008200140a8815f00fe009c2dc81f70e3236ec39386451e92009c05681df0b4a34320afc07f09ba04f42dc86351a9d0546058804102a2144c02085b91e922c9a0a8c027088a1e44352804905de011433d40b180b6001402080b102a204543ce415180fe009c38c869d1b7607dc4e38e0905de16e430140b182a202c42dc8f491a81054608a8c45021b04f431a40b180fe009c393864080df11043d94041800a1cbc00280b10a1a011418c82ef0e2a003c1a285e3008201fc013864500b6074c0a8801b003a043417d84410ae20e6c1d2836506d220d413487310a5636c43088775042e01bc3a2861882a302c40028041077601fc013805b032e11043d9817902a21c5404683450a1a04f42f1829f04da06540af88d302ce257a0cbc04505de16e402d8c51022a1e446b28151871e3cfa058c0b101bb1cbc00240b180820014322805b01ba00740a880b1059d05460138c3918a209bc7e687730efe20c462940b1816202b428887a70cee12a206ec04100fe009c002805b02a2110406e815108820124167415180fe009c3ce81150e3a16e43bf8d191062358a06ec1150f65012603f80270091010600280dd003600740a880410e2a02343978b6682a30544053800482a3037400e80050e5e13cc61b40dd81ba0f540028041827a14342f1864502f2138c0a88f49094a010413640dd800a029c06e415189c60d2a06ec07f004e00143228151022a03720a8c151000905d62dc8c4882a319142dc81af1891037639385b9015a3432024c26f01ba151402b81751e3100160028049002e21c40028049003a1e5c098815082f7191c35b87d30c1a0dbc2878eb482ef10fc0cb81c0825737b40e0409f87de0ed42a38f8880e3168c3ba402f8b4602b2002c67f0092005c00e801b000204ac00284410a4205dc70f8071005e027c3398345011a03b4569409f9c22023404f8e11011a078c40d8bc0813f0dd45b9402f805e1bb4567402f813e00bc18a81e31795027e3c28b7080e3012409580050a4202c400084411c3e05dc00b801d013e05ec03883751645027e04f8b1e8163110413786c080e311041dd805b03a6384405882ef00e2)) (q (ReplayFast.packedGroup 6 0xc16324830505f6115c1974317896a1d1a188c079062d083e03c872080b3028410780591e85035603b84d50a2501660b38059005603541ff83b3062211dc414836307bd0c4626a847701b220a44d08511062202f42a44311878e0c446128b81022e01ec7614311878e16d45c18c27160e01ec08b83e681ab177406a83ff199a13541888c25198e16ec66584cd1c2e0d8a188c02b022e0c445c080770a25035606a80db8272102206ac3ff0b6a00ac2ee80db012a0e4c61384d5022e0c441bb8b8300ee03521c9c3ff19a9036e2db805b0056036c03a808f072610bc26a84930a2630bc615863d1e621f040564513822e00641164493811e016c5c5873310063cc2217cc2d19c22e2417b84138a4603121c9c08f00ea016c0158c9b1932124c18bc5230221036e2db85b50a92335461384d50056045c06d8377062202b4818863d00322e1a17bc33719c10b1e00c8656837b0bdc163412fa09e04bc209866880b30c5c65d8c81005606f45f180d900b214bc2138669085e136481641bd8bba192439785b3184a05345c08047015a324443281bd065a144406243178a260dc2107c09b1e8506461778b7d00320c5a04dc52b02ce016c04d8ca11992333c08c8523005606446488271010a147419b834d0666015c3be87830f0233343708dbb0ec21f0440486431b6205fc7988f370d560bbc09284d10ca21a346128ccb0b5a05341b1419180b600ac6648ccf012a375c291811917c6104466680ed065a0c642f281391cae30940a680c51701026e04d84be813b0644865409b8136059c2958393041e38dc708808f010a00ac2da840917ca2e0c31e80ad013a24b228ac0470f0625d2107c05b041e143e2da8cd6841f16d4583863b041d0e4e0b3850f1dba0e4a287ce370a2a16d42878be48a5b32bc2db82fb1969058621681611c2d14ae1b8851985f60c64289c2fb0811143e223827710d914365f686e317d50f9e01283e7100913fe75e84e38a3e12ac27144f98b7204fa271ce830771128e2dc87688333066478c4465998232f222fc021108511762228f06886b029c1b843d1804e20821d8cd250b72323a1b8c67f094d02ce21a80b2855b33d42da8cf681d302e40378cba814f138c1568039014e1174400863307b216bc1d884a4814f0ab401c80a707a2117c00884e3055a03a423284b506e1117e27182ad0072050c22f88691dea128a1e8c3d10aa90f3e1e78cf089eb2e040ff8ac689e7022403e8b8c89e304543dc44d78a4a0cdc78244c78a4a0cdc70a42c785ae0b1a260c4b90b762efc00c8c6a89732eec00c8c6689170dcc1efc4090633331c2dd8cca861f1f2c2c283de81df0c3c077431386320c4c67f43539b1e16dc6d1417186a605c21b2c48b06ca34b2245c5b50a990a9624582a486af339c2db8ce8855b0d5c15644a9895216dc2dd8d628953359c2da8d6e88ab347c2db8d18881316d466943cf8b6a33ca1abc45509ae044c1ab85af108a370a1abc03d07be0d5c20483ce893316e46b544878f9625dc37e447f866e015a002cbef000a2f7a22dc967095e208c58a444b8896005400c8ace88af0b1c20c82ed073a0d1a228c3eb10a9030e24380c288972dc40098af2878f0f1c22d8017003a2b12224c6df0d850c765cc85b717390ab6156831c887b10f456c801d15ad10f600b801517a110ae68485b51a0510a62148ad300322bda214c013002a2dca20acacd0b6e2b42202cb0d002a30b21fecc970b6e32421f9ceff182216dc60343ed8eea1e0c37843dd96be16ec5b04369839e26ac0e8431d807a138c053831d0b5e12a41b4827487a316bc1b542ad8b860ab21e4c4290fde10521d7c1cf126207421ccce731c090e462dc875a863b138c38988ef08e216642c38555014e117a156c4e3007a114401e84e3014e0f741ca8555063a0ab40ae438f86e613e21c4c37319ba16dc66643738b7216f42df8d9086df16dc638436986d60dcc25a846501a10d962dd8d3086b716dc2dc8be886a716dc2dc8c96869716dc66f432b8b76367a18cc5b51d590c4e2dd8cfa82cf3d1c0b3430f8b6e16e464242f38b620d4a0d5c98103550b6e01386a4858305ec19542bd856e214a126c22104990a9603c8674853f190c3f84293864e0b0205fc0bf1c95097674f82f2848b172435d421b89e221620f1c42b077106f62f2825c82b317240ac406f837a01ba0f0c303075d06b60d687488207154c08140ef81de32020d4c0870a4a3c620cac5c31e6905c610d8c9082cf1dac64040ef8b7e33fa05bc0b701de191c04480b9023201cc01180b900de0c34290811902ce1b1404f8b0682cf00e458683ef0b6e33741da83b7083e12ac26384c11bea07f43d883d91c161262077c06f061a3d2466c86c519a102de05c816701de02da06ec08701b902de05c80b7010e00ac037852102221a8c5ed81a917d502de0378c8b17ba19cc013808d016d03be0b8864702ee03ba0b8c0ef0056022403785210d46044449680dd17ce2fac3ba8783086e176c0b840ef8c8e01bc5ee80ad0512045c60f80ef07d9059e05c806f03c2059c0ca808704890656015806f035e148464a8e43032a01f40d78375022232620f0c0b903c2390c0f14245805610fc06ec11901b9078e323817700de2dec2908647011201bc08c807300462bfc0e0830701da0cb46db87830ec2060470a819b0a82) (ReplayFast.packedGroup 6 0x1204297879b025d012e1d482f501ad003e269804b001e026c0d780450a4e2f8465682ef060601ac63f409b801e012c293804505de06bc03883070536026c1cb810d190e0e645f5409b97be31f41628cb680e30d143fb406b80e23812007c52b00d6012c04d80bb07760c1c076832d1242036c00780750122121414d805901ba05242b7872281b70c1c076832d034238444198dd70536076c06e810d010e1c8c3d68de50336371426883c5028a0f8486283b680d702ec04d804b00d601d4048848502320712035ce1100d620cc06d8cb719c2321c66a843f0a3e375c5f580830b3a16ec3da8cdd1f4a1d5461640db8232135470888331bae052c0c7808301b502ee04d804b077602ec2e480c8817700ec00883bb00ea02440468921023208ac1028b89017600640da84cd1841026e0f0809a817332ec05c8c7e813b02744a9429d8bca02541cd83a5053a0ae202ac07700a903462f280950faa164446c85990afa03420f0c1e100950ace8078146853710fc2238bde840b081426a80d30ffe2f7a14ac43f01b908ae208814a840b2fac3518cb6813b10b43cd825705a21f7c2bc809d0a75078601d8ed8838b063c6708cb717d610fc0d2cf95032712ac14a418f89aa052c0c780db9972036c63e414b87662f7a0a4c5211bc904d630d84eb0f520ad204dc3bb013504ae37185250a1d02c627281b30162164c3f940ef9cf2385206bc7072125034e01484471e1501ae5818319161d0146268803506063c443d281a5029601740fa861d0a7207c419185af083204a2025c04b09a5013600a86b08097012c0268c8f05f605c2026c04d01a6012c646843f010e04640868521072e1ed464c815901da31e4196802b21761c8c06b8de4809b012c0268c8f01a60ff2026c04b01a6323457e802500d631e421f8487021a14841cb80dd0f5a37946e284d1078a0524026805107ca2f6a035c43f02b2109a025c12b026a012c32481c505f603ba025c04b02560bec324853f0606106439782ed073a0ea4824806b053504d609580d30a5902c627286da809704ac06980850c9204d421f81c5009620cc57d84571836045400a8f1901621494644404b8c920dac32480850326007c012866106060cbc2f784bb009622cc29e86b50649064e10282b30c9214fc01d8303218a0cbc20c8147065a0bb426883211b7223543d182690efe08aa09acb01010a1cbc6578c21022a00541f385b709a222cc65a412b889e034c1c98135032631fc015812a832710fc018824519860bdc65d83bb036a07840c9802917c10bde32385128327308c7218b7f030a0c0c0188245198614fc165841900d6064c74f8385198a248410186e3126506d61818031048a06d20f0c43f18464344204801916fe390c5f083670c4e32f20bbc7a90f6a11ea0adc19b09a23c4209ac135021a046429087b10ebe056c321817701120c1c076832d107206045ec819b1c8615042298b7682b710fc1cb8521190e05dc20b864705ed04d6018843f077604341cb87b10ebe0914181815b00522fac721820d171204d426681b583c215043ca84c3078504d62908089026a385466e80e105ed056e1818031048a04343d68dc5087e0e5c290808901ba37941e284d107c23c443d28795076a0edc0cd815b0c4a1c8c4c1832d05ee06d47dd9092876711bc5f64393889e0e4c1d9412b84e2022421f8feb198a191c09543b396060094044843f07661d542324513998a2484371850f866e19921d9c089184643441d94393889e0e4c4198089087e0434290839701ba1eb46f28dc51b7613441e281490a1e190c0768177065a20e45ec450f990e2c34028892a829300d472180bb060e03b40a4832d03361c8a05dc0bb16190e4e1c9844e831f13540c74393887e05641c9810d023214841cb87b117d6382c7bb82948727056421f8e43023214841cb8b0d171200941c944cd82b210fc1cb8c2c897f111c1398f148927020403d8bdf1c862df2132c01504c90ff657e802507fa323404382b2890f020c03e8bdb1c862de2242c02900562f6222bc4bd0ac60ee202ac01300a9114e70a8c1a889f034c7a14427872e3262204c089089e20643d043b3802a22c465d439380261ee21bbc07b16f90d9e21f85a30fc219321a5c5b519990c66580846f16190aee00a8c2e845b1354116425d8a4638520edc3bb00b1062e6118b03002a038e868808508fd036e015844704ee3c52069c3bb07f6034c02c40d5985a03145c440d381a604e406d831881a7076c1a586670316034c65d8ccf1922309466384d50b76332c2a180e1170209841d283a9030a091c0c988f3155e1fdc18188f90d9623b433588fc81a7062c06985490a1e17842da8c27022a021406a80e31705035626a801907ce2c1c4d080d517c9034e65f8cc5197a178431380d301c7023c21680e31e5e106c150862881a717846118c8f04c22dfc126818501a618c412e88f7055f0d9c0c940d398462dfc0c283a5032623dc15d84850c5e0abc41b88f1084e114c47580d317c10d2e0ed818b06ee0d2a06ac02901a90d2e65d8cc9069632421bbc549097e0dc41a5c4d50dc6123a182c50f199d076e0ac83b283171cbc0b0837703b6062c66782fb0695076e3308305001e076a1bbc377198e0bec66943778d3e0c1413084870a920cdc2da8cc91702309466686e3030a091c47e86af1345)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0413b807f0d2a0054392406d809200342fb81c500aa027404f80730bee01b204ecc7d0b961b42039c049035e003202ac0490a4e003604e85f700e64344490805501aa071404f81d301de0034186812e801b074c0ed808701ba17c4761871d001a1c6427d84430872111425584ef0eba1cd46dd854b1442287456c8be3076e1f340ff87890d2a0f843a9857300ba04840be409d8bee01cc868805501aa01240e28cb918422f7c04e8b0107de1e141db8b7d09561d3c1e8409d802a052c16d40738092025470885f7009201540e980d5013a0f1c1f48072813b02542f2809c80e717dc0e2804900e6026e321846a80e701540e985f701aa076c868871d0eba1cec496880b038a01242f281d500e616bc15f832d01360b6c10084f51c2a02ac2918b0e81372fb42868ffe80e7062473740558bee01540e2809f0bee015406a806d80920714036809b078e00fc18a406d80da172c01f8eb3007e172c23a830303e20cc4344406d95f61c245ec4063888a009c06e40498bee038c0b980b90bee0714024809f01a23d0a024c06d02e603440318c23191e31fc5f08cad1606111400a804880c701b40b980d100c6307463c8bdb19222bf40a48c8d022e0ad2031c5f702e601b406880e30c8e02dc04480df03b6018c868807280c710f40568ded00c5037e5ec8afb01361c2205bcc7d17be30845808493004e0992036c5f7038a0c342fb817301c602e42fb81c501c6034432380b70b5a060c6e783ef12da3e242ad806d109a07f443184e701ee07640df83f50cba04ec80e406d80723a4c03684db01be050a0c1c5f7038a00e46e681730bee038c06881c5007243441e385490c8e02147a18183030e17b41a541879906008c583418380e6059a05bc5f7038a159c2fb80e301a243440e280391b9a05cc1e385491e8614842b08167004602dc58241738bee038c0e281718b96079a0b7c08906ed03462fb81c501c6046c089861300b603445ec8c79053209cc6408b7718f217dc641862f04c2189c123899e81a317dc0e280e30bc2191c748405581c6071402a8c7d08ea0c0c142827b01ae0f7a02ac1c501c603540688054813b0274216816e81a3038c04a80d5038a00f44a98e1101a2116429181710b5e172c15f8c1b17b22ddc57d832d004203120b8c0951c223dec01e817306061a2455988270ff501566178c891972045c112805481ab05c40e280e3103e248410181830072061c0e980911c860c347088219031616b42d78659040a0cb41a086ff01aa1b8c4cc82870401035615d80d4850f074c10c89991266061427a4205812208ec11c82cb05920a2c17a816883170f1c0438119061e193c0cc876300462b8c5638b0d160a061470a86e30b6e0cb44998b0b055e248a0c3cc2f0122390c7088b8b161e008c40e8cd68307207c7a14171838a038c1438f7a81df30bc5f6810d161e32e408b828904ee1dd434a8cce81c7038c6478cc5038a0cdc0778be10f261df43c087db101205c41868cc282e309cc37186a90bfe17a465e40ef81c6323c66281c501de31fc138851d0f0637b40b88101195a3da433141719606008c0c540ef807233146478337010a172c342830f19861b8c40f820312421fb43e289d104d215ac1a383a50c09038e2a4817101de0a640e2820501c60fec101892103060cdc41c82c683070fec1388bed03061114013806307de1eb44d98ccf1b761f6c30040e3830e07140b880ef040a0b1c01380e3061a0bb449082f685db0bb421784e10809038e013827101c50b1e138852306661b8448a850c830f07146178cb9030e006408684e11715061e0e2817101de08145f68027185e045c0428727015a045c5f682050b5e159c0c38b0e840b02146448bd9066e148c13987c5061a321a0edc2050759062631e83de81df05c40e281db01de31e460e809f03c62bf2077c3fb12420b1c186833701de0d345308189185903be60d8c871c863c5c0778b76858f021c08c8c2f1912390c5c58019199e16dc66f809f0c7a2c3c011807283b705c424b81c5061a071416381670a460bdc721810103b50bde1a68cb685db148c1a641db878e148c19b834d03b50b1e01c8c2f19723224080895304e22c3c5c58cd70046145215dc023161905c615d81c5058e00fc2e5817105a318f418187fc858f071401f85cb0c9e1cac18184750ffa09a431e873f1d090aee15d81c50b960c0c23a8b150ad6257416142c5807e172c181845b08e90aee0e2803f048a207c65c8c8d196e248437182b9866606b613484748313021c28f811704e20cdc28e83331fd620e43c186e90dce10e43b087c102fe060479b8189095a06b215ac45f04ee15d214dceb1077108ae19685210189076e0ed8b0c833b067464e4225812a3b220c1cb0f021a2fb43848cb8815701fc00a818501fa38540c180aa840b00840118bd883c7005409b41e19c2a39e478b41db84e2008c29441c5817602820c7c03f0b96209c26d82f9028d061e01e8953199e2e2c40982c70ee9015601f85cb17da32e4587802112a605cc0c38b8b04d210dc02a414b83fe32ba0a4cc1d002a2bf2080c3ef0ace3e240898100828b307c00a8afe820316b4080412f887a026c1a88404821b0aec587404b873a012a06dc72f0c9214fc181832f083241fc2a782fb05d902ee28c800e813720b460d406b812a12f400881e3044a) (ReplayFast.packedGroup 6 0x3c041c886cd107a0142035c3730c7a0602005c15900d604bc064800b09f101c601484be801715a401480710016045c2de8f5306e6051c2508754819313e42b4806b025e03242d6814d033200a411685b9010215da064c3730c7a2052038c4d50a9201b404080d280d704bc1dd80c902e201ac03884f9025e061c2dc818317fd061e26a8119089a3d4a035c12f0776149c0358187033306641b183728333045c0a3418789f2179404a8569005217cc0c38728825f04bc1ea40c98b92234436880c8825f1fb409780170945063e3428f0103dd04be2b4812f07a905c601d83030ba504be33f819902e2069c28f85c50b7e16e42b3847506060a0c257821f0b8a00fc6ec882708ea0a0c14883030f8e035c5a5818f0b2a04bc08b84c918d5069e0cc811f1ea505c60b8804e83330f540cc819d807e172c23a830304f61a2425787ed107d066e11081998b96159c1624193807e172c181814082e305c41ea41918ab20f7a0c6c4410349062e5be801918410626220802909aa064c30f418780ee0db20bec7a90f8605f20c1cc0f180211bc604416d8b7e05b20c0c5c5135d05f63048f6b093505ce2d6814c82db16f45a8414b9ac2052c6c5415b8b7206320a5c4411e0d051e2de85b918cd050e5e985b517a905060f98689104e05742cc85030719030e0d9830b0d1101ae2f2808f085a1e6c0a0816d090201ac06183d682831794047842d0f363b244a9816d0fbe15e412d412f874e0f2a095c0051056038a083cb0700262e0a071c005185103862da8c7081ab0a4c10f40d18b6a2e6204ec01b013902e61ea80b7800a3292051c01b003a2da2033c5c51cbd015608380c0801f01540b8800e80ab204402a8f01001d018e00e801715d90156033805507aa028a02ac0a306e600dc12280a31d9e13e401b8245001e038414083a90c8e0c0c46a860d041a015415b80b7086e03d40d380630cbe20bc1dc83b709121a5a05bc4d51d563d4a051c00f016e322c01b824519523b3c0ce4093800a32fa033c67f00cd01ce0028cda80873cdc40186d6804b16f45e3400f804a10d4012800f008604e42e74025804a20442e587ed0606024a012c0431d9e003c056802480a316fc2de8da8804b204401b8245027200444178075004a01443b883ab0b7e347c2378d3a80a301440fc83370a46046403987830ec21f040c0815b1e61014601b82450172038c0688bcb00a2028c56940d181c6035410b40b9866e1d2c29181190fd61c6a012c0d1004a02e2068c5bf1ab5009609080250b7e36b2012c4d5072e03443ec843f16a6382c5e680250921003e02180ad001e03de09c847c81cb021c0e140e3866e006c03980e30f05027603d8e3500e5019e0078c9e80872044021405398b616d462e404f8b7a16e46ca404380a610d40298067013a207c02182cf006e09142e5804f025e03da027cc5718aa316437185230571010e029881f040600dc2e58067048a0c3c04e804f025602e402185cb08ea0c0c2ec828101ae16fc69d4043806e04642908087003a172c0cc8eb3006e09142e584750606176414084af01ae0cc42df81411a7a039c07286e31c2222744608043164104ae2df82d11a3d013e01b80670b9604ac027812f8c9e1cac0d6873e809f019c09580370b9611d418185d904d20a0406b85bf0c9e1cac027882f179d04ae09583370a4600dc12285cb08ea0c0c2ec82690502035c39f87810b7e20246ba8f171ae104ae2e584750606176414080d7024316fc6bb40f78b7a31ca04ec05300ce172c01b8005192a336c614881f1966147c19b864f0ec638546f48b8480a7014c04e80ef8aba322a04ececf00a6028407787e90b1a05d404e85b9105e2e7a077c053014216e46aa4053806e091402940e3810e37b43e0892d077e3c1a05cc5b91a69014e02983b11d9e014c04280b71abe02b405c88510a4a374407180d518c6037c5db40e398be2ed406fc115013902e605c852501be36245a18c63087e009400b84f081bf149406a8c5f022a02744178bb481ab10fc09540b99b1631945a2843f022a00744588d8080a715240568ecf016e021402980b90a42046406880d5014631d404e8dd11795028e19b8521023210fc0518f410f6213443af818103360c0c84040d58b723682068c4d5072e1f6421b843f0f7a1dfc2dc8d9b0e7e1b5c13482431bf62ef205cc119017235e462b8523013a37445d740b98232126429183370fd618b2029c0850172032c0e9805308f201462908119004a005c06e87191d860ef439b805080a7148408c84d5072e1f6421f87bd0eba1dfc40385bf0b7a014c19b848f0e7e1b5c355817f0dca090411f855104f1014e5a98c77004a014a05cc08504ce046405c8d7918ae148c04e882f175d02e608c80b90232148c19b87eb0222009459940b989aa2ce41f38d6a816f003c056c30320ad02ae03d85c6813b090c1bd4093806e07c40f98967043e0a3c1d18dd90c1d01ce03d8f1280db16f443940638546430c0a34055955e0aca024c0930b3611842fe400d9d762462002c5f7000a02ec05382fb08f9001625385f7038a018c04f85f7038a00cc024800d00aa434403681af03a60014610807f008a0c540c840638092003402a90d100da06bc323807300c60f1c046825880c7021c0e981db0e32018c6dd8be315b216943c4407383a6076c0028c21195e)) (q (ReplayFast.packedGroup 6 0xb3432482750956001c01580c70b7601842db8c66818f04dc034c19501b5017e13181a6801b01840db82d905a600340348255011a3f4418a8e5900be0adc09480c706820a2c4a6406980d20476003836480d30584034408b868e0e8c1a382d903250036865800c80d3001c3248275086606dc25a82d905a6072c03481c306860cbc1c58449086614c40b1861110a901a60e581b705a60b643248275096a001c03089691d7601a404581630e8e1a0c1a18129037216aa034c1cb03a6029c0db8007037a0e7c1a18f8b065e0734177823d023a01a20dec1cb000e06dc16c8969014e06f4169864904ea12d42198061025206e40e681f5057a10c40b187470d060cb4727806980d201020e5c1cb1ba207140038069895201a41f941db981616d460841cb838a08840db82d305b2192413a84b50866001c03081cb025206e40e681f5068e0af4197841f08620bbc42b8e0912361dd42888ded1bea12a20e5c1d300c20714015864904ea12d40db839f11d23e2c0e6823d010a0bfc1658227065a134426f822910ae1df42188e2c838b001c0538130838704a40dc8942837b007c6e680b4820f1efc3da84ab1f5a041a0dacbb900323192068c1b3003203420d9c061069106261dc83b707ee19a2001c2fb06c900060018001031106b617d8130834f3e2c0e641a5802a004c5b5419d8b76317207ec27107da111c07e84f683370cdc292840c833301ec09bcf59026d012606c890d0afa00d402440d181a22e6a0cac7511c05064e1d2835f0395064612781cd055608ca0c7c119111d063637d818a82f3009c0bc418b8aae1b220c4ce310e561bc20bbc1770b7616d46ce417b8b6e2d02084c08f021102fe7af80be829b09c43db41319d4204c2030c14d00c205ec245414d829a0182084c5e10839022e04584310211060e31f85970a661bd481341779b4e16dc6c94157983216ec609414d8c8e181a054c1710151049660a85b718110186030814d0e1a074c16f86eb124e055c0c140b5804e05da030c0b500c204941b941819afa16dc6c3404180822fe209bcbc30b6e2eea098cd570b6e3532083c51f1be902fe6bd85b71b0502a66d485b71b2901860148e3700520184721848b015204c421a8cb1020e04dc583406183a601840a680bf0301061e2dd85b51b2d060e16f8183039d02fe10d80be83070a4c1b44181816a033477f40b583a602d20bbc02b0f3102d616f8181016a38420a6c139091501860658029030e0534386802703a60b7c00381cf0dd6249c0fa829306d207ac03083411db20b0c17781df1c6212a40bb8ea0829b032c014814d0306086c1b24187819600a40e9818705be073c375829306d207ac2b383410b5e0b220c3c0cb005205340c1858106c9060e0e980cb005205341b280bf9c96216405f82b10439060616f817f839e0da418d839d0746183a0a6c2df029905c62da832a82db09bc01381771c621cac0ee87ef1d9905360e881cf047a07d435941358bc604d2061c03b018505262d682f2809f013c182414182da17ba051c0a3031502de05d80b6820b18dc0de40db822a083a064c02d020902fe17580be8143003c63f4073819601ca007c00f001500a623b80c900e600a421a8c9e80e7002c0b380290142036c039812b800a134a039c07302f60f7a039c0db07be00a40a080270c7a04ac09c800500e630a465985e50a4605240ea83f08293031419682be8257009c04181390292027c0954149800a30a408b810d00e5050606d83df028204940028073185232cc64a8117000a052409584e107b505261378081004e11fa0a0c0db07be18f4092800507f6179c2d9812d99a216d43b241258c7a0b0206dc0db01ee0f7a086c7290f6a1f0c27f40f78c7a065206dc5c307be3e4408f80db07be009c064810d19723234137892102321ccc19b85290f061d843e0817f1e6e049407b8c20821b032408f8921025a036c2e181410ace04340a487330e5600f432741418232009c09dc7290f861ed47138402825b0f7c3a6841f0d261ed439583050e66152207bc5c3109e1834171837f068e0d84099812d098a132c1d3813b1d7d00be7d287c3093900a606484a70052002c0b3402987be03240a0814d01ee04640148639031200bc64c4029888200a42908e1f0c7209640bd808d02a330b466a881d171103de06483df028203dc0a6c14d023211041fd802902e206020a6c14d0c6e020c22080290eaa054408b8c1d185e147c2754151810605420c0c08308820694670417192421a3a0a8c18d060905363c380ba82830eec0058058826b0d140a840f786ea02ea06dc08101063232064c0a70142002c0c880a700b101a622086490269002e06d80c90016171407b803106060a440f281b503e207cc06b80690d1103de00585c500760c0c0f281f103e6087c19386888193002c0c787ed023e00fc0c98011012e00fc3e3825e8017002c0648be7000a002c5f1813906b5032600581c50336002c05d80c90fda03da064c00b0176032407bc0f7016d03260648141067e247c7884141801613440ce8c8f192a209464640c9807e172c4a980c88017036c005412f9ab216dc6a740d58c7a39ba005c00b003a0dcc09c814681a718f42e740c9860600ec0a0896701aa07c2005c00b0cfd01ae08b822c801705642b4812f001601ac0648f5709f23d4c41e804e8193) (ReplayFast.packedGroup 6 0x592040c081022a3172040c085049a26e419b8d8480d302747b3901a80bb390c0008061016e0dd40a985c10442074c0d0830701da0b7419689210292263432d87d700b213441dc841f06f210ec030800100563a946628cad018a2dfa00ccc2d00322e2202bc52501bd014e00083fb03a60162026c2fb008b00042454041800205bc04480aa807b048c02e400d85a61402000c03d0c8e01142f08001068a025436980e5066a0644020818b019e00347d0904e80830d546ee906d08d9003632385e101ca1b4c1a280e10316033c388906f0e1e145a000c03d008a000417086470a86074406081ce80030d940268081008a00f4006806103a604243698001021e1732000c045007a02040308001023601040de8053004606d2029c117024a015a020c03d008a000408d800d02f20102000c045009a020405a804100d204640308045007a042404280b500021bbc0298c4c80030184214800102fa022c2e84069808a02d4020803d0212020408b81e51c6e015e04280fc80a7014c2dd81071b55014e0838da48083011401e8109010200340308041016604540b0404d86ca01840de8045007a014c0408061001a04240878171022e013402b8137026201ec01586ee80af011401e8183031212ac030800d0212043c097813700561fe4034404d808a013401e405380c206f4022803d096602d40408053008a045c09280ed1c6e0cb404280c900ad049600a81b480a70114006806100a6003401e8109010a018402084b3039638dc0a68125065a03b2092c11500ad041e042822c810302040b88045007a0ffc03081bd06ca045c084811f02ee04dc098807b05a9020601e804500c206f4026c1090101011601e804d068a01141708922808b00f4323804d0bc603941a2818b008a038408387050b121cc2083c03d009a033c36840e181c21b42022c38b008903862f183450c8e03940c586150d4e08d4169824f01c1039616c90c881c3039409440cf826a1a0402240c984e20382026c007095200f402686470192041c0e881cf0182044c0dc40c980c205c40de81e30369030642e82c8809b12a401e82d905a6013406081c3019e05c41b2800d00c203240bb8fb50261044e1a182ff1d3903962ed818c818303940b8804d001a01840ce80c081cb05c418684a900c206f4098802b02c604da060c061037a04c401580810181032622880c8819f0d0c32383010dee41342d68f5a8183039408b81e681671c2c0c04041834a0774576403d808200f406080b2818f045457640c185c218f44a2810703a2094c153812903be0d043ee869a816700f4170863d03a607440b681ce807b00f40598edd008102ce01e80410f0a00f402080c10b1e018400680c7017e04dc0de81170032384405981310056079a063c107128a190c14f82d902520d040ca40c1819a010201ec171009a01040d1824f018e239403080c1026e06f408b801910923b6401e807903cd031e00f8ed8818302344728255042a41647e885b101820adc0948341129a0e1c165404d82e201840da8023095201340de408fa10e0a8c1db405f82520d0417f82ca8083001c1b28007018e0104006806102e6017c2b3811280bf023c2168061001a385c83e85050abe05ac0f583591ca63ac42d084cf0842379c2394041800e031c006806100be043c03081bd018e064c0cc8041005604c2020c117008238dc04080fc8083045c1ff8e3701020f24394804102fa055a040c019026d017e03080c700be033c40f8081024a050e013802315ad0206040807b16a90496063819300be033c08c81ef0249033e0c98117018e017c0f2881f010a04940138023019d0496377811f103e038207ec6ef01c30f24092405f818e02d402f819300c2050c71b817f01c22dd457c8c77189e03f45eb40e182fe045c07086ef0792305a0bfc0810f15038600c801515a9022e0098b6680bf017c0e9817e80bf064c06380b5028607c402f8061011605dc09880e109aa2f4c0388c688117045c0f281e7079201ec1ee405f85b2074c02f839f011603b20f8ce37018d00060308001089507ae2058eaf05360ed20a1c0c703d6064c0308e3703de050c08c83c883df018407084c083d7031c1ff8193022e07941e480b503ce01d403d8dd707b902d671b80b483cf1ca43d487c30262101c0bb41e58032005420a41df8b3e141c36e90a68227023c70b811307a605cc216907d1d62200438b410f8066044c1f781011f12213438f85090422043a0eec1a500322b2a0e5c02b0be9041e1698212818f001c1b280070952031c00681071c2202cc09841078326071405481070369071603081bc819300cc2b383ef1f12170c42684cf019213f423883d8820f008c08341bd81c2319c2dd8c6a81c316dc07041b5834e2d2c2dd8b46834f16dc2da8b50833b0fbc4b68f89109a156c17840c7800e0d9400380c682db0a9c1948368818f031c0b684a8832b0c04165416d82da390c1f94107822e022400a8fa5020d064e0038171801a02fa063c007018e115400680c7005601842d48c41063a058e00c86b082c3067463040c7801a018407284a9005604dc06381610d6200641b784b882c3135c0b840c7818a31940da8d85022a0a92062c3370a4a135c0628c5c801b071401581b7059a001c006806102c219240638c710b6a31aa063c2750956031a0b0c00d036e))) (q (q (ReplayFast.packedGroup 6 0x11600e81152175010617d804480730184006403580c20012011c0230bf10016006805b007201b401a800d0002010400284350136148c04c409b8b7a16e42f281d51775026602080bd001a00040e9809901360cb47ed8335057e43342d786a10539026e0068001000a078404d40418082003400080b8807301040068001000a3e0401c409b813613e204ac5bd0129010602282fb00820034000867f017502562df8095178501060208045808a003204ac0950bca41f4216879b1c2e0c5421184610905010624a800d000202ec020836d001a000402d804f017a0034015863d057e0cb420940bd801a00040a380e2815f0cec35c400d817a00ec05788cd0606236c0eb85af001902be05e800b012202bc0084041812a19cc2f28040817b01ec0b34089810e022202fc0850069010670b842d0a360102006c00d00bd0276007809c816f0fe442640b596762bbc12e8acc8167002479a409f813e349a057c037001502ae17d8312814b0f3c00c8d0a814704e418940978a3e217a018c031041607a44c083030c3a0f34165408b825222b406b4073822a019e21f81a8809304f478840438022025c039804303923a7c2d340438c8a09d425b804908620ed417d80670116185c0e7822306620c2402185ad020606fa039c0730399010e0218f62810b0004037802880cb019467140498eee136402440818b8a19c203ec15d06460c9c0e7405b8002016a039c64702261fdc29f835d040d01263228317094900e601487e7194500d6000804e8013012401a8081000200e42e185c10b8a17dc03e8059010a028c0048c990a42045c26a849f0f7637143e48e0b00561a3c21b800100e6036c2da8ea50ba9028e040800100fa014a042c0810002170c03e802900120334648407d8b7201f40408039009200d42e08f53003a00ac0438521022204fa03ec5b90b8200e404080350092045c00e8173003200ac03e8b99178201740fd822c80fb170427c8039010200d40248117003a00ac04240498102170c024806100fa0024167407d8002002460e4049810200040248053819a00a2024c061028d00d604080610002170c01a8175183d00d6040803900a600d400e85c3009216e46a080cd01f62fe2024c0190ab900d602480810002170c01480351db6322a029c0810b86028c02940498b8601241ea8081000200a472185c30102000401c8ca115fe07fc0118061028a327408b85af16f601f480d82ef04560b2a024c0810002016c0b980a3009200a2051c5c307a9027e043866e810302042e28166813b33ac2dc8c7a811733b47cf81d0810b01e411640818b8a01ee00383128073171401c82ac80d3006469540658002322c0378d1480c733c45f889a116250176146834f01f2025405e846301b20a3401686bd0c423ee407940438a620e52020c58b083500f613f850b069e095c423401b80c2018a00cc0350032006c721803d023212342b4403d814a15a200dc019006a002401e806100ca16e47c484ab0082006c121804300de303c02e8c6e808301040528b5c80cb01bc08085b91f1212ac0328243013e010c6b54065813e2ea2020cb6d00ba2d7201ec4a3007a16e42de8bbb03ee008c3c78d8e807b16e42de800100c20f1c5a381f7007a0db43438568807b07dc011811f00c211a47a683e109a201041b681470486045c393892f1f061db439b803d038d00e60008370806b002401a8061023e000409540358012006401a80010052390c030800102de0014071812d000232cc01480390ace2c247d2864e806b002400c80350002390c014403580023d0c000816f1e920184000802908d20fbc02783c70a6e0004014846907de3d34268811701e204340118ac7084a2c1a00cc009000210d2004c009003201940008029006a16f42dc80611af6045c633406580c2000401485b9006a16fc17d811518d5017608b848c806b02942464019800215a40144009809a00d400c8e4300de018403289a1010201a4381805d0012045c0248ae90462313202ec9a1010201a4381806100020f1c042805d00460f0202ec5b900f609b42df805d0c7a3562042c9a1010901a603089a100560db4034808501161e3c0fb8766811716e40308c68810b01bc024406986da01ec0158061134200041e3806f022e09b42de804902be2d3c31e81f700d10206030833d1342018414b80d300020f1c0e5808500de0124040408580f61e3c13681f7018d020603d8b3f03ee0454034406580c20204032817500de1c0c2dc8d4100ae3552032c08500c20194045801b0b720df4636408b80c22da47da8b7280cb00ac042806f003a045c85d817d00ca090c0c786b11af101963588bae80bb01a40fb8b268033390c0008035009a074c029805d003201640e0800100c200ac7da8150803300040b78061124200645bd8c1f193a32ac26383370ebe1b643d884e2803300040b7802b00ca018400080a31f6a006202ec00100c203a402e40898a420442032c1110d6232da02ec0011846327c6568b7f0336331201ace37009a011402e8e4300de04143218061044200040d0830701da00d416e832d131a0d1c042895d1df60e0c806814f02ba1344274806501ea10dc15082fd03b20f841dc8081083e0464044843b0b7a37bc6a14089800200ac05784010145020603780610002065c2de808100563522032c10b00ca) (ReplayFast.packedGroup 6 0x2f408b8057000200cc76d83150052017c2c7801d0a4600040148f8912da12ac20f84b1012e009c3294009800600140048567009a0014005800d00021f9c01480f700760144001800d00c2015c291803b040600043f3802901ee177c0e982190036050c1008013002e018c57a808d08ce265c5784013802a004a00dc001005200742df81db004e1b3400ac119010e0432005c04d000a00340308057009a001400580f7009a003400287e7000200a400185ce80171f9c001800d0002018404980bd003a045432580030002018404980cb00be1a2c001802700fe1ca43da86f908ba3572002c003009a003401d8001008200ac0058029000a18f4030801b007202f400e80150ef2045402287b5004a008c37c8d5d00ce3602012c00317fa300c0338c048047000c0a54015801a000401480150ca60034000802900c202f400e80410056056c06e4015801a018405e801d0e020102002c04d00160104011800d000200a41c780250d9a00740068061000a0ffc00a4025838a0032011c04d001a00040058029008200ac01d85bf071e00bc00e80030882045406e867d0a4a363200ac003001a00ac00080950b9e0e2403b806a80270004366802880170104026800d0002002c0308043002600542ef80bb0d9a000c0068001002a177c05d80170056057c14a85ce802b00340308043000200540118cb50b76014a011c00d00c2010c3668015801a01840218023004a00bc0068017012200ac2928087022a01cc1d0826904760cb400a815e805f016c0064025800600340308043004600ac01d800101762484868834f051a0cb433c80158006021c004801502aa3c6440684370d59008e001800d00c200ec0008023010e009466f8c2f124200bc6624025801a00ec0284023801a00040908cb8802700340308043008200ec000863d007202ec05e8013007a00940118498804b011c0278041001a02f4048803b009609f411b82510049012e0258128809f0e940574023807a011c00680010c7a00e405d8061008602f4009802300aa1ae419d804e80ab09442e3404f801a18f401e80470076103c045404781220d043cf4023801a01840218091047208dc1a0826904fa06ec01180d70e0e0c7c3ba819f0f8212ac79b8046807b0034000863d007202ec0308043017a004c048803b007a106484982cb05ae0d04117812900aa171c012c001005602ec00b8025022a019c32a4025804a02ea01ec00d00c218f401c80bd0086000405d81f7002e0454009802b05de406c04385bd0079011e0018e43174d00f67218baa80270034000863d007202ec0fb80cb0076004c31e802b00f2045402380db030a406c3b6880b0ea216f4177909305960b3419681c7024e103471d8249049615b40d887f5157d00e600180b28017002c76d804c8017013400680610082002c01c8065009a010c0058003001a0104015803b000200f4076832d010e016438e875d11a202ec2dc80b5009d01660018119018d00f602e800c80730194026800d000200e40218059001a000401e8105028100f60068001007a02ec001802b0b7a1ac459e4065809a003476d8e4300c500e601c804c80c7000403083c680af047c0024053801a0004658404d823a1522024c021009101060208003013a001c0984049822e005481840418032010400080ee80830f54006800100a5006e001800d00c2001400480d48017006c00580358006003c0b3401b801601ec00d802d000e069a00dc041005a006c005807a8037000c005800f19d6000c0208dd1006a002c00783cf001a13cc00d81190a42012426a80ff1722109467d40498006003c680404180162c4c00d8035164e01040568b4880832d343ff8b2e8037000c005803500362c4459d8003001e001c001817a805b000c018800e8037000c016800d0036012401880408093000c00d802d001a003c020ccf9079e0b9c672401b9ba2006c0038003017d006e001800d001e02841e78ce5171e10ac02b80a31865002e001803500020064020801b1632323c68b8dd100de01a45cb800b0a4a027a00dc041006a000c024803b00023b6c581801b167e00242ef85bf1dc62d0200dc00300c22bb40008b0300362d140e580731649012600180911b9e2cb2020c0350082012402680911b9e017600080598d3a2c02026c041009a13542908db311521eec20f8dc51c463eca026c035008201240488dcf00020f0457f4049803200040248dd10c462bf2024c0190002074c068804d0d3e01bc03280491919013600c80d103a601340528d23172a00ac188404d8032034400080ef009300ac04440418032074c01a80411ba2373c03a80910092348401580d10232148409d4041800211e45864035806a3b3c1fd80410b720162024ccef0032344a021c00300910106000807a806b010476780030086268458d805d0069012602e800480870034673404187f6032c00c8ecf00c500ee0d780848017002c001811d001d002e0d98c3102720d5a001c04d0102029c0d6804d0156000c1f1800b008201b401d80428007013403682fb009a02ac04d800302ee02a41f9807109a20122055c04d05f6122c32480371302181c0188275036e430c16c809911aa3bec103404d809a02aa04dc2fb030e0d4a03ec50300f9000e020800281330a04147812880db15ec71b80b080b716fc2dc806118d5)) (q (ReplayFast.packedGroup 3 0x370419c83eb04120264075833f002a0ba41d784e700110056001801300820c0c6e0800f006e004407384af04121b3c3fd40138006003c0188003002a0eec181800f006e002c4c081590026023c0068958802b0c0c01b8003001e0b7c0d5401380060c0c00781ab130207340f681e902d20e04165400d8662430c1db400b8006166c2cc80b6801309ac099400584420006002804d001600243f3800d00c202f408b8057000200a402f801d00260c5400f8015021a020c2b44015801a00047a980288027004c0068061017a015c0008029003a045c2c780150b721ac45ff8b2f09ba359200ac001055200a2009c00d00c2) (ReplayFast.packedGroup 2 0x6000400c803480070004001801900f5000e001800f000e00b400180010012001400783f3036a02fc0de80210092045c0068041001605f40bb84ed00fa030a006c00300120014181800f007e12bc6e08209001a1a22004c00305ca003a002c003000a0c0c0078037105e00440098041095e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27529 : (runProg 6 (evenMask 217) (s27529,get4 s27529 0) p27529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 60] [63] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h13 h50 h66 h75 h77 h89 h98 h116 h118
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z6046,Z1005,Z1005⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7152 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨(R u1 Z206 1),Z4820,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1180,(R Z6470 u116 116),Z1180,Z1180⟩,⟨(R u112 Z2058 112),(R Z7495 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3043⟩,⟨⟨Z378,Z5106,Z378,Z378⟩,⟨(R u89 Z1399 89),Z6798,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2274 112),(R Z7621 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3260⟩,⟨⟨(R u13 Z644 13),Z5305,(R u13 Z644 13),(R u13 Z644 13)⟩,⟨(R u96 Z1600 96),(R Z6953 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R Z7822 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z6115,Z1042,Z1042⟩,⟨Z1928,Z7207,Z1928,Z1928⟩,Z2837⟩,⟨⟨Z262,Z4905,Z262,Z262⟩,⟨(R u32 Z1209 32),(R Z6610 u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z7533 u116 116),Z2110,Z2110⟩,Z3108⟩,⟨⟨Z472,Z5147,Z472,Z472⟩,⟨(R u96 Z1450 96),Z6826,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u13 Z2313 13),Z7665,(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3323⟩,⟨⟨(R u13 Z740 13),Z5459,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1646 96),(R Z7004 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R Z7842 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z4760,Z141,Z141⟩,⟨Z1100,Z6198,Z1100,Z1100⟩,⟨Z1990,Z7235,Z1990,Z1990⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z294 u66 66),Z5050,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1293 89),Z6698,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u98 Z2176 98),Z7549,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3153⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5208,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 Z1503 89),Z6866,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2347 u77 77),(R Z7770 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3384⟩,⟨⟨(R u50 Z896 50),Z5712,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7025 u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 Z2612 113),Z3704⟩⟩,⟨⟨⟨Z175,Z4786,Z175,Z175⟩,⟨(R Z1144 u118 118),Z6395,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2018,Z7275,Z2018,Z2018⟩,(R Z2994 u114 114)⟩,⟨⟨Z329,Z5072,Z329,Z329⟩,⟨(R u89 Z1342 89),Z6745,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2229,Z7566,Z2229,Z2229⟩,Z3211⟩,⟨⟨(R u13 Z620 13),Z5261,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1548 96),Z6898,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),Z7799,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3447⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5958,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1818,Z7088,Z1818,Z1818⟩,(R u113 Z2724 113),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3870,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1017,Z6066,Z1017,Z1017⟩,⟨Z1901,(R Z7159 u116 116),Z1901,Z1901⟩,Z2822⟩,⟨⟨(R u1 Z213 1),Z4854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1187,Z6486,Z1187,Z1187⟩,⟨(R u112 Z2067 112),Z7500,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3049⟩,⟨⟨Z383,Z5111,Z383,Z383⟩,⟨(R u75 Z1403 75),Z6802,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2281 112),(R Z7626 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u13 Z678 13),Z5332,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1604 96),Z6957,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),Z7828,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z6138,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1954,Z7211,Z1954,Z1954⟩,Z2864⟩,⟨⟨Z268,Z4916,Z268,Z268⟩,⟨(R u96 Z1229 96),Z6646,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7537,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z484,Z5167,Z484,Z484⟩,⟨(R u96 Z1457 96),(R Z6851 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,Z7670,Z2326,Z2326⟩,Z3327⟩,⟨⟨(R Z774 u77 77),Z5536,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1652 96),(R Z7010 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),(R Z7847 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3651⟩⟩,⟨⟨⟨Z151,Z4768,Z151,Z151⟩,⟨Z1107,Z6218,Z1107,Z1107⟩,⟨Z1998,(R Z7259 u116 116),Z1998,Z1998⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R Z299 u66 66),Z5060,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6723,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u98 Z2180 98),(R Z7553 u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3157⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5225,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1520 32),(R Z6870 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R Z7777 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3395⟩,⟨⟨Z920,Z5738,Z920,Z920⟩,⟨(R (R Z1791 u33 33) u51 51),Z7031,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2616 113),Z3738⟩⟩,⟨⟨⟨Z187,Z4792,Z187,Z187⟩,⟨Z1148,Z6414,Z1148,Z1148⟩,⟨Z2022,(R Z7279 u116 116),Z2022,Z2022⟩,Z3005⟩,⟨⟨Z341,Z5083,Z341,Z341⟩,⟨Z1350,Z6755,Z1350,Z1350⟩,⟨(R u75 Z2234 75),Z7575,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3226⟩,⟨⟨(R u13 Z625 13),Z5265,(R u13 Z625 13),(R u13 Z625 13)⟩,⟨(R u96 Z1558 96),Z6909,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R Z7806 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3465⟩,⟨⟨Z979,Z5982,Z979,Z979⟩,⟨(R Z1844 u34 34),Z7092,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u50 Z2745 50),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3875,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1027,(R Z6078 u116 116),Z1027,Z1027⟩,⟨Z1912,(R Z7164 u118 118),Z1912,Z1912⟩,Z2829⟩,⟨⟨(R u65 Z232 65),Z4865,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z6586,Z1192,Z1192⟩,⟨(R u112 Z2074 112),(R Z7506 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3054⟩,⟨⟨Z404,Z5138,Z404,Z404⟩,⟨(R u32 Z1426 32),Z6811,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,Z7657,Z2295,Z2295⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z715,Z5378,Z715,Z715⟩,⟨(R u96 Z1608 96),(R Z6965 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),(R (R Z7834 u116 116) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4750,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,Z6154,Z1083,Z1083⟩,⟨(R u98 Z1963 98),Z7215,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R Z2888 u116 116) u118 118)⟩,⟨⟨Z275,Z4929,Z275,Z275⟩,⟨(R u96 Z1238 96),(R Z6662 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2159,(R Z7541 u118 118),Z2159,Z2159⟩,Z3135⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5185,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u13 Z1476 13),(R Z6858 u118 118),(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2333,(R Z7675 u116 116),Z2333,Z2333⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5543,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1749 98),(R Z7016 u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2515 113),Z3666⟩⟩,⟨⟨⟨Z157,Z4774,Z157,Z157⟩,⟨Z1124,Z6366,Z1124,Z1124⟩,⟨Z2006,(R Z7266 u116 116),Z2006,Z2006⟩,(R u50 Z2963 50)⟩,⟨⟨Z309,Z5064,Z309,Z309⟩,⟨Z1333,Z6728,Z1333,Z1333⟩,⟨Z2189,(R Z7557 u118 118),Z2189,Z2189⟩,Z3175⟩,⟨⟨(R Z588 u11 11),Z5239,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1530 32),(R Z6875 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),(R Z7784 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3417⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5746,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1799,Z7039,Z1799,Z1799⟩,(R u50 Z2642 50),Z3760⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4799,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1161,(R Z6430 u118 118),Z1161,Z1161⟩,⟨Z2027,(R Z7284 u118 118),Z2027,Z2027⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z348,Z5094,Z348,Z348⟩,⟨(R Z1385 u11 11),(R Z6759 u118 118),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2249 48),(R Z7606 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3236⟩,⟨⟨(R u13 Z631 13),Z5274,(R u13 Z631 13),(R u13 Z631 13)⟩,⟨(R u32 Z1574 32),Z6913,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),Z7812,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3500⟩,⟨⟨(R Z986 u81 81),(R Z6006 u116 116),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1851,(R Z7101 u116 116),Z1851,Z1851⟩,Z2749,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u116 116),Z6098,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1920 u97 97),Z7170,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2833⟩,⟨⟨Z247,Z4878,Z247,Z247⟩,⟨Z1197,Z6602,Z1197,Z1197⟩,⟨(R Z2105 u33 33),Z7510,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3101⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z5143,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u96 Z1440 96),Z6822,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u13 Z2308 13),(R Z7661 u116 116),(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3319⟩,⟨⟨(R Z721 u77 77),Z5411,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6976 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7838 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4754,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1093 u81 81),Z6178,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1980,Z7230,Z1980,Z1980⟩,(R u113 Z2924 113)⟩,⟨⟨Z283,Z4947,Z283,Z283⟩,⟨(R u96 Z1245 96),(R Z6680 u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2168,Z7545,Z2168,Z2168⟩,Z3145⟩,⟨⟨(R u75 Z546 75),Z5198,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R Z1488 u25 25),Z6862,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R Z2343 u77 77),(R Z7679 u118 118),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3372⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5562,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7021,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u50 (R u49 Z2526 49) 50),Z3684⟩⟩,⟨⟨⟨Z161,Z4779,Z161,Z161⟩,⟨Z1133,(R Z6380 u116 116),Z1133,Z1133⟩,⟨Z2014,Z7271,Z2014,Z2014⟩,Z2985⟩,⟨⟨Z321,Z5068,Z321,Z321⟩,⟨(R u89 Z1338 89),Z6734,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u75 Z2219 75),Z7562,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3190⟩,⟨⟨(R u75 Z595 75),Z5253,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1534 32),Z6889,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),Z7791,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3439⟩,⟨⟨(R Z957 u17 17),Z5887,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1813 u97 97),Z7082,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2648,Z3764⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4816,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1173,Z6446,Z1173,Z1173⟩,⟨(R u48 Z2035 48),Z7489,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3034⟩,⟨⟨Z352,Z5099,Z352,Z352⟩,⟨(R u75 Z1394 75),Z6763,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2260 48),Z7616,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3251⟩,⟨⟨(R u13 Z638 13),Z5293,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u32 Z1579 32),Z6947,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z7817,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩,⟨⟨Z993,Z6022,Z993,Z993⟩,⟨(R Z1869 u116 116),(R Z7139 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2795,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1014,Z6048,Z1014,Z1014⟩,⟨(R (R Z1896 u33 33) u53 53),Z7154,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨(R u1 Z207 1),Z4821,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1181,(R Z6474 u118 118),Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z7496 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3044⟩,⟨⟨Z379,Z5107,Z379,Z379⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6799,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2275 112),(R Z7622 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3261⟩,⟨⟨Z671,Z5306,Z671,Z671⟩,⟨(R u96 Z1601 96),(R Z6954 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R Z7824 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1044,Z6118,Z1044,Z1044⟩,⟨Z1933,Z7208,Z1933,Z1933⟩,Z2838⟩,⟨⟨Z263,Z4906,Z263,Z263⟩,⟨(R u32 Z1212 32),Z6614,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7534 u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3109⟩,⟨⟨Z475,Z5152,Z475,Z475⟩,⟨(R u96 Z1451 96),Z6827,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u13 Z2314 13),Z7666,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3324⟩,⟨⟨(R Z749 u11 11),Z5463,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1648 96),Z7005,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R Z7843 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩⟩,⟨⟨⟨Z146,Z4762,Z146,Z146⟩,⟨Z1101,Z6202,Z1101,Z1101⟩,⟨Z1991,Z7236,Z1991,Z1991⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨(R Z295 u66 66),Z5057,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6702,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u98 Z2177 98),Z7550,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3154⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5211,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1505 89),Z6867,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2349 48),(R Z7771 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3385⟩,⟨⟨(R u50 Z899 50),Z5720,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1787 u33 33),(R Z7028 u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2613 113),Z3706⟩⟩,⟨⟨⟨Z177,Z4788,Z177,Z177⟩,⟨(R Z1145 u118 118),Z6398,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2019,Z7276,Z2019,Z2019⟩,(R Z2996 u114 114)⟩,⟨⟨Z333,Z5073,Z333,Z333⟩,⟨(R u89 Z1343 89),Z6750,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u75 Z2230 75),Z7569,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3222⟩,⟨⟨(R u13 Z621 13),Z5262,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1549 96),Z6900,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R (R Z7803 u116 116) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3449⟩,⟨⟨Z967,Z5962,Z967,Z967⟩,⟨Z1825,(R Z7089 u116 116),Z1825,Z1825⟩,(R u113 Z2725 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3871,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,Z6070,Z1018,Z1018⟩,⟨Z1905,(R Z7160 u116 116),Z1905,Z1905⟩,Z2823⟩,⟨⟨(R u65 Z221 65),Z4856,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,Z6570,Z1188,Z1188⟩,⟨(R u112 Z2070 112),Z7503,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3050⟩,⟨⟨Z386,Z5116,Z386,Z386⟩,⟨(R u75 Z1406 75),Z6803,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2285 112),Z7652,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u13 Z679 13),Z5338,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1605 96),Z6958,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),Z7829,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4740,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z6142,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1955 98),Z7212,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2865⟩,⟨⟨Z269,Z4921,Z269,Z269⟩,⟨(R u96 Z1232 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z7538,Z2136,Z2136⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z501,Z5173,Z501,Z501⟩,⟨(R u96 Z1458 96),Z6853,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,Z7672,Z2327,Z2327⟩,Z3328⟩,⟨⟨Z777,Z5537,Z777,Z777⟩,⟨(R u96 Z1653 96),(R Z7011 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),Z7849,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3652⟩⟩,⟨⟨⟨Z152,Z4769,Z152,Z152⟩,⟨Z1112,Z6230,Z1112,Z1112⟩,⟨Z2001,(R Z7260 u118 118),Z2001,Z2001⟩,Z2946⟩,⟨⟨Z300,Z5061,Z300,Z300⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6724,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2181,(R Z7554 u116 116),Z2181,Z2181⟩,Z3158⟩,⟨⟨Z565,Z5229,Z565,Z565⟩,⟨(R u32 Z1521 32),(R Z6871 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2359 48),Z7781,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3397⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5743,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1796,Z7032,Z1796,Z1796⟩,(R u113 Z2617 113),Z3756⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4794,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1151,Z6418,Z1151,Z1151⟩,⟨Z2024,(R Z7280 u116 116),Z2024,Z2024⟩,Z3006⟩,⟨⟨Z342,Z5088,Z342,Z342⟩,⟨Z1353,Z6756,Z1353,Z1353⟩,⟨(R u75 Z2235 75),(R Z7599 u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3233⟩,⟨⟨(R u13 Z627 13),Z5266,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u96 Z1559 96),Z6910,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R Z7807 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3488⟩,⟨⟨Z980,Z5994,Z980,Z980⟩,⟨(R u98 Z1845 98),Z7093,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u50 Z2746 50),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,(R Z6082 u118 118),Z1029,Z1029⟩,⟨Z1917,(R Z7165 u118 118),Z1917,Z1917⟩,Z2830⟩,⟨⟨(R u65 Z233 65),Z4868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z6590,Z1193,Z1193⟩,⟨(R u112 Z2076 112),(R Z7507 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3075⟩,⟨⟨Z405,Z5140,Z405,Z405⟩,⟨(R u32 Z1430 32),(R Z6812 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u13 Z2302 13),Z7658,(R u13 Z2302 13),(R u13 Z2302 13)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z718 u77 77),Z5381,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1628 32),Z6973,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),(R (R Z7835 u116 116) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4751,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1089 u81 81),Z6158,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u98 Z1968 98),Z7220,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z2890 u118 118)⟩,⟨⟨Z277,Z4932,Z277,Z277⟩,⟨(R u96 Z1241 96),(R Z6664 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2162 u34 34),Z7542,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3140⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5186,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u13 Z1480 13),Z6859,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨Z2335,(R Z7676 u116 116),Z2335,Z2335⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5546,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7017 u118 118),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3668⟩⟩,⟨⟨⟨Z158,Z4775,Z158,Z158⟩,⟨Z1126,Z6370,Z1126,Z1126⟩,⟨Z2007,(R Z7267 u118 118),Z2007,Z2007⟩,Z2978⟩,⟨⟨Z310,Z5065,Z310,Z310⟩,⟨(R u89 Z1335 89),Z6729,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2191,(R Z7558 u118 118),Z2191,Z2191⟩,Z3181⟩,⟨⟨(R Z590 u11 11),Z5242,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1531 32),Z6880,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R Z7785 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3434⟩,⟨⟨Z936,Z5764,Z936,Z936⟩,⟨Z1800,(R Z7047 u116 116),Z1800,Z1800⟩,Z2645,Z3761⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4805,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1164,Z6434,Z1164,Z1164⟩,⟨Z2028,(R Z7286 u118 118),Z2028,Z2028⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z349,Z5096,Z349,Z349⟩,⟨(R u89 Z1388 89),Z6760,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2253 48),(R Z7607 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3248⟩,⟨⟨(R u13 Z633 13),Z5277,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1575 32),Z6915,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z7813,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3501⟩,⟨⟨(R Z988 u81 81),(R Z6010 u118 118),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,(R Z7102 u118 118),Z1853,Z1853⟩,(R u50 Z2752 50),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u116 116),Z6102,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1922 u97 97),Z7202,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2834⟩,⟨⟨Z258,Z4889,Z258,Z258⟩,⟨Z1198,(R Z6605 u116 116),Z1198,Z1198⟩,⟨(R (R Z2107 u33 33) u57 57),Z7511,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R Z3103 u116 116)⟩,⟨⟨Z459,Z5144,Z459,Z459⟩,⟨(R u96 Z1444 96),(R Z6823 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u13 Z2310 13),(R Z7662 u118 118),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3320⟩,⟨⟨Z724,Z5422,Z724,Z724⟩,⟨(R u96 Z1643 96),(R Z6977 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7839 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4755,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1094 u81 81),Z6182,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1984,(R Z7232 u116 116),Z1984,Z1984⟩,(R u113 Z2927 113)⟩,⟨⟨Z288,Z4960,Z288,Z288⟩,⟨(R u96 Z1247 96),(R Z6682 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2170 98),(R Z7546 u116 116),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3146⟩,⟨⟨(R u75 Z548 75),Z5200,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1497 89),(R Z6863 u116 116),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2344 u77 77),Z7682,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5564,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,(R (R Z7022 u116 116) u118 118),Z1765,Z1765⟩,(R u50 (R u49 Z2527 49) 50),Z3699⟩⟩,⟨⟨⟨Z164,Z4783,Z164,Z164⟩,⟨Z1138,(R Z6384 u118 118),Z1138,Z1138⟩,⟨Z2015,(R Z7272 u116 116),Z2015,Z2015⟩,Z2988⟩,⟨⟨Z323,Z5069,Z323,Z323⟩,⟨(R u89 Z1339 89),Z6739,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u75 Z2224 75),Z7563,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u75 Z600 75),Z5258,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1535 32),Z6893,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),Z7795,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3441⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5903,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1814 u97 97),Z7083,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2718 113),Z3820⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1175,Z6458,Z1175,Z1175⟩,⟨(R u48 Z2039 48),Z7492,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3035⟩,⟨⟨Z353,Z5100,Z353,Z353⟩,⟨Z1395,Z6793,Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R (R Z7618 u116 116) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3252⟩,⟨⟨(R u13 Z639 13),Z5298,(R u13 Z639 13),(R u13 Z639 13)⟩,⟨(R u32 Z1580 32),Z6950,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R (R Z7818 u116 116) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩,⟨⟨Z995,Z6026,Z995,Z995⟩,⟨Z1871,Z7142,Z1871,Z1871⟩,Z2796,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1015,Z6050,Z1015,Z1015⟩,⟨(R (R Z1897 u33 33) u53 53),Z7157,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2818⟩,⟨⟨(R u13 (R u1 Z211 1) 13),Z4839,(R u13 (R u1 Z211 1) 13),(R u13 (R u1 Z211 1) 13)⟩,⟨Z1185,Z6478,Z1185,Z1185⟩,⟨(R u112 Z2064 112),Z7498,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3047⟩,⟨⟨Z380,Z5109,Z380,Z380⟩,⟨(R u89 Z1401 89),(R Z6800 u116 116),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2279 112),(R Z7623 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3262⟩,⟨⟨(R u13 Z676 13),Z5322,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1602 96),Z6955,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R Z7826 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4734,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1063 u17 17),Z6122,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1934,(R Z7209 u116 116),Z1934,Z1934⟩,Z2839⟩,⟨⟨Z265,Z4910,Z265,Z265⟩,⟨(R u32 Z1218 32),(R Z6630 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7535,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3115⟩,⟨⟨Z477,Z5154,Z477,Z477⟩,⟨(R u96 Z1452 96),Z6849,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u13 Z2315 13),(R Z7667 u116 116),(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3325⟩,⟨⟨(R u75 Z767 75),Z5522,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1649 96),Z7006,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R Z7844 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3647⟩⟩,⟨⟨⟨Z148,Z4763,Z148,Z148⟩,⟨Z1102,Z6206,Z1102,Z1102⟩,⟨Z1993,Z7257,Z1993,Z1993⟩,(R u113 Z2936 113)⟩,⟨⟨(R Z296 u66 66),Z5058,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6714,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2178,Z7551,Z2178,Z2178⟩,Z3155⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5217,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1510 89),Z6868,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2350 48),Z7775,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3388⟩,⟨⟨(R u50 Z902 50),Z5727,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7029 u118 118),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 Z2614 113),Z3708⟩⟩,⟨⟨⟨Z185,Z4789,Z185,Z185⟩,⟨(R Z1146 u118 118),Z6402,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2020,Z7277,Z2020,Z2020⟩,(R Z2997 u114 114)⟩,⟨⟨Z334,Z5077,Z334,Z334⟩,⟨Z1347,Z6751,Z1347,Z1347⟩,⟨(R u75 Z2231 75),Z7571,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3224⟩,⟨⟨(R u13 Z622 13),Z5263,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1556 96),Z6903,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),(R Z7804 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z969,Z5974,Z969,Z969⟩,⟨Z1827,(R Z7090 u118 118),Z1827,Z1827⟩,(R u113 Z2726 113),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3872,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1021,Z6074,Z1021,Z1021⟩,⟨Z1906,(R Z7161 u116 116),Z1906,Z1906⟩,Z2827⟩,⟨⟨(R u65 Z226 65),Z4858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,Z6574,Z1190,Z1190⟩,⟨(R u112 Z2071 112),Z7504,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3051⟩,⟨⟨Z401,Z5122,Z401,Z401⟩,⟨(R u32 Z1419 32),Z6804,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),(R Z7654 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z697,Z5368,Z697,Z697⟩,⟨(R u96 Z1606 96),Z6959,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),Z7831,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4743,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R Z6146 u116 116),Z1076,Z1076⟩,⟨(R u98 Z1957 98),Z7213,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2866⟩,⟨⟨Z270,Z4923,Z270,Z270⟩,⟨(R u96 Z1235 96),(R Z6658 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2140,Z7539,Z2140,Z2140⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5183,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1466,Z6856,Z1466,Z1466⟩,⟨Z2329,(R (R Z7673 u116 116) u118 118),Z2329,Z2329⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5540,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z7012,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2511 113),Z7852,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3663⟩⟩,⟨⟨⟨Z154,Z4770,Z154,Z154⟩,⟨Z1114,Z6350,Z1114,Z1114⟩,⟨Z2002,Z7261,Z2002,Z2002⟩,Z2958⟩,⟨⟨Z306,Z5062,Z306,Z306⟩,⟨Z1307,(R Z6725 u116 116),Z1307,Z1307⟩,⟨(R u98 Z2182 98),(R Z7555 u116 116),(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3163⟩,⟨⟨Z579,Z5230,Z579,Z579⟩,⟨(R u32 Z1522 32),(R Z6872 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),(R (R Z7782 u116 116) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3399⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5744,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1797,Z7033,Z1797,Z1797⟩,(R Z2626 u116 116),Z3758⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4796,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1154,Z6422,Z1154,Z1154⟩,⟨Z2025,(R Z7281 u116 116),Z2025,Z2025⟩,Z3009⟩,⟨⟨Z345,Z5090,Z345,Z345⟩,⟨Z1359,Z6757,Z1359,Z1359⟩,⟨Z2236,(R Z7600 u118 118),Z2236,Z2236⟩,Z3234⟩,⟨⟨(R u13 Z628 13),Z5267,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1560 96),(R Z6911 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R Z7808 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3495⟩,⟨⟨(R Z983 u81 81),Z5998,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1846 98),Z7094,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u50 Z2747 50),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1036,Z6086,Z1036,Z1036⟩,⟨(R Z1918 u97 97),Z7167,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2831⟩,⟨⟨(R u65 Z239 65),Z4870,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1195,Z6594,Z1195,Z1195⟩,⟨Z2083,Z7508,Z2083,Z2083⟩,Z3077⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z5141,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u32 Z1431 32),(R Z6813 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2304 13),Z7659,(R u13 Z2304 13),(R u13 Z2304 13)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z719 u77 77),Z5395,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1629 32),Z6974,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R (R Z7836 u116 116) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4752,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1090 u81 81),Z6162,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1974 u118 118),(R Z7221 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z2892 u116 116) u118 118)⟩,⟨⟨Z281,Z4938,Z281,Z281⟩,⟨(R u96 Z1242 96),(R Z6666 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2164 98),Z7543,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3141⟩,⟨⟨(R Z511 u66 66),Z5193,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u13 Z1482 13),Z6860,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2338,(R Z7677 u116 116),Z2338,Z2338⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5548,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7018,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u50 (R u49 Z2523 49) 50),Z3670⟩⟩,⟨⟨⟨Z159,Z4776,Z159,Z159⟩,⟨Z1127,Z6374,Z1127,Z1127⟩,⟨Z2009,Z7268,Z2009,Z2009⟩,Z2979⟩,⟨⟨Z317,Z5066,Z317,Z317⟩,⟨(R u89 Z1336 89),Z6730,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2203,(R Z7559 u118 118),Z2203,Z2203⟩,Z3182⟩,⟨⟨Z591,Z5247,Z591,Z591⟩,⟨(R u32 Z1532 32),Z6884,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z7786 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3436⟩,⟨⟨Z941,Z5767,Z941,Z941⟩,⟨Z1801,(R Z7048 u118 118),Z1801,Z1801⟩,Z2646,Z3762⟩⟩,⟨⟨⟨Z194,Z4807,Z194,Z194⟩,⟨Z1165,Z6438,Z1165,Z1165⟩,⟨Z2029,Z7288,Z2029,Z2029⟩,Z3031⟩,⟨⟨Z350,Z5097,Z350,Z350⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6761,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u48 Z2254 48),(R Z7612 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3249⟩,⟨⟨(R u13 Z634 13),Z5280,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1576 32),Z6916,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),Z7815,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3505⟩,⟨⟨Z989,Z6014,Z989,Z989⟩,⟨(R u98 Z1857 98),(R Z7112 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u50 Z2753 50),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u116 116),Z6113,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1923 u97 97),Z7203,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2835⟩,⟨⟨Z259,Z4897,Z259,Z259⟩,⟨Z1199,(R Z6606 u116 116),Z1199,Z1199⟩,⟨(R (R Z2108 u33 33) u57 57),Z7531,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R Z3104 u116 116)⟩,⟨⟨Z470,Z5145,Z470,Z470⟩,⟨(R u96 Z1445 96),(R Z6824 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u13 Z2311 13),Z7663,(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3321⟩,⟨⟨(R u13 Z738 13),Z5425,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1644 96),Z6979,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R Z7840 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4757,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1095,Z6184,Z1095,Z1095⟩,⟨Z1988,(R Z7233 u118 118),Z1988,Z1988⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z289,Z4971,Z289,Z289⟩,⟨(R u89 Z1281 89),(R Z6686 u118 118),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u98 Z2171 98),(R Z7547 u118 118),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3147⟩,⟨⟨(R u75 Z557 75),Z5203,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1499 89),(R Z6864 u118 118),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2345 u77 77),Z7685,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3378⟩,⟨⟨Z883,Z5603,Z883,Z883⟩,⟨Z1770,(R Z7023 u116 116),Z1770,Z1770⟩,(R u50 (R u49 Z2529 49) 50),Z3701⟩⟩,⟨⟨⟨Z165,Z4784,Z165,Z165⟩,⟨Z1142,Z6386,Z1142,Z1142⟩,⟨Z2016,(R Z7273 u118 118),Z2016,Z2016⟩,Z2991⟩,⟨⟨Z326,Z5070,Z326,Z326⟩,⟨(R u89 Z1340 89),Z6741,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2226,Z7564,Z2226,Z2226⟩,(R Z3208 u118 118)⟩,⟨⟨Z617,Z5259,Z617,Z617⟩,⟨(R u96 Z1546 96),(R Z6895 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),(R Z7797 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3445⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5951,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1815 u97 97),Z7086,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2719 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4818,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1177,Z6462,Z1177,Z1177⟩,⟨(R u48 Z2048 48),Z7493,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3037⟩,⟨⟨Z354,Z5101,Z354,Z354⟩,⟨(R u89 Z1397 89),Z6794,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2269 112),(R Z7619 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3258⟩,⟨⟨(R u13 Z640 13),Z5303,(R u13 Z640 13),(R u13 Z640 13)⟩,⟨(R u32 Z1582 32),Z6951,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),(R Z7819 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3519⟩,⟨⟨Z997,Z6030,Z997,Z997⟩,⟨Z1873,Z7145,Z1873,Z1873⟩,Z2807,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3869,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1016,Z6054,Z1016,Z1016⟩,⟨Z1899,(R (R Z7158 u116 116) u118 118),Z1899,Z1899⟩,Z2821⟩,⟨⟨(R u13 (R u1 Z212 1) 13),Z4853,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1186,Z6482,Z1186,Z1186⟩,⟨(R u112 Z2065 112),Z7499,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3048⟩,⟨⟨Z382,Z5110,Z382,Z382⟩,⟨(R u89 (R u75 Z1402 75) 89),(R Z6801 u118 118),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u112 Z2280 112),(R Z7624 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u13 Z677 13),Z5330,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1603 96),Z6956,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z7827,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z6134,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u98 Z1951 98),(R Z7210 u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2841⟩,⟨⟨Z267,Z4911,Z267,Z267⟩,⟨(R u32 Z1221 32),Z6642,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7536,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3121⟩,⟨⟨Z480,Z5160,Z480,Z480⟩,⟨(R u96 Z1456 96),(R Z6850 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2316,(R Z7668 u118 118),Z2316,Z2316⟩,Z3326⟩,⟨⟨(R u75 Z768 75),Z5524,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1650 96),Z7009,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),(R Z7846 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3649⟩⟩,⟨⟨⟨Z150,Z4767,Z150,Z150⟩,⟨Z1105,(R Z6210 u116 116),Z1105,Z1105⟩,⟨Z1996,Z7258,Z1996,Z1996⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨(R Z298 u66 66),Z5059,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6717,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u98 Z2179 98),(R (R Z7552 u116 116) u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3156⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5223,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R Z1516 u77 77),(R (R Z6869 u116 116) u118 118),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2351 48),(R Z7776 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3394⟩,⟨⟨(R Z904 u17 17),Z5733,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7030 u118 118),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2615 113),Z3733⟩⟩,⟨⟨⟨Z186,Z4791,Z186,Z186⟩,⟨(R Z1147 u118 118),Z6404,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2021,(R (R Z7278 u116 116) u118 118),Z2021,Z2021⟩,Z2999⟩,⟨⟨Z340,Z5078,Z340,Z340⟩,⟨Z1348,Z6752,Z1348,Z1348⟩,⟨(R u75 Z2233 75),(R Z7572 u116 116),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3225⟩,⟨⟨(R u13 Z624 13),Z5264,(R u13 Z624 13),(R u13 Z624 13)⟩,⟨(R u96 Z1557 96),Z6908,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R Z7805 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨Z971,Z5978,Z971,Z971⟩,⟨Z1828,Z7091,Z1828,Z1828⟩,(R Z2731 u118 118),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z6076,Z1023,Z1023⟩,⟨Z1911,(R Z7162 u116 116),Z1911,Z1911⟩,Z2828⟩,⟨⟨(R u65 Z227 65),Z4860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,(R Z6578 u116 116),Z1191,Z1191⟩,⟨(R u112 Z2073 112),Z7505,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3052⟩,⟨⟨Z403,Z5127,Z403,Z403⟩,⟨(R u32 Z1425 32),Z6805,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R Z7655 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z714,Z5374,Z714,Z714⟩,⟨(R u96 Z1607 96),Z6964,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),(R (R Z7833 u116 116) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3613⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4746,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1077,(R Z6150 u118 118),Z1077,Z1077⟩,⟨Z1959,Z7214,Z1959,Z1959⟩,(R (R Z2887 u116 116) u118 118)⟩,⟨⟨Z272,Z4926,Z272,Z272⟩,⟨(R u96 Z1236 96),(R Z6660 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,(R Z7540 u116 116),Z2146,Z2146⟩,Z3133⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5184,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u13 Z1474 13),(R Z6857 u116 116),(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨Z2332,(R Z7674 u116 116),Z2332,Z2332⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5541,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z7014,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2512 113),Z3665⟩⟩,⟨⟨⟨Z156,Z4773,Z156,Z156⟩,⟨Z1122,Z6354,Z1122,Z1122⟩,⟨Z2004,Z7264,Z2004,Z2004⟩,Z2959⟩,⟨⟨Z308,Z5063,Z308,Z308⟩,⟨Z1327,Z6727,Z1327,Z1327⟩,⟨Z2185,(R Z7556 u116 116),Z2185,Z2185⟩,Z3165⟩,⟨⟨Z580,Z5236,Z580,Z580⟩,⟨(R u32 Z1523 32),(R Z6874 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R Z7783 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3412⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5745,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1798,Z7035,Z1798,Z1798⟩,(R u50 Z2639 50),Z3759⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4797,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1160,(R Z6426 u116 116),Z1160,Z1160⟩,⟨Z2026,(R Z7282 u116 116),Z2026,Z2026⟩,Z3018⟩,⟨⟨Z347,Z5091,Z347,Z347⟩,⟨Z1360,(R Z6758 u116 116),Z1360,Z1360⟩,⟨(R u48 Z2243 48),Z7603,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3235⟩,⟨⟨(R u13 Z630 13),Z5269,(R u13 Z630 13),(R u13 Z630 13)⟩,⟨(R u32 Z1573 32),(R Z6912 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R Z7809 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3498⟩,⟨⟨(R Z985 u81 81),Z6002,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1848 98),Z7099,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2748,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u116 116),Z6094,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1919 u97 97),Z7169,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2832⟩,⟨⟨(R Z244 u77 77),Z4877,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1196,Z6598,Z1196,Z1196⟩,⟨(R (R Z2104 u33 33) u57 57),Z7509,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3078⟩,⟨⟨(R u1 Z415 1),Z5142,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1432 32),Z6821,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2305 13),Z7660,(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3317⟩,⟨⟨(R Z720 u77 77),Z5410,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1631 32),Z6975,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2472 112),(R Z7837 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u81 81),Z6166,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1977,Z7229,Z1977,Z1977⟩,(R u113 Z2921 113)⟩,⟨⟨Z282,Z4941,Z282,Z282⟩,⟨(R u96 Z1244 96),(R Z6670 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2167 98),Z7544,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3143⟩,⟨⟨(R u75 Z545 75),Z5194,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u13 Z1486 13),Z6861,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨Z2342,(R Z7678 u118 118),Z2342,Z2342⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5561,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7020,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u50 (R u49 Z2524 49) 50),Z3680⟩⟩,⟨⟨⟨Z160,Z4778,Z160,Z160⟩,⟨Z1129,(R Z6378 u116 116),Z1129,Z1129⟩,⟨Z2010,Z7270,Z2010,Z2010⟩,Z2984⟩,⟨⟨Z320,Z5067,Z320,Z320⟩,⟨(R u89 Z1337 89),Z6731,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2217,(R Z7560 u118 118),Z2217,Z2217⟩,Z3184⟩,⟨⟨(R u75 Z593 75),Z5248,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1533 32),Z6887,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R Z7788 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3437⟩,⟨⟨Z942,Z5883,Z942,Z942⟩,⟨(R Z1812 u97 97),Z7052,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2647,Z3763⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4814,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z6442,Z1167,Z1167⟩,⟨(R u48 Z2032 48),Z7289,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3032⟩,⟨⟨Z351,Z5098,Z351,Z351⟩,⟨(R u89 Z1390 89),Z6762,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2255 48),(R Z7613 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3250⟩,⟨⟨(R u13 Z637 13),Z5287,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R u32 Z1578 32),Z6946,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),Z7816,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3506⟩,⟨⟨Z992,Z6018,Z992,Z992⟩,⟨(R u98 Z1859 98),(R Z7113 u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2787,Z3859⟩⟩⟩,⟨⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R Z1041 u116 116),Z6114,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1924,Z7206,Z1924,Z1924⟩,Z2836⟩,⟨⟨Z261,Z4904,Z261,Z261⟩,⟨Z1200,(R Z6607 u116 116),Z1200,Z1200⟩,⟨(R (R Z2109 u33 33) u57 57),Z7532,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3105⟩,⟨⟨Z471,Z5146,Z471,Z471⟩,⟨(R u96 Z1446 96),Z6825,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,Z7664,Z2312,Z2312⟩,Z3322⟩,⟨⟨(R u13 Z739 13),Z5427,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1645 96),(R Z7003 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),(R Z7841 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z6186,Z1096,Z1096⟩,⟨Z1989,Z7234,Z1989,Z1989⟩,(R u113 Z2930 113)⟩,⟨⟨Z293,Z5007,Z293,Z293⟩,⟨(R u89 Z1284 89),(R Z6687 u118 118),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2172,Z7548,Z2172,Z2172⟩,Z3152⟩,⟨⟨(R u75 Z558 75),Z5206,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1501,Z6865,Z1501,Z1501⟩,⟨(R Z2346 u77 77),Z7769,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3380⟩,⟨⟨Z895,Z5658,Z895,Z895⟩,⟨Z1783,(R Z7024 u116 116),Z1783,Z1783⟩,(R u50 (R u49 Z2531 49) 50),Z3703⟩⟩,⟨⟨⟨Z173,Z4785,Z173,Z173⟩,⟨(R Z1143 u118 118),Z6394,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2017,Z7274,Z2017,Z2017⟩,(R Z2993 u114 114)⟩,⟨⟨Z328,Z5071,Z328,Z328⟩,⟨(R u89 Z1341 89),(R Z6742 u116 116),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u75 Z2228 75),Z7565,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u13 Z619 13),Z5260,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R u96 Z1547 96),(R Z6896 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7798 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3446⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5954,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1817 u97 97),Z7087,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2720 113),Z3823⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4819,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1178,Z6466,Z1178,Z1178⟩,⟨(R u48 Z2050 48),Z7494,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3042⟩,⟨⟨Z377,Z5104,Z377,Z377⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6797,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2273 112),(R Z7620 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3259⟩,⟨⟨(R u13 Z643 13),Z5304,(R u13 Z643 13),(R u13 Z643 13)⟩,⟨(R u96 Z1599 96),Z6952,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R Z7820 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3521⟩,⟨⟨Z999,Z6034,Z999,Z999⟩,⟨(R Z1893 u33 33),(R Z7146 u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R (R Z2809 u51 51) u53 53),Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27529 ok27529)
