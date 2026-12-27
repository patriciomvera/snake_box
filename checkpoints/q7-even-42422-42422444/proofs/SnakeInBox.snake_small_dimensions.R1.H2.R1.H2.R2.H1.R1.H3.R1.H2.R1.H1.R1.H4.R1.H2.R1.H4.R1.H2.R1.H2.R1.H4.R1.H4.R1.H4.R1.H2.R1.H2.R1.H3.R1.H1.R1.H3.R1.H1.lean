import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s35065 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 954870334929666092) (lf 1106053) (lf 1106053)) (node (lf 105015105904807) (lf 8560172032700990390284) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491791) (lf 1098986069003108378) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528306159701) (lf 9076870056433054236754) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7526974222789667537028) (lf 882780298318979080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292327) (lf 6125057700878335901710) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 111061680865316) (lf 122609976631495) (lf 122609976631495)) (lf 114248065300118170422165562)) (node (node (lf 972878685320454280) (lf 882780298318921736) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564849) (lf 9076870019049658892302) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 9224480013630762303526) (lf 14832738461) (lf 14832738461)) (lf 3293453)) (node (node (lf 57728185999369) (lf 9076897037348888281096) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 1044946171204288532) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 9003056050843736145988) (lf 136905372803273) (lf 136905372803273)) (lf 3293523))) (node (node (node (lf 11208302727) (lf 6346382602065745772560) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 9002920912068589207564) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 1071972167417741338) (lf 16174948557) (lf 16174948557)) (node (lf 1117027413064843444) (lf 137455329034356) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 113810124972175) (lf 1318938) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622837) (lf 7748380186566983991310) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 9224480012531250675748) (lf 8120901717) (lf 8120901717)) (lf 14020102025498824769596)) (node (node (lf 10551960982613844549658) (lf 9224110701968642834440) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111747322053) (lf 137447140966420) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 9076689890457726533674) (lf 14966972575) (lf 14966972575)) (lf 3178789)) (node (node (lf 128104984289417) (lf 882782497342128140) (lf 128104984289417) (lf 128104984289417)) (node (lf 129207314800843) (lf 1126027458379579412) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 9076707920249398837318) (lf 7181262891) (lf 7181262891)) (lf 3162467))) (node (node (node (lf 92919001325701) (lf 6420241642551826022428) (lf 92919001325701) (lf 92919001325701)) (node (lf 12483739828) (lf 137448349712396) (lf 12483739828) (lf 12483739828)) (node (lf 117661972979906) (lf 1108019656671526938) (lf 117661972979906) (lf 117661972979906)) (lf 13798732086116386258998)) (node (node (lf 114908697059465) (lf 7748263089678137262088) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124077) (lf 7453367389375915655182) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 9002893904764476096550) (lf 67626072694859) (lf 67626072694859)) (lf 140204578889967)) (node (node (lf 160532187643941) (lf 9002776794681489833992) (lf 160532187643941) (lf 160532187643941)) (node (lf 179226167328839) (lf 11140382740) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892547) (lf 9224416965435002257450) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 129205167055019) (lf 1044912086343434252) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849541) (lf 1044925280483049498) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503584177088541573198) (lf 9224471024023693590598) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3482023))) (node (node (node (lf 1155085) (lf 7379481348182792060968) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 1098956382188765198) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 7748398213060121411620) (lf 134704738771141) (lf 134704738771141)) (lf 136905641238713)) (node (node (lf 46732801155093) (lf 74768535683080) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341879) (lf 9002920913168100835342) (lf 8523341879) (lf 8523341879)) (node (lf 1126020867820241098) (lf 8560235097389424853030) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105597)) (node (node (lf 161631833538599) (lf 8781559980984648679432) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 945863679390810132) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 9076689904751377694788) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 846773498580123812) (lf 8560036924712169029644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 61028197523471) (lf 1125991174495322138) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 9003083075740035301450) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309947)))) (node (node (node (node (lf 1597575) (lf 927848737836482614) (lf 1597575) (lf 1597575)) (node (lf 131404458746027) (lf 9076680866765797359628) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297806) (lf 945864778902454298) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250681396) (lf 9224480037820018114642) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7527046286980976582788) (lf 945832896219463692) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655861) (lf 7453223274187839537166) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 9224281854147646013476) (lf 14430134471) (lf 14430134471)) (lf 140204578791643)) (node (node (lf 6107144219) (lf 9127018504) (lf 6107144219) (lf 6107144219)) (node (lf 9445588753034933305504) (lf 9224480000436622770190) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 8560172049193664806954) (lf 6376054863) (lf 6376054863)) (lf 3293455)) (node (node (lf 92919941079177) (lf 639588114645499916) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 1107996566926999572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 134153572876356) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 7379472327789397770256) (lf 13355835527) (lf 13355835527)) (node (lf 7583703057) (lf 115458116829196) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 15570108442) (lf 16174948497) (lf 16174948497)) (node (lf 66528440377431) (lf 9224480056511715786868) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 7600842263877932630150) (lf 945849385739436065) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 9224119712466432475150) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 7748398214159633039398) (lf 14564384969) (lf 14564384969)) (lf 1153060609606975676)) (node (node (lf 999903581619609742) (lf 7748380183268449107976) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125908377182341) (lf 909817289648668692) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827033) (lf 111062083518506) (lf 1827033) (lf 1827033)) (lf 3309861)) (node (node (lf 8560118005452542083208) (lf 1044912086343385100) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8634004080183119200394) (lf 16778215444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 8781596043866528170054) (lf 16846250187) (lf 16846250187)) (lf 3309923))) (node (node (node (lf 6198790635083801870468) (lf 7600896313666168111132) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1482805) (lf 9076897039547911536652) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 7231871364596804927524) (lf 64327135158341) (lf 64327135158341)) (lf 1144050661371723990)) (node (node (lf 6493974569610265067656) (lf 9076428662987640897544) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107357) (lf 8781532962685419290638) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 7748524314949199642662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140204310388927)) (node (node (lf 125906229469349) (lf 8560172030501967134728) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 882798990016725012) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241477) (lf 137450362978346) (lf 15638241477) (lf 15638241477)) (lf 3506477)) (node (node (lf 1053944578930204810) (lf 1107962482066145292) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793800333) (lf 1107975676205760538) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 8781596046065551425610) (lf 140203907735787) (lf 140203907735787)) (lf 3309941))) (node (node (node (lf 42334217805837) (lf 9372062974519473537064) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639143) (lf 747675606019424270) (lf 12416639143) (lf 12416639143)) (node (lf 1098997070630109380) (lf 9002776810074652622884) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445854497302006923448)) (node (node (lf 14429905031) (lf 882780298318872584) (lf 14429905031) (lf 14429905031)) (node (lf 12819325087) (lf 115458251046926) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9076743931454231822374) (lf 6241820749) (lf 6241820749)) (lf 3219847)) (node (node (lf 819750800968704134) (lf 8560235080896750436360) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502125765) (lf 1098986069003108372) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 111063828348996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 846773498580074636) (lf 9076545758776975998988) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967751) (lf 1044928579017981978) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789224625) (lf 9224471026222716846154) (lf 132506789224625) (lf 132506789224625)) (lf 3359103)))) (node (node (node (node (lf 11074084997) (lf 954875284275494988) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 108861046964236) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 1098987168514752538) (lf 5436448841) (lf 5436448841)) (node (lf 136905641205941) (lf 137454523727976) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 43433863553039) (lf 1318932) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 8781388847497343172622) (lf 3825541145) (lf 3825541145)) (node (lf 16577716439) (lf 9076843009546522525732) (lf 16577716439) (lf 16577716439)) (lf 1144052860663447770)) (node (node (lf 15944730714125) (lf 1125974681820807176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 107756703137812) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 9076680883258471776298) (lf 14967070935) (lf 14967070935)) (lf 3375385)) (node (node (lf 101716168335497) (lf 78074720927756) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 1071972167417741332) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579047833768) (lf 9076870048736472842308) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539291))) (node (node (node (lf 1122313) (lf 7822338300747308433424) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 9224317869750525509644) (lf 16174686383) (lf 16174686383)) (node (lf 7718215763) (lf 1126027458379579418) (lf 7718215763) (lf 7718215763)) (lf 66528440148023)) (node (node (lf 1187857) (lf 16509747233) (lf 1187857) (lf 1187857)) (node (lf 16845873339) (lf 7748398200965493506062) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 9076563787469136674854) (lf 16711885013) (lf 16711885013)) (lf 69827243729007)) (node (node (lf 270353) (lf 9224119709167897591816) (lf 270353) (lf 270353)) (node (lf 8412670170696942895236) (lf 1098968476816801812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777873) (lf 9224281857446180896810) (lf 1777873) (lf 1777873)) (lf 3227943)) (node (node (lf 1342104577880981547) (lf 1107962482066096140) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535388921925) (lf 1108019656671526932) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 7379454317793767399558) (lf 6420223629252828135454) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16443187381) (lf 765690004797292558) (lf 16443187381) (lf 16443187381)) (node (lf 48933972254741) (lf 91270471270436) (lf 48933972254741) (lf 48933972254741)) (lf 1144050110474928310)) (node (node (lf 7674638256168252833928) (lf 6272532570977943535624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091061) (lf 7748524301755060109326) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 9076689888258703278118) (lf 122610245066955) (lf 122610245066955)) (lf 9445881521099733975230)) (node (node (lf 1026915284316102788) (lf 9076680864566774104072) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 1044928579017981972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 9076897056040585953322) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 24741897609229) (lf 90169349013516) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 891803990382395418) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 127556905664586) (lf 140203773452463) (lf 140203773452463)) (lf 3252619))) (node (node (node (lf 95117487743115) (lf 9371846805035894243374) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 909805195020681230) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 8560172045895129923620) (lf 65426915254343) (lf 65426915254343)) (lf 69827377979499)) (node (node (lf 117659959230598) (lf 1044909887320129544) (lf 117659959230598) (lf 117659959230598)) (node (lf 17114325175) (lf 9224317870850037137422) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 130853024677926) (lf 14832853205) (lf 14832853205)) (lf 3482023)) (node (node (lf 1035927981531652230) (lf 9076743914961557405704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614601) (lf 945864778902454292) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098088) (lf 9224281871739832057924) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342663)) (node (node (lf 61026049810447) (lf 7748398199865981878284) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717255) (lf 1107978974740693018) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011328954544) (lf 9003056058540317540434) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 981891930814890000)))) (node (node (node (node (lf 13221798021) (lf 1117005970372755534) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 9224263826554996965388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 1098989367538040858) (lf 14027448521) (lf 14027448521)) (node (lf 134705544077493) (lf 134156391448686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96216999387275) (lf 93461307203610) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639129) (lf 6272640660667535507470) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 9076870031144286797860) (lf 5973401685) (lf 5973401685)) (lf 1144052309766652090)) (node (node (lf 120957017759884) (lf 7453223270889304653832) (lf 120957017759884) (lf 120957017759884)) (node (lf 1459212463857270853) (lf 213012) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 8560181056392919564330) (lf 14967038159) (lf 14967038159)) (lf 3522841)) (node (node (lf 128104984289445) (lf 76967558938636) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486246157188956235) (lf 15570108436) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7449960523) (lf 7748542346939895201862) (lf 7449960523) (lf 7449960523)) (lf 3473761))) (node (node (node (lf 110510650499207) (lf 6420178592157042720796) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879653521) (lf 9224416948942327840780) (lf 11879653521) (lf 11879653521)) (node (lf 7718264915) (lf 16778215450) (lf 7718264915) (lf 7718264915)) (lf 69826975031351)) (node (node (lf 82209907429036952849055752) (lf 6124949611188743929864) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001528610987) (lf 9002776797980024717326) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 7748515307749944885286) (lf 16711884953) (lf 16711884953)) (lf 69827243663423)) (node (node (lf 1319057) (lf 7748398197666958622728) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 882796790993436692) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892581) (lf 9076743933653255077930) (lf 1892581) (lf 1892581)) (lf 3457321)) (node (node (lf 1342130966965370923) (lf 765688905285713932) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 51132458639373) (lf 765702099425329178) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826572574767) (lf 137452242026566) (lf 69826572574767) (lf 69826572574767)) (lf 3285391))) (node (node (node (lf 13624254603) (lf 7600842271570151194654) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 945833992576466958) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 9224119724561060380708) (lf 134704738771155) (lf 134704738771155)) (lf 136905775554793)) (node (node (lf 1946361877) (lf 8559928836122088685576) (lf 1946361877) (lf 1946361877)) (node (lf 1564735) (lf 9076689875064563744782) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 8781559997477323096102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056893)) (node (node (lf 30239724216359) (lf 9076689871766028861448) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 1107978974740693012) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7748524331441874059332) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 103915460059301) (lf 9224110704167666089996) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104534087) (lf 11140382746) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372026984762365821102) (lf 9224416983027188301898) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 8855365006862502707272) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577454263) (lf 1071934784021938190) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415315) (lf 9076680879959936892964) (lf 135804250415315) (lf 135804250415315)) (lf 69827243499579)) (node (node (lf 10330573028833030774792) (lf 1107960283042840584) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499761) (lf 134149948997646) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 9076870032243798425638) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 22542605918217) (lf 130851011411976) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 1098987168514752532) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 9002956971651933814852) (lf 136904835915945) (lf 136904835915945)) (lf 3293515)) (node (node (lf 131403519221931) (lf 9076563773175485513740) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 945863679390810138) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255365235) (lf 134154512400466) (lf 8255365235) (lf 8255365235)) (lf 927848736225869854))))) (node (node (node (node (node (lf 1138821) (lf 927848737299611694) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 107761535320076) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1107993268392067098) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 64329148440629) (lf 9224444009022999085138) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7527046280383705464964) (lf 882780302412906504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505322663) (lf 6272631653468280750094) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068499) (lf 8781559996377811468324) (lf 135804653068499) (lf 135804653068499)) (lf 114248139087094465260372026)) (node (node (lf 2080612379) (lf 891787497707880456) (lf 2080612379) (lf 2080612379)) (node (lf 1548473) (lf 9224443971639603740686) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 7305793452179133595690) (lf 16980353181) (lf 16980353181)) (lf 3326221)) (node (node (lf 89462576903014139050622984) (lf 9224470989938833129480) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443769540) (lf 13556596756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 9076843027138708570180) (lf 136905372803241) (lf 136905372803241)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 7379400270195359711248) (lf 13355786375) (lf 13355786375)) (node (lf 3288719377) (lf 9076707888363561631756) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 1098993765584617498) (lf 14027432081) (lf 14027432081)) (node (lf 1135041811574325428) (lf 137455463252086) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 113811198828687) (lf 2105370) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 91268994875406) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 7231889380094826070054) (lf 5973385241) (lf 5973385241)) (lf 139105067245757)) (node (node (lf 12819095695) (lf 7231871349203642138632) (lf 12819095695) (lf 12819095695)) (node (lf 125907840344261) (lf 747687700647411732) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 9224263843047671382058) (lf 17114587295) (lf 17114587295)) (lf 3195173)) (node (node (lf 6789194545579406164104) (lf 891789696731086860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416439435) (lf 15972810772) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846282987) (lf 9224281872839343685702) (lf 16846282987) (lf 16846282987)) (lf 3195235))) (node (node (node (lf 92919001391241) (lf 7379472334386467536924) (lf 92919001391241) (lf 92919001391241)) (node (lf 1491124) (lf 9003083041655174840332) (lf 1491124) (lf 1491124)) (node (lf 119860996235458) (lf 1126034055449444378) (lf 119860996235458) (lf 119860996235458)) (lf 136905775308983)) (node (node (lf 97316510998665) (lf 76974940848136) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074925) (lf 7748515294555805351950) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 9076680881059448520742) (lf 50033349713947) (lf 50033349713947)) (lf 140204578824415)) (node (node (lf 160532187676709) (lf 9076563770976462258184) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393167559) (lf 1071947978161569812) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 130853293113386) (lf 1925315) (lf 1925315)) (lf 3326251)) (node (node (lf 837765199746654346) (lf 9395453964) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713566560397) (lf 11006148634) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541573166) (lf 9224480031222948347974) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3506545))) (node (node (node (lf 24740957921293) (lf 7896134297435675148328) (lf 24740957921293) (lf 24740957921293)) (node (lf 65425170161703) (lf 1107963581577723918) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206597) (lf 8560054952304818077732) (lf 134705007206597) (lf 134705007206597)) (lf 9445854497302812360920)) (node (node (lf 14429708441) (lf 738665108095533064) (lf 14429708441) (lf 14429708441)) (node (lf 8523341855) (lf 9076707889463073259534) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967331868874) (lf 115459861659686) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105593)) (node (node (lf 100617059377319) (lf 9002920909869565952008) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 1044942872669356052) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 9224263857341322543172) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 792728653582860428) (lf 91268860657676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300615) (lf 882798990016725018) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074449) (lf 9076870052035007725642) (lf 132507192074449) (lf 132507192074449)) (lf 3342715)))) (node (node (node (node (lf 1597579) (lf 954870335869190202) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 9224254819355742208012) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125265038) (lf 1044943972181000218) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724918087124272185396) (lf 130857453863016) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1171471) (lf 945833995731091470) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 7748371179367729233934) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 115459727441956) (lf 16577650899) (lf 16577650899)) (lf 140204578791611)) (node (node (lf 3959676955) (lf 1071931485487054856) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 90162369609748) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 107763548586026) (lf 8523604055) (lf 8523604055)) (lf 3408145)) (node (node (lf 128104447402149) (lf 6272532573176966791180) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 1126010965704917012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063144) (lf 135253084520516) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424599))) (node (node (node (lf 1368199) (lf 7822194185559232315408) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 8781596011980690964492) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1071984262045827098) (lf 1728595) (lf 1728595)) (lf 66528440377399)) (node (node (lf 7600842271574581174410) (lf 945849388893880362) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 67623924883483) (lf 7231889366900686536718) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885015) (lf 93469628776486) (lf 16711885015) (lf 16711885015)) (lf 1153060609606779068)) (node (node (lf 270367) (lf 8560036922513145774088) (lf 270367) (lf 270367)) (node (lf 8412670172896167502018) (lf 945846087204503572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827025) (lf 8781559999676346351658) (lf 1827025) (lf 1827025)) (lf 3326245)) (node (node (lf 8560118009301034123400) (lf 9395404812) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634058123378647646346) (lf 1099009158747635732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 9002956972751445442630) (lf 16846250155) (lf 16846250155)) (lf 3342691))) (node (node (node (lf 7379382255801213173892) (lf 7527172387765978988572) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 64324987297813) (lf 9224470992137856385036) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 7305658340891777351716) (lf 46734814781461) (lf 46734814781461)) (lf 1144050661371723958)) (node (node (lf 7674566190327676371080) (lf 639585915219591176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091067) (lf 9002893891570336563214) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 8560181054193896308774) (lf 121510733439179) (lf 121510733439179)) (lf 140203773386943)) (node (node (lf 125906229502117) (lf 107761266884616) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 891806189405683732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241445) (lf 9003083058147849257002) (lf 15638241445) (lf 15638241445)) (lf 3506485)) (node (node (lf 1053944579064422538) (lf 1125976880844062732) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 990906280989769924) (lf 1125990074983677978) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507191861423) (lf 9002956974950468698186) (lf 132507191861423) (lf 132507191861423)) (lf 3342709))) (node (node (node (lf 1206988891270283277) (lf 8043564137036567134252) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1515703) (lf 765690004797341710) (lf 1515703) (lf 1515703)) (node (lf 1098999269653364932) (lf 9076563786369625047076) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854496202495295672)) (node (node (lf 100066162573446) (lf 891787497707831304) (lf 100066162573446) (lf 100066162573446)) (node (lf 17114325179) (lf 8781596013080202592270) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 9224317884044176670758) (lf 8389369941) (lf 8389369941)) (lf 3252619)) (node (node (lf 1035927981531660455) (lf 115457848393736) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147973) (lf 1107993268392067092) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 8781560013969997512772) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 1433647) (lf 9224119711366920847372) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 11408850970) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804336) (lf 9224480033421971603530) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3383707)))) (node (node (node (node (lf 13221568645) (lf 954876383787122766) (lf 13221568645) (lf 13221568645)) (node (lf 131404458745999) (lf 8781541968785162420236) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965257) (lf 1107994367903711258) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 9224444021117626990696) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1215997190170869775) (lf 2105364) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639513) (lf 9002749776382260445198) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 135250937036836) (lf 16577650887) (lf 16577650887)) (lf 1144052860663447738)) (node (node (lf 33537051025421) (lf 6125057697579801018376) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 108856348983316) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 9224254835848416624682) (lf 14967070927) (lf 14967070927)) (lf 3408153)) (node (node (lf 128105521160359) (lf 8781289767206029213708) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829174317131) (lf 1098993765584617492) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052578913616040) (lf 9224444001326417690692) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163))) (node (node (node (lf 1188989886728896521) (lf 8855364976076177129488) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686313) (lf 127552744914956) (lf 11879686313) (lf 11879686313)) (node (lf 63228026216531) (lf 15972810778) (lf 63228026216531) (lf 63228026216531)) (lf 69826975260759)) (node (node (lf 9346855575561) (lf 5239505895649074839560) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 8560054940210190172174) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 9224137740059081523238) (lf 14564368537) (lf 14564368537)) (lf 69827243728991)) (node (node (lf 1319071) (lf 7231889363602151653384) (lf 1319071) (lf 1319071)) (node (lf 8412670172895966150788) (lf 1107975676205760532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445732885817342951584) (lf 8560235099588448108586) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260711)) (node (node (lf 10994736881380318609451) (lf 1125976880844013580) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 51132458688581) (lf 1126034055449444372) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826572574827) (lf 130855172161606) (lf 69826572574827) (lf 69826572574827)) (lf 3342697))) (node (node (node (lf 7379454317793767399556) (lf 7379454321087469649950) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12685058213) (lf 882783596853755918) (lf 12685058213) (lf 12685058213)) (node (lf 64327135043605) (lf 8781397866791225835556) (lf 64327135043605) (lf 64327135043605)) (lf 2039929)) (node (node (lf 221205) (lf 7305550239107557474312) (lf 221205) (lf 221205)) (node (lf 12684992669) (lf 8560181040999756775438) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 7748542329347709157414) (lf 138003676356819) (lf 138003676356819)) (lf 9445881521099197104318)) (node (node (lf 1026919682362613892) (lf 9224254817156718952456) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 11408850964) (lf 1646665) (lf 1646665)) (node (lf 1099005867796758692) (lf 9224471008630530801706) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3350935)) (node (node (lf 11068316686594672459788) (lf 8781388846397831544844) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 990904631520952460) (lf 909818389160312858) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017742) (lf 8781695125257353756746) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3277175))) (node (node (node (lf 112711552835723) (lf 9298086850338686091310) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577405111) (lf 945833992576516110) (lf 16577405111) (lf 16577405111)) (node (lf 65426781003847) (lf 107763145932836) (lf 65426781003847) (lf 65426781003847)) (lf 69827377979451)) (node (node (lf 117659959279750) (lf 9126969352) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819226783) (lf 127552879132686) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 134151559610406) (lf 14832853197) (lf 14832853197)) (lf 3514795)) (node (node (lf 1384489) (lf 9224317867551502254088) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 1044943972181000212) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 8560235113882099269700) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162443)) (node (node (lf 61026049777679) (lf 93467883945996) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 1125993373518610458) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986913395) (lf 9076843034835289964626) (lf 7986913395) (lf 7986913395)) (lf 927848735823216664)))) (node (node (node (node (lf 882795696314450053) (lf 1144027568137027662) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8781505959783715651726) (lf 7748542315054057996300) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948559) (lf 1126010965704917018) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982748884) (lf 135255903092846) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 113809185431691) (lf 93467145748506) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622839) (lf 7231871352502177021966) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 9224443983734231646244) (lf 8120901719) (lf 8120901719)) (lf 2072701)) (node (node (lf 120958896832669) (lf 8781388844198808289288) (lf 120958896832669) (lf 120958896832669)) (node (lf 178125984563269) (lf 130849265893396) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 108863060230186) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 101716168319113) (lf 738667307118788620) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188972619) (lf 1071984262045827092) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7449960491) (lf 8560199086184591867974) (lf 7449960491) (lf 7449960491)) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 6862900449926877265948) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686377) (lf 130851279847436) (lf 16174686377) (lf 16174686377)) (node (lf 12470512453668972429395) (lf 1099009158747635738) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 13798732086666477846614)) (node (node (lf 79724190736521) (lf 7231754255613330292744) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845856939) (lf 9076563774274997141518) (lf 16845856939) (lf 16845856939)) (node (lf 1794139) (lf 8560172046994641551398) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894)) (node (node (lf 1351717) (lf 8560054936911655288840) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 891803990382395412) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925349) (lf 9224317886243199926314) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 102816082665643) (lf 882782497342177292) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493409292) (lf 882795691481792538) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129856700463) (lf 9076870049835984470086) (lf 62129856700463) (lf 62129856700463)) (lf 3309935))) (node (node (node (lf 11476787339) (lf 9371729702649489375262) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460773) (lf 1044913185855012878) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785989) (lf 7231889378995314442276) (lf 121510330785989) (lf 121510330785989)) (lf 136905775456473)) (node (node (lf 5704458261) (lf 78074452492296) (lf 5704458261) (lf 5704458261)) (node (lf 4228341807) (lf 9224263827654508593166) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867210) (lf 9002920926362240368678) (lf 999920078253867210) (lf 999920078253867210)) (lf 1056889)) (node (node (lf 1324087980348211239) (lf 9224263824355973709832) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 1125993373518610452) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 108864805060676) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 95119232770189) (lf 6272640659568023879692) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 1071947978161569818) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762097385646) (lf 130855440597066) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 9371873840927309676616) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499303) (lf 1098956382188814350) (lf 1499303) (lf 1499303)) (node (lf 14564384979) (lf 9224254832549881741348) (lf 14564384979) (lf 14564384979)) (lf 67627683373115)) (node (node (lf 84628054252200188107194376) (lf 1125974681820758024) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 135249460641806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 9224443984833743274022) (lf 16980353237) (lf 16980353237)) (lf 3293449)) (node (node (lf 57727112241189) (lf 135249057988616) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1107994367903711252) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 9076743947946906239044) (lf 132506789388489) (lf 132506789388489)) (lf 3342667)) (node (node (lf 97318524477583) (lf 9224137725765430362124) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 1044942872669356058) (lf 131406606491847) (lf 131406606491847)) (node (lf 7986896979) (lf 135254024044626) (lf 7986896979) (lf 7986896979)) (lf 981891931754414110))))) (node (node (node (node (node (lf 1597573) (lf 954870335063883822) (lf 1597573) (lf 1597573)) (node (lf 131403384971431) (lf 8781532961585907662860) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 1126007667169984538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 9076897078030818508882) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7527046286980976582794) (lf 9127075848) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577454263) (lf 7231862345302922264590) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 9002920925262728740900) (lf 14967038163) (lf 14967038163)) (lf 140204713140459)) (node (node (lf 50029859676187) (lf 945830694041632776) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 9076897040647423164430) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 7453367404769078444074) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 97318121824421) (lf 9224479997138087886856) (lf 97318121824421) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 1071967769371164692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 9224416979728653418564) (lf 132506789159081) (lf 132506789159081)) (lf 3424597))) (node (node (node (lf 1171591) (lf 7822122127965194256400) (lf 1171591) (lf 1171591)) (node (lf 7583703087) (lf 9224281840953506480140) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 1108000964973576218) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 9224471046013926146158) (lf 2023543) (lf 2023543))) (node (node (lf 6420178585566483398790) (lf 134148203487258) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16711622825) (lf 8781397854696597929998) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 7305676356389798494246) (lf 8120901657) (lf 8120901657)) (lf 139104664395965)) (node (node (lf 14966579343) (lf 7305658325498614562824) (lf 14966579343) (lf 14966579343)) (node (lf 125908377247941) (lf 882795691481792532) (lf 125908377247941) (lf 125908377247941)) (node (lf 106390194915959185433296928) (lf 7748542331546732412970) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227941)) (node (node (lf 8560118009301034123428) (lf 909804095509004300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058124478226456770) (lf 16375513108) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 8560235114981610897478) (lf 16040943819) (lf 16040943819)) (lf 3228003))) (node (node (node (lf 110511187435657) (lf 7822194192156302082076) (lf 110511187435657) (lf 110511187435657)) (node (lf 1523892) (lf 9076870017950147264524) (lf 1523892) (lf 1523892)) (node (lf 119861130453186) (lf 1126035154961088538) (lf 119861130453186) (lf 119861130453186)) (lf 140204310323383)) (node (node (lf 114908697043081) (lf 8781280757807751200776) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107381) (lf 8560172033800502018062) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 9224254833649393369126) (lf 67626072694811) (lf 67626072694811)) (lf 140204578824383)) (node (node (lf 99517413531813) (lf 9224137723566407106568) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 1098969576328445972) (lf 127007486189767) (lf 127007486189767)) (node (lf 128658297356482) (lf 134151828045866) (lf 128658297356482) (lf 128658297356482)) (lf 3375405)) (node (node (lf 1053944579064430763) (lf 1071933684510310412) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121509793849485) (lf 1071946878649925658) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143666798638) (lf 8560235117180634153034) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3178869))) (node (node (node (lf 42333143965709) (lf 8043744278822639026216) (lf 42333143965709) (lf 42333143965709)) (node (lf 1396180759832100919) (lf 1125977980355641358) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 990910679573217476) (lf 93469494558756) (lf 990910679573217476) (lf 990910679573217476)) (lf 9445854497302812360888)) (node (node (lf 14429905049) (lf 747672307484491784) (lf 14429905049) (lf 14429905049)) (node (lf 12819325111) (lf 9224281842053018107918) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 8781596026274342125606) (lf 6241869901) (lf 6241869901)) (lf 2105585)) (node (node (lf 127005875314855) (lf 9076707886164538376200) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 13153894420) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7748542345840383574084) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 846773498580123788) (lf 8781397853597086302220) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405666967755) (lf 891806189405683738) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074417) (lf 9224444004624952574026) (lf 132507192074417) (lf 132507192074417)) (lf 3391869)))) (node (node (node (node (lf 106661890015364) (lf 927851487487967304) (lf 106661890015364) (lf 106661890015364)) (node (lf 105015105872015) (lf 7453376395475658784780) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092016033906830) (lf 13288128538) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781667380) (lf 134155988795496) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 25840603766799) (lf 93461307203604) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 8560027918612425900046) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 8781695104366632828964) (lf 135804653068487) (lf 135804653068487)) (lf 140204578660539)) (node (node (lf 6107160603) (lf 1098953083653931016) (lf 6107160603) (lf 6107160603)) (node (lf 1630403) (lf 91262015455252) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 8781532978078582079530) (lf 8523604047) (lf 8523604047)) (lf 3457297)) (node (node (lf 97318121824393) (lf 7748272099076415275020) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 1044950569250865172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 137452107808836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490135))) (node (node (node (lf 1630343) (lf 9371729694952907980816) (lf 1630343) (lf 1630343)) (node (lf 11879702697) (lf 9002956940865608237068) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 1099005860212703258) (lf 5839167571) (lf 5839167571)) (lf 69827109511255)) (node (node (lf 7600842271574581174406) (lf 14093533217) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11585104751533025091610) (lf 7305676343195658960910) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 8781415882289246978086) (lf 14564384921) (lf 14564384921)) (lf 1153060609204125884)) (node (node (lf 270365) (lf 91268592222216) (lf 270365) (lf 270365)) (node (lf 7822338331541218279556) (lf 1044925280483049492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810649) (lf 9002920928561263624234) (lf 1810649) (lf 1810649)) (lf 3162407)) (node (node (lf 8560118009301034107016) (lf 1071933684510261260) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8634058124478159274122) (lf 1108016358136594452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 9076743949046417866822) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 7379454313395251101828) (lf 9150485866255372320796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11363716799950966136852) (lf 9224479999337111142412) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158293) (lf 7453232293481722200100) (lf 64327135158293) (lf 64327135158293)) (lf 1144050661371592886)) (node (node (lf 7674638256168252850316) (lf 639585915622244360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 9076680867865308987406) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 108862791794726) (lf 138003542139091) (lf 138003542139091)) (lf 9445881521099734106334)) (node (node (lf 810742502202318980) (lf 8781532959386884407304) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 909820588183601172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 9076870034442821681194) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 1417261) (lf 6272631652368769122316) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 765703198936973338) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485263) (lf 9076743951245441122378) (lf 140203773485263) (lf 140203773485263)) (lf 3162487))) (node (node (node (lf 1207006484530069517) (lf 7600959373956556062766) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16577405111) (lf 882783596853805070) (lf 16577405111) (lf 16577405111)) (node (lf 1098999269854716100) (lf 9224137738959569895460) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2056315)) (node (node (lf 117658348617862) (lf 909801896485748744) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819292335) (lf 9002956941965119864846) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 127554489745446) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 1035923583082487942) (lf 8781596009781667708936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 110514274869385) (lf 1126007667169984532) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 9002920942854914785348) (lf 66528037642281) (lf 66528037642281)) (lf 3227975)) (node (node (lf 25841409253391) (lf 7231889365801174908940) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 1071950177184858138) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731607728) (lf 127557442535506) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3506559)))) (node (node (node (node (lf 11074117765) (lf 963883583041880142) (lf 11074117765) (lf 11074117765)) (node (lf 7010555477762724118670) (lf 9002902897670079692812) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 1126008766681628698) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461493) (lf 9224471042715391262824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1216014783430656015) (lf 135247849332756) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639157) (lf 9076536752677232869390) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 137449960325156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144052860663316666)) (node (node (lf 85837127663781805736230924) (lf 6272631650169745866760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 115454224056340) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 7453376411968333201450) (lf 17114587355) (lf 17114587355)) (lf 3424537)) (node (node (lf 128104447402121) (lf 9076437672385918910476) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486237360290627659) (lf 1108000964973576212) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925227) (lf 9224471022924181962820) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 1188989886728962057) (lf 9150512881256066826256) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686289) (lf 9003056020057410568204) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 16375513114) (lf 6107619411) (lf 6107619411)) (lf 69826975260727)) (node (node (lf 82209907429036952849072140) (lf 630578715964833800) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325099) (lf 93468018163726) (lf 12819325099) (lf 12819325099)) (node (lf 16711885001) (lf 7305793449980110340134) (lf 16711885001) (lf 16711885001)) (lf 69827243728959)) (node (node (lf 1319069) (lf 7305676339897124077576) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1125990074983677972) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 115460130095146) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 1342130966160048171) (lf 738667307118837772) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 42336231399437) (lf 1126035154961088532) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 134153707094086) (lf 62129856929871) (lf 62129856929871)) (lf 3211631))) (node (node (node (lf 9597722763) (lf 7895963155152276619294) (lf 9597722763) (lf 9597722763)) (node (lf 16443220149) (lf 891790796242714638) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400632852) (lf 9002758795676143108132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440393833)) (node (node (lf 679957) (lf 7453124191697502322696) (lf 679957) (lf 679957)) (node (lf 16980091053) (lf 108861181181966) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 8560199068592405823526) (lf 138003676356811) (lf 138003676356811)) (lf 9445881518900173848766)) (node (node (lf 1026919682631049348) (lf 7748524298456525225992) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 1071950177184858132) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 9224480015829785559082) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 97318390292645) (lf 9002749775282748817420) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989720716) (lf 945847186716147738) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9372026984762366017710) (lf 9003056054142271029322) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408249))) (node (node (node (lf 95117487743109) (lf 9371873826633658515502) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819292327) (lf 1044913185855062030) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822162) (lf 8781532974780047196196) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 69827243696219)) (node (node (lf 1253401) (lf 1071931485487005704) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 9224416950041839468558) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 135251071254566) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 26940786663461) (lf 127552476479496) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 13288128532) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 115461874925636) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195211)) (node (node (lf 97318524510375) (lf 8781415867995595816972) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491851) (lf 891820483057057818) (lf 131406606491851) (lf 131406606491851)) (node (lf 8255348851) (lf 9224416987425234813010) (lf 8255348851) (lf 8255348851)) (lf 954870333587488792)))) (node (node (node (node (lf 9597689991) (lf 981901280086278228) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 111060070252556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 1044950569250865178) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982748852) (lf 137454926381166) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 113809185431687) (lf 115454224113690) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622761) (lf 7305658328797149446158) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 9076897052742051069988) (lf 5973401625) (lf 5973401625)) (lf 68727732084829)) (node (node (lf 990895282853224588) (lf 9002749773083725561864) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521434181) (lf 134148203429908) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 8781541985277836836906) (lf 14967038111) (lf 14967038111)) (lf 3490079)) (node (node (lf 128105521160357) (lf 747674506507747340) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416455883) (lf 1099005860212703252) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 111063962566726) (lf 8255266891) (lf 8255266891)) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 7600770212876601507868) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686353) (lf 134149814779916) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 1108016358136594458) (lf 120410953392339) (lf 120410953392339)) (lf 13798732086666477846582)) (node (node (lf 97316511015053) (lf 7305541231908302716936) (lf 97316511015053) (lf 97316511015053)) (node (lf 1126004373065261226) (lf 9224137726864941989902) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626206978123) (lf 107763280150566) (lf 67626206978123) (lf 67626206978123)) (lf 115457138711704186097745982)) (node (node (lf 29140078370853) (lf 93467615510536) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 945847186716147732) (lf 179225630408775) (lf 179225630408775)) (node (lf 1876163) (lf 127554758180906) (lf 1876163) (lf 1876163)) (lf 3195179)) (node (node (lf 96218878664843) (lf 891789696731136012) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912724082885) (lf 891802890870751258) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076637231) (lf 9224444002425929318470) (lf 61030076637231) (lf 61030076637231)) (lf 3342703))) (node (node (node (lf 13624270987) (lf 7600896314765679738910) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520925860) (lf 9529622542) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206611) (lf 7305676355290286866468) (lf 134705007206611) (lf 134705007206611)) (lf 136905775456441)) (node (node (lf 5704491029) (lf 8781289765007005958152) (lf 5704491029) (lf 5704491029)) (node (lf 4228341791) (lf 8560199055398266290190) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 9076707902657212792870) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 1056881)) (node (node (lf 161631296618535) (lf 7748542312855034740744) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729796874311) (lf 891820483057057812) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 8781541999571487998020) (lf 16577847527) (lf 16577847527)) (lf 3178821)) (node (node (lf 97318390243469) (lf 7305658327697637818380) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 1098969576328445978) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372022478413690945710) (lf 135253487173706) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3244411))) (node (node (node (lf 112711552835717) (lf 9372026963314640552008) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388711) (lf 1107963581577773070) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 108862657576996) (lf 135804250415303) (lf 135804250415303)) (lf 114248139091603013227069530)) (node (node (lf 12416393353) (lf 747672307484540936) (lf 12416393353) (lf 12416393353)) (node (lf 1564861) (lf 137448483930126) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 9076897053841562697766) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 57727112241161) (lf 137448081276936) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 1126008766681628692) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 9224317900536851087428) (lf 136904835899593) (lf 136904835899593)) (lf 3457357)) (node (node (lf 131403519221927) (lf 7305793435686459179020) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 13153894426) (lf 122609439662223) (lf 122609439662223)) (node (lf 8255332435) (lf 137453047332946) (lf 8255332435) (lf 8255332435)) (lf 954870334661230632))))) (node (node (node (node (node (lf 1138823) (lf 981891932828155950) (lf 1138823) (lf 1138823)) (node (lf 105015105904783) (lf 9002893890470824935436) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 909835981346619418) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528305913909) (lf 9224471030620763357266) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7527046286980775231620) (lf 945832893064945676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16577388711) (lf 7305649321597894688782) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 9076707901557701165092) (lf 135804116164807) (lf 135804116164807)) (lf 139105067032763)) (node (node (lf 3959660571) (lf 1044909887320178696) (lf 3959660571) (lf 3959660571)) (node (lf 1515697) (lf 9224470993237368012814) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 7748515309948968140842) (lf 6376087583) (lf 6376087583)) (lf 3244303)) (node (node (lf 101716168335525) (lf 639588114242846732) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560226109437932765320) (lf 1098989367538040852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 130855037943876) (lf 136904835670185) (lf 136904835670185)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 7895963147455695224848) (lf 11208351879) (lf 11208351879)) (node (lf 3288702993) (lf 8560235083095773691916) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 1126015363751493658) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511283) (lf 9224480053213180903534) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7600770206283894702214) (lf 134149076582426) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622809) (lf 9076545759876487626766) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 7453250308979743342630) (lf 14564384981) (lf 14564384981)) (lf 1153060609606975708)) (node (node (lf 14966841503) (lf 7453232278088559411208) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 891802890870751252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 8560199070791429079082) (lf 1827037) (lf 1827037)) (lf 3260709)) (node (node (lf 8560081976655523119240) (lf 945832893064839180) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8043708269824413548682) (lf 16509747220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 115462009143366) (lf 16040943787) (lf 16040943787)) (lf 3260771))) (node (node (node (lf 110512261243017) (lf 7379517370382741323804) (lf 110512261243017) (lf 110512261243017)) (node (lf 1523894) (lf 9224443970540092112908) (lf 1523894) (lf 1523894)) (node (lf 1744981) (lf 6272640672762163413028) (lf 1744981) (lf 1744981)) (lf 140204310192311)) (node (node (lf 114910844559501) (lf 9002641686692668473352) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685107373) (lf 107761669537806) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 7453376409769309945894) (lf 67626072629275) (lf 67626072629275)) (lf 140204310388959)) (node (node (lf 99517145063557) (lf 7748515291257270468616) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 1107976775717404692) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 135251339690026) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 1053937981860438154) (lf 1098955282677186572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724033677) (lf 1098968476816801818) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538449985582) (lf 115462277578826) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3277173))) (node (node (node (lf 42334217707533) (lf 9150566937645734903848) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437512784544570728486) (lf 738668406630465550) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098999269854716114) (lf 8781415881189735350308) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445854497302812229816)) (node (node (lf 14429905055) (lf 765686706262409224) (lf 14429905055) (lf 14429905055)) (node (lf 12819325103) (lf 8560235084195285319694) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 9002956955159259398182) (lf 8389369947) (lf 8389369947)) (lf 3187075)) (node (node (lf 127005875364007) (lf 9224281838754483224584) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 1071964470836232212) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8560199085085080240196) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 846771849111306380) (lf 9002758782482003574796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858300559) (lf 945849385739436058) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191877809) (lf 9076897073632771997770) (lf 132507191877809) (lf 132507191877809)) (lf 3416479)))) (node (node (node (node (lf 9463472261) (lf 927853686511222860) (lf 9463472261) (lf 9463472261)) (node (lf 131404458746023) (lf 7748524300655548481548) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465229) (lf 1071965570347876378) (lf 5436465229) (lf 5436465229)) (node (lf 136905641205973) (lf 135255500439656) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 43432789811215) (lf 270356) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 90169483231246) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 9003056033251550101540) (lf 14967038151) (lf 14967038151)) (lf 138004481663163)) (node (node (lf 6107389979) (lf 1107960283042889736) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 93461307146260) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 9002893906963499352106) (lf 8523603999) (lf 8523603999)) (lf 3490065)) (node (node (lf 128104984289447) (lf 8559928838321111941132) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 14093533204) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 9003083072441500418116) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 7600959357463881646096) (lf 13356032135) (lf 13356032135)) (node (lf 11879702673) (lf 9076743917160580661260) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 1108013059601661978) (lf 6107603027) (lf 6107603027)) (lf 69827109511223)) (node (node (lf 7600842271574514024582) (lf 14093918290) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685107371) (lf 7453250295785603809294) (lf 12685107371) (lf 12685107371)) (node (lf 14564368585) (lf 9002776811174164250662) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 270361) (lf 9076545756577952743432) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 11006148628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810641) (lf 9076707904856236048426) (lf 1810641) (lf 1810641)) (lf 3211559)) (node (node (lf 1400875) (lf 1098955282677137420) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1126030756914511892) (lf 1679437) (lf 1679437)) (node (lf 1126030764498567338) (lf 9224317901636362715206) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211625))) (node (node (node (lf 7379454317793297612932) (lf 7822338307344378200092) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622757) (lf 78067070566414) (lf 12416622757) (lf 12416622757)) (node (lf 64327403610181) (lf 7748380198661611896868) (lf 64327403610181) (lf 64327403610181)) (lf 1117028512710705334)) (node (node (lf 7674638256168252850312) (lf 6051171642093026263048) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058205) (lf 9224254820455253835790) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 8781541983078813581350) (lf 138003542139083) (lf 138003542139083)) (lf 9445881521099734106302)) (node (node (lf 1026919682631073957) (lf 9002893888271801679880) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466154191170060422) (lf 945849385739436052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 9224443987032766529578) (lf 16443547813) (lf 16443547813)) (lf 3522871)) (node (node (lf 33538124898341) (lf 8560027917512914272268) (lf 33538124898341) (lf 33538124898341)) (node (lf 936861435992506508) (lf 882796790993436698) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452495) (lf 9224317903835385970762) (lf 140203773452495) (lf 140203773452495)) (lf 3211639))) (node (node (node (lf 1207006484530167821) (lf 8855337970971087274030) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639143) (lf 891790796242763790) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 7748515306650433257508) (lf 1761367) (lf 1761367)) (lf 69827377979507)) (node (node (lf 117659959279768) (lf 945830694041583624) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819292319) (lf 9076743918260092289038) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 9076843010646034153510) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 1035927981128999046) (lf 9002956938666584981512) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035271) (lf 909835981346619412) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098120) (lf 9076707919149887209540) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293511)) (node (node (lf 61026049810471) (lf 7305676342096147333132) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439695047) (lf 1098971775351734298) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464106941382832) (lf 8781695129655400267858) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 927848735286345744)))) (node (node (node (node (lf 13221601413) (lf 981897981551394894) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 9076689873965052117004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 13556596762) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 9224480049914646020200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1216014783430770703) (lf 135248588226580) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639145) (lf 9224110705267177717774) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 9003083054849314373668) (lf 1777753) (lf 1777753)) (lf 1135045110511911098)) (node (node (lf 103364831715468) (lf 7231862342004387381256) (lf 103364831715468) (lf 103364831715468)) (node (lf 1459212463857270853) (lf 127550328356884) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 7748524317148222898218) (lf 14967070879) (lf 14967070879)) (lf 3473689)) (node (node (lf 97318121808009) (lf 9224011624975863758860) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246156383649867) (lf 1126015363751493652) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8255299691) (lf 9224480030123436720196) (lf 8255299691) (lf 8255299691)) (lf 3440993))) (node (node (node (lf 92918464454791) (lf 7527172385566955733016) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686381) (lf 9076842996352382992396) (lf 16174686381) (lf 16174686381)) (node (lf 7718232147) (lf 16509747226) (lf 7718232147) (lf 7718232147)) (lf 65428660084791)) (node (node (lf 82209907429036952849072136) (lf 630578716367486984) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16845889723) (lf 8781415869095107444750) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 7453367402570055188518) (lf 14564270233) (lf 14564270233)) (lf 69827243663455)) (node (node (lf 1319065) (lf 7453250292487068925960) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 765703198936973332) (lf 47834058006599) (lf 47834058006599)) (node (lf 23757471850) (lf 8781596028473365381162) (lf 23757471850) (lf 23757471850)) (lf 3326247)) (node (node (lf 1342130966965354539) (lf 747674506507796492) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388872717) (lf 747687700647411738) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 135253218738246) (lf 69826572574799) (lf 69826572574799)) (lf 3244399))) (node (node (node (lf 11476770955) (lf 6420241643651337650206) (lf 11476770955) (lf 11476770955)) (node (lf 16443154597) (lf 909805195020632078) (lf 16443154597) (lf 16443154597)) (node (lf 119311307530437) (lf 9076545771971115532324) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955257345633878072)) (node (node (lf 679963) (lf 7748272096877392019464) (lf 679963) (lf 679963)) (node (lf 16980091037) (lf 9002902898769591320590) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 111061815083046) (lf 138003407855819) (lf 138003407855819)) (lf 1056895)) (node (node (lf 1368103) (lf 108860778528776) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1098971775351734292) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 7453376426261984362564) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 97318390292621) (lf 9076536751577721241612) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1044926379994693658) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 9076843030437243453514) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3449251))) (node (node (node (lf 112709673787525) (lf 9372062982216054931510) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564855) (lf 9529671694) (lf 1564855) (lf 1564855)) (node (lf 119311441748167) (lf 9002893903664964468772) (lf 119311441748167) (lf 119311441748167)) (lf 69827243696187)) (node (node (lf 10330573028833030774804) (lf 1098953083653881864) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325151) (lf 130851414065166) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 137450094542886) (lf 14832853149) (lf 14832853149)) (lf 3178761)) (node (node (lf 31338833174565) (lf 9224416946743304585224) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 1071965570347876372) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 8781596042767016542276) (lf 136904835915977) (lf 136904835915977)) (lf 3244363)) (node (node (lf 97318524510351) (lf 9002776796880513089548) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 909834881834975258) (lf 122609439694991) (lf 122609439694991)) (node (lf 7852679251) (lf 130855977467986) (lf 7852679251) (lf 7852679251)) (lf 954870333855924252)))) (node (node (node (node (lf 1122439) (lf 1117009268907638868) (lf 1122439) (lf 1122439)) (node (lf 8781505959233624260750) (lf 8781559983183671934988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 14093533210) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 135256305746036) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 96217938927759) (lf 115457378631706) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622745) (lf 7453232281387094294542) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 9224471005331995918372) (lf 5973385289) (lf 5973385289)) (lf 68727732084797)) (node (node (lf 1302559) (lf 9076536749378697986056) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 135247849275412) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 9002902914162754109482) (lf 17114587343) (lf 17114587343)) (lf 3522847)) (node (node (lf 128104447385737) (lf 765688905285664780) (lf 128104447385737) (lf 128104447385737)) (node (lf 129207314784459) (lf 1108013059601661972) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266859) (lf 8781560015069509140550) (lf 8255266859) (lf 8255266859)) (lf 3539297))) (node (node (node (lf 110510650499205) (lf 7379454319987958022172) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550856885) (lf 135249326424076) (lf 12550856885) (lf 12550856885)) (node (lf 981902380739748034) (lf 1126030756914511898) (lf 981902380739748034) (lf 981902380739748034)) (lf 13798705064518622036022)) (node (node (lf 114908697059469) (lf 7453115184498247565320) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548349) (lf 7305793436785970806798) (lf 1548349) (lf 1548349)) (node (lf 67626341195851) (lf 8781532975879558823974) (lf 67626341195851) (lf 67626341195851)) (lf 115457138711701987074490430)) (node (node (lf 160531650773029) (lf 8781415865796572561416) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167279687) (lf 1044926379994693652) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925351) (lf 8781695107665167712298) (lf 1925351) (lf 1925351)) (lf 3244331)) (node (node (lf 102816082649227) (lf 945832893064888332) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912724082829) (lf 945846087204503578) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 9076897071433748742214) (lf 69826438094895) (lf 69826438094895)) (lf 3457393))) (node (node (node (lf 13624500363) (lf 6420241649148895789096) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1071934784021889038) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 7453250307880231714852) (lf 134704470319301) (lf 134704470319301)) (lf 136905641238745)) (node (node (lf 5704687637) (lf 9224011622776840503304) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 8781559984283183562766) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051466) (lf 9224281855247157641254) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105599)) (node (node (lf 161631833489447) (lf 111059801817096) (lf 161631833489447) (lf 161631833489447)) (node (lf 57730333745223) (lf 909834881834975252) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 9002902928456405270596) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 103915460010125) (lf 7453232280287582666764) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 1107976775717404698) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 137452510462026) (lf 1974385) (lf 1974385)) (lf 3277179))) (node (node (node (lf 6346382602072256233604) (lf 9371927887421373104206) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2023607) (lf 1125977980355690510) (lf 2023607) (lf 2023607)) (node (lf 14564384967) (lf 8560199067492894195748) (lf 14564384967) (lf 14564384967)) (lf 114248139091603013227069498)) (node (node (lf 14563877001) (lf 765686706262458376) (lf 14563877001) (lf 14563877001)) (node (lf 1564857) (lf 9003083042754686468110) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 9224471006431507546150) (lf 16980353229) (lf 16980353229)) (lf 3244301)) (node (node (lf 57727112224777) (lf 9224443968341068857352) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 945866977925742612) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 8781695121958818873412) (lf 136904835899561) (lf 136904835899561)) (lf 3277139)) (node (node (lf 131403519221903) (lf 7748515293456293724172) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 1071964470836232218) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 9003083080138081812562) (lf 2007157) (lf 2007157)) (lf 981891932425502760))))))
set_option maxRecDepth 524288 in
private def p35065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf27cfc7d506353e762d68f969f37016c0574f9988920c7218bc359062d3e5e18785449f2b097c2378f5e9da73b4c0b047098f261c227c9c25f1ec53a860108ea09f23195431f4f8f82fa057a3e9c7b90fa51f7e3dc87de9f1b00840064f8b82e61cba7c4c3411f0f1dac39e4041808203c203ac07503d11c860a185db8a6e176c3904f85868217147bf876c9f073a8c0b04f819ee21db27bfc7d10f6d3df62cb85f90d621f727bdce330ebd3de62fc86b10d053dde78b831e9c871674263839a8fbb1a0c72187dc9eeb165c7254f738b2e1ac47b8c7d10f6e171a7b7c27b01e53db62cd8e469ed71dbc1a04f6984fe091a3f1c27b048d1d0e3a186830ea61f8a3d3c7a70a6d3d9e0098e949ecb3a3c0af4f638552091a7b0c6b10b8d1ed63ed87b49ebf3ab40b04f5d9d1e05823d5c7ab0a6d1e8e3d185369eb700540a84e49801e3a5243dc5410a72005c197487986b20c6a436c18902a116e629b8e490679014e436887b0b7221e2028c053000201427acc23501993d5e73987ba9eab145436a4f538a3612527a8c277048e0ba40754389885208f40674387870e14c41c44f01882e3c027a7c41f09e614ca7a6c4270199047609a811c9e9708d40f24f4981e603bc00f829f02013cb600985491e593d1e293852b07a11e462548519083214ca1ddc31508220eea38fc0250149132609084c90f221c7a7a2c73702bd3d0e10181ca8e9f0dac3a7471b8e360c727a0c05700193cfe2aa858a8f871f0c387c79d0e1d03e609780f89e7b151c79dc5570a893ce6186801306da0cba71fc55907191fae1b6804e8fcf0c3471f47878a9a15123aec2ab036d1d662af85d28e731d7418f43318aa20cc238bc05d0019060e0c187170f821ce208ac12f02291c5617d80f90eb21f5c38a474f8a921622379c6f30f0d1bd637a874e8e9b1fac3a6470d80ba1f9a378c525016a1e64378870c8f231bd43c8471380be003208ac0fb0e2604523e7c7db0f9d3cde2a7861c9e6b01640064f338a9e054a798c02b00193cbe795831a9e5b0dfc1974f2b9e360502729c05b1ca53ca60108f27801e0032792ce490a6d3a0629b8e81072d1f9e013800c8f7f0c6c38dcf1b027d1c4e38d87e70e25164e37887be8b23164c29c85909e47067c0a8407380e6003271ec33f0fcb0c743eace5f0ed1195e3f387e48c0b38f40db44a18c0a1284275865708aa1e0c3ea4f219e3e0c7a373c6e70e42050a78fc7670e56050a78eceb902bd3c6e39487658f261d9278cc5670a891c6637a87189e2f14dc3ae85db8fb21e822ecc5db0a7e176278ac55d0ba53c4e2af83509cf30ed473c4eab80661cb437bc7d90ded1cde39b8eab067d3c4624483509e1f00b41a84f0d8496050a783c2e902510516119814503450d4618683508f2b107c78346bf8a4a1afc3f487949e17110426d4f0984560792783c32107093c0e25784669df30c2c20c85131e063be4299839d095e0cca2f8c6e5084a17c2782c6e50be13c0e27884f306653c061ce84048eaf1d5c17d4e3b8a6e38ec0da4ef988323be42994eff873a0f4277ec55b02e13bee18583309df30da4202479f8dea1e7a3a3c7e70e8d1e0e3f387828f371bcc3cd85248fd31fac3f44ef7896a19a277ac52d07193bce2a483309de30adc13a82469ddf16ac2a24eed8ab61512775c2cd04660c22774c5a31db13b9e2d08b529dcb39d40db4ee389f211b2770c2e705791c1638287db0ee91f863c987e08e5f14dc397815c9dbf025c76ec7070ed93b6e71987749db3157c2a24ed78b4e3b562ae85449da7025c768c7310e0f1f443834ecf861e16b41d64ecd8d8215743284ecb8b560aec0e54ec98b461512646c55f0ab232321a4c30d06911afe36b86be9d8f1f443ee4ec586160dac1a44ec380ae076c03f499b9336095c4d74ec18a9e1512751cea306791dbe3c9876e8e7f11bc07946eb8dd61cfa75fc1ed03713af60ae8ebb82823ae6742872c9d0f015474346ef8dde1d0a75bc5a107363ad673a81b89d67399419e4eb182c23abe37787369d5b1cdc1a08eab8dde1dc2754c7db0e093a9e244802d01e53a9600881509d471dbc3c987349d43004c0064e9f8026394a73dce7b0a6d1dde3e887768e571bbc3954e9d861e005c1e183329d37016400b83c3010d3a660a18e979d0a1cea717c59b1c5d3a5600f800c8f031e4c3c0477f8f721dfa749c36b0b113a460f781b49d1f14dc397c72f0fb61e8a746c17b02813a2e0f981609d130d6419e4e87802e0032742c7d90e413a0e37683989d0338e43bb4e7f8176007473ec055015139ee3d48e4f9ce60e6a3d2c7a51c9d39e61cc8e779cc20c6a73ac7411ce71e4c3bc46ed8ef214dc37687a89ce307bc3748e309cdf38dc7184e5b9cb6091a736c05500520032735c3db1cd30e6c733c3411ccb1dac3ba4e6387320c7c730c7731cbf1f643ae4e5d82e6057272dc25f02c11ba639e86e90e5e057272cc0551147009400648939126228a72bc11100dd395602a8e53803a0032449c0d31125394602a800c9c9f17cc29b4e4d9c6a06e2725c537068239263d1876b8fb61daa39fc73f036d391e29b8e3b037139163e8873e9c871bac720c7a50a6d38fe24484449c5f38bc71ec5371c771cfc71cc7d10f4938de0b08e358e7a38ce3ed872e9c6307bc2cd81b89c5f07bc0dc4e2d83de0582715c5650c95) (ReplayFast.packedGroup 6 0x428422150b19382034c4d450af859a08ac18450ad8abe0d32855c9a708a628b2854c6990d2613d483550a781aa26b2852c6550ae9428630b86968c1319543044e5d836a073472e81509f173e2c85050a388423c12850c151039a38ea84fc449168942761768246a137094c7e85099846e17b284bc0d71fbd420e2ad9082a12b29b41ad88cca127034c5c8509187ba0e5a847c35b120d4236197876b1fa5422e06a8a5aa11311cc19f508781aa2952842c41b0699420e0c5816ca1030a740d5507f84ae090a83ec0d516cd096612c8f329ca300547284c4b83de07c483e8a87004e312a83ec02f00522a0280bd0170ef541ee2378640a0f314e41a650778dde1ef283ac39b20e712ec222846f1fcd40261bf900881131224779834f08320d3c2228373208102160448003010941c6221844108ee4102837c6970d260bc436f506d8d321a4416586aca0d70b4435650698536199a832d06501010fa61f4836f0699419e25d84429dd70f7477546eb8dd61c92775ceeb067911c61ab8471067d419616981e0a0c71214222506183da1d4475f505f9c8214dc3bb87650732416e25d905aa0bb0aa434c505b88864166223831e9f8719040f58fc28993141c26450578a920dac19750558a9a117c1994f2d86a63cb2829c46f0889414623784409f4f11bc7d3504f854a199a826c3112097168c824c5550a89411e1788246a08b0d4c19750438a361112820c4cd09a614ca81fc4a9088140f634b86ad05fa1b5281dc4fb088540e622d8442a06f32e40f68ac2a06b117c2204fe59c8214dc3bb87651fc910be217831ea067156c8194f6b8a6e0f747b55033832609bc0b74b2581aa2c92818c3db1d0140be21085eca05b106c2f6502b8ede0cfa814c5a30f0d409e2a38544a04b035447450238e121d02810c0130099407e015816ca03b035c607501b805e400280cc0d51671405e37781b4a02b004c1b68efaa0270d9c1a650118ab20dac1a6500f82f204fa806cf251fcd402e0f881b4a013004c3725007882e0cba800c559200140161a983389fcf0f6c1a04e5b87b60ce23a8c2a91cb51c767208e451fce06e2156c4bb0735048615681210e3a1d42801c1ed02c140061b5834e9fff3c9419f4ffd8b463fd27fdc549002e1b9419784a709f214ca7fcc58d0b120a947fbc4ab0ccd3fd62aa8ff3861615242a24ff19cc20e5a7f7c353088e3bea7f6ce4103da39140da4feb82f21cba7f4c359067d2c2e06a8b0a9fcf3e4c7ae4fe5863e10bc1cc479b83da06d235ec79b0d793f8e223843a9fc30d8419f4fdf81aa2c6a7eec17302a13f6e1b289029fb306240a64fd78caa182a7eac3dd1cce0e5a7e9c353067d3f4615882449f9f108c0674fcd81ae3f2e06a8b169f930f241994fc7849218827e2c35b067d3f0620d8fc09f871abc2ee4f2d9e5a0d327e0c23b1e093efe0bf813e9f7b06d47ddce97027d3ee615487e29cef39dc1cb4fb782e607ac0b64fb5861600323c3c30b0f0d18fe32a87a30f9e18fa7acc0d516191fb606b8bd08f371e6c3f64f558aa20cca7a6c55100320cca796c3d7072d3bae1cb8353075e0cba3f5c36d0046012a3edc0d516811f6606b8bd68f8306dc15487c08faf390472287d1836e1c843e3c2a90f8b092412247c1848a1ee612481428f3b0f741a045938bc2164c29244c982561322250c6d909411e4e00987ea877713a41dd478d853a3baa35dc6d70d751af636b86bc817304c405c40b5826202d207dc12f01f503de09780f68d431b6435045e18dba17823a9c79d0f191c763ce871c8e071d4c38146fd8ea61bf2380c7930e011bee3c986fa8efb1f043be478b8fae1e2a3c2c7d70f091ebe3dc87c68dff1f4437f47ad8fb61eba37cc7db0df11ea63ec87c48f331f643d645378f5214da292c7990a491e5e3cb85249e031ac42cb85c69d0f0c2c74341218256048205bc131016d38e62cb8e389def144c78046df8dbe3d52371c6e31ded3c4609c8f589e0f04e47a6433180320cc2779c02d1e211e5625787949d9f04cc7834145853a0512761c0151d851b961858ef281a304e406840cb8272032a064c1390191033e09c80ce823704d408d432f86160cba066c1390199046609a8118822f04d408b43a9861e0ea22f7c6e50bdd17b637285ec8bd71b942f5432d86160cb2199c30b066511061888440887f0c4421f46e18b420e62195c30b06550d3e186834e86970c341a5434d861a0d32221c31108850e9618783a4875b0c3c1d64101826e04021d3c30f074d0eae18783aa8d5b1b84356466b8dc619aa36ac6df0da919a637186688ccf1b8c33346658dc61992331c6e30cc504a609981288da71b7c36946d18dbe1b42367c6df0d9d1b3636f86cc8d571b8435546a98dc21aa2353c6e10d4d0e2609c83888f3f0c2c796475b80be3b3a17dc2fb0a4a1e7c3ad47558eaa0bea7d9c55f07fe3ec601483509f5f015405d80829f5b05ec0af4e698b3a167c6944e398b3635223dbc59d08e61304734440d8a6e38e43db440783e607c4652421f881a14ac203421984320c0410f4fab8b320e5a7d4c76b0e453d0e2ed813e8f431e8429b4e4b80b63d0a376c6ed073612ec72584449edf166473d47e180563dba3bcc6830fc21de2725c46f1c953e9e25d8445862211127d2c7d5067d3e8e732839a9f43080c01381708e731f6439c47e58fca)) (q (ReplayFast.packedGroup 6 0x16941fc83a8a42312ac331520f8dee00ca140c02b050205c2906c55b02dd482e0c480110042152c2ad908302a621b4904c16f05da0a5444951238aa2054a1e9c0210022448c14f829907a6054a891c0491e0e448a903c6a90d5a149c27a86d50d31481617b85230251480e27a86aa828f00040a3816c9deb107c77a83d4a403071c0018007240205b27e0c5611f81480629c8150a3ff1aac31141bb83aa06ea8fec1c9039607640ea8201061147ee0c5854b0006001c0a881bd210506ee0ec855b0316152c0dd908302d600041728153052a0c228eec1db23b917be20d85ef038e075478251f98a96155c77751dd838e07248ac91dca3ef145434686d0a3eb16b417a82eb225147ce25a84b1066147c62d682ed05ca44a28f7c2f10da147b62e991eb8bba08c47824f55803215447aa83ab21ae12bc28984f1083214ca8f4c5ad237e1d6c1a68351234714448d151e7876a0c6a8f2c51d219d477600a81db1eb6474c8ee8154a3c707ac0e351dd858a47728f0c5a7038d3fc61da8ff1063d477e2d6912b038e0b9c8eec22d0611476e0aa829d02a14766008819b02a1475e008819b02a547561b2831aa3a7076c00a8f5b053a05528e8c51d0251473e0598032a39b00440c491c6a397009c2b0821102e1472627c8532a38f05441668152a38b124c07851c38316156c0a8800102dd47060178350a37f017c1d451bd858a05528ddc86d03120f4e29c816e879f0f4c29783ce9fb300447ec51b9808604028dbc51f0da546d61ad831aa3670a8c07551b1804206440b450d38ace434a8d7d1890ae946b628985190889466e02d8203004e169c2b0919b1c9546ae26b8444a353072c16381c6a34f07d411d823702da001c0e351a58b4e15842ee51a389523d3a8d0c3df0735467e1e083690a65467602f85ad0ace00bc894919b82da46660e3919785ca465614b9190a327072c8c881c68e0b0f7c1cd8705012d461e2d382050ac2464c76785a7040a15848c9918705de04a28c9c5210a461772895c5ad2255464611982c706111a0e2638682a31f114c18e518d82da05a429f82e503950d0e1a18404826f04e409b802100220624024518b827204cc10180a480fb158c03e45ef8836172c11885eea3131dbc3d85187840a15840e5800702e1461625391838a3214ca8c0c55d0d821922859c27f216619327e0c5d50bba3f040b6517f80021dac37c8e33067e00d40af846f01ea097c078517d89ae0eaa03ac23500e945ee719876b067e18c40af517980aa02ec0078faf22ef02048bac2d3023545ce2558668a2e3168c8b7c555204d45b62458440a2d7146c17886470da1210e2d681cb038e0b1c11a81e8905312e415381009047208c03280691051208e4218067104545a611e80d0a21b05f42ba910d02bd459e25c84ad0c99459625484b701e1458e12a824080fb00b403e51618a3a3b3a8afc4b90cd545762a5814ea2b7135c221515980ae071c17381c8a2af13cc27c8442a2ab021c0408235019d42be2d28059078a0ea20c9c19304e205ba449c893215d022644980889ff7224c7fd5071912641c2820c89320813d3e4498f4e8f23224c3c84ef991263be23c6c8930f1914ce44985328613224c18451539f0e0cf28a8c3af07ae0ea2206c40d0b8d453e37581428f931d943e4514d84921b9a795cf2b0639452e1eb833ca29306240b7514787861e7a8a2c3f30759136e21e84daa2871304741514182fa057288cc01902a1218e15581b890ab0c2c88c482790aa218c0478826a27f17e429b513d898e0aac75b513b8b3a131c2fa8e82a273046c0424faf801e3eba89bce8502813a061da8e80a26b3c042fc840ca1df00bc0b7463b8bf243bc31d51338eca0c72898c1cd0f7144be7478e8aa25b06e48118096a257017c0e4512980be072a893c05907860ea219cc46f06713d6e0ed8f5aa1bf437c3de51238042448a892c01d1d0d448e0088189009d21b6008886ca24300b41a6463b8d6218ea88fc5a70a8944763d487a09d6b3ad41cb511b82f6057288cc0190019445e1258140a22b074478651138be614da888ce5f0e75405e2d09016a21f05ec09f8eb902b9443675787b2a217097c1248242a02f405c1cb510980463c9a883c3590b71441632a863aa207165c29b5101807e029a87fc59b03693c7e78f831aa1fb1dbc19e47438e8606e27c8c5f31f2143ee0f9815ca1f317dc224843aa1ef008c1a750f583de05727ddcfbb036d43ce78b831c9c9f393c3a050f18c7a43be3e987a680fb124c1a8407380fa01ca2d9c5b30a6d43b678e813ea1d71e8c3d68574a1d30f6c2cc8eb39d660e5a873c0271d0d43960f78e3aa1c70624010816c9e8707447a14f9f86b23e7a870c7d50679437e37781b89f3f3e7c19e50dd853619a2065c007000603340658239009d3c2e2968529096612b478550db89fa0b2408e50d989e2137a86bc019065d435611885eca1a700bc0b850d18432086c017822d02dd433e1798128a19b011c1518100a19712bc25383488ae319542b84e6f848a090c154825f1cdd432605780a7045e0342863c4730681431613d8168a18711cc7f350c187b60e5a85fc4ad020142f606b80d5149d419e22390669f1707b47c550bb81a62dda85cc46f216f111c220506b848a3bc483790a920d6149c36a4fdd839a3f7285ac3d7068142ce3468246a143) (q (ReplayFast.packedGroup 6 0xea428884f309b94d0e1f783be9f9f01fc7e78086a6830a84335533f8b32403209cc36502714b2678b92c09e574b24572859f155d04e60bf8f2a826b04d409c807ea60b0d64982533d87ea1b4299dc4a708d94ce62ef8590a66f0ea428984dca66b09f40b5533382e60502998c2cd058a44aa997c17b06b205047d4833ea65b108c1e5532b8b3a4a2a931c25d0576498a994ca77264f034c52e532585da224a991c69b0c114c862cd87aaa63f0bd432543c585ca0c221dfc3bf07894c76172931ca36714e48d9531d85ce434a98dc2c9023546ce23b922108813a0e2638e82a3070eb493c918284df00ac13791b302dd4c4e184827126254c66293852908d94c5e297853108d94c56010816ea62706440b74a7194e229e41ed8a6ea6230c4c987c441088a13c4236530d87121642985c2f50da54c2627a86a6a60f08148d4530586b6236293ec3f1075a49f41d45303854a19aa980c27b048515f62be864ea5ff09f412152fd83de446a97dc2ab1c6145de8bb8082a5f30aa412252f786b60c7297ac1ef15614bce016837308fe0d3a978c0d514bd4bbe27884f907554bb62d0839aa5d7035c53552e9a17a2ba2973c0d714f94b9656b845314a94b8e02c83e5077e0ea2970c47b08811f561ac831d0faa422296fc35b1c794b7615d8244a5b705e4807815d23c707348f152d9a25211128bec4d722fa46168c283aca5af12c422052d589e214ca969c7ab04be3abc0af52d180460ddc1a752cf892611ae016834e88d311ac2968468a59b1dbc3b283928c0f05043038574a59710b418e52c98b3a168455e52c786b243ca962c17b06b23caa03ec3f100f90f161e28532a57f468c1d6529984da090a737c1d703f2071a31dc1ef1cdd0a4e2cb863a825f04bc14945938262164a3a1c59f0e8502262ac8088a433016494c43d383120f4a8efc55f243146562a79194a33f017c8ef4fd786ce467a421c05f108518262f986088c8317cc7eb4229882e190205ac22901694a8e2d18ed4a31b08048c6519da33a434a950c55725454a0e2ab92a0a4d7009c94141a98a9e49aa0d3c1a9060e069a927c5a7249d3c562d18f14a4b70df492d524d80ba4932930c05924c1466e8cd91ca8327155c0c9517d8b5245f28ddc0212375470e2a591c2a317016c8c551a5840a46921f4c55f07d11e4e0118792a56b16b495f474d80561d3293fc2eb2569118e2588462a473016c93f413380ba04ca8e0c5672381482e2ac9238a3ef04dc905515f854e457a8f9c30b23e545a62149168a2530bac8fb50cd8b5a44a225bc4b72199435e2a890d6a06700ac81952c3a2f615d2960c36506394afe02f83aaa57b0b5427d86aa9e330c3478c52bb8a9e096c0a747c3858a0972320c52f0a621064197832d0a9a119a2f0c3e103e63d7a05ac415016a1f0c2f044e38bf21902270c4e30a4e138295cc561005607f40b8474d8aca0a1c0b8471184fe090a133c22b042903e607c82670e9a1c4295bc53f0a720ef4197841907514ad634687158a2a1b4a149c4a505261c52959c05d08160e92958c05907554abe0e88720a1cb166c87251358b2e44d2956c48b08894aae2438444a5530fe492c52a7a0ee171a2f0c2290bc1164e11484150b2519063588640a54b117c22152a38a8e19642c452a18a8e19642c5529f87be07c480b47838f06115294ec5ab0d2d1d563aa874d04c91e2e3cb878b08e94a6e015816ea5330f0c00b91270756486c77c832ea52f034c06b8b2aa52b0bd42e8821d0aca1b52949c4f7023545d627b9174a5230abc122528f83a204fa946cb5101a62fa2945c3591ffd4a26096813100d54a1e14f928589660402941c20302d94a062d385d6a37f07c42cd85c48c2716b48df44638542184c3354235846a0342230c46108c614ca93fc5a70416072a93ecf13234642b293dc34f08320d428a7c535229d49e61d58417075949de1298244a4eb004c1965273860a49c618082bca4df1eb439150f786da43da936c59b0a6d49ae12b8622a4d300447295267840e07dc1844fc9802e3f22932c24524c70a54123526187860e9a71fc5290a560d4471f834aa4bf16a48364f5587420e741d18f54a32b0b940aa91951e6549761ed8fe71cca390a8c2c41722ae11148c2844287270c6c1c9833ca4b7115c37252598b4a0eb2198c30b066139560078e54a4af155c7f952558ab20dac2a4858ca4a7165c3974f158d823c52928c2571e65493e2b082050bad04ce09c8133249b00a41f980a69d733ae409f524b8cb21872924c0091da93b9637085a11dc9491e2a386590b1d491672f8e85063a03840a052438d161b4a920c2b10d2548fe14c816ea47b0a7414a816ea477114c26dc3650caa0c7490e8574815b13c428884da815702ac00380aca4730ddc011834c83cf090c162824683c7078c18281e69d130f8474450c18b32430291bc311061a0c3c28c84050a62125291ac4a9092948ce1d883b30f2d48c614b822d02c606aa917c01f01e548ae9158247245b0ba40949229890a48a2915c2ef01ce04a4914c5170889489e1e1887aa44b14fc911c17102de090c12382e7045a0a7412a8308a44312bc253834ea43f149c297840883bf13dc26e41dd83ba077c184464785e2146c32386d4a43b1d943d8521b80ba0fcc1d4521986a2175c2ec85a322d5485e2f890851e0948562b28544a427) (ReplayFast.packedGroup 6 0x13f408d414783aa480429f853b028d431601590c4a8ab08f40665453856a0aec368520183aa07d490054518002095c1219195a32a0912922c6f702f2491401a544f888200042a691a28cc712d4331409d8102107404e9154a89b00b423f810101d5461629f91850755512e2539182a89313c425385110a65468e8d18efaa88f0ed41cc5445852a0a6c30e51a38666468c22154438a2a1112a20c5130a6550fe28c8408a3933bec19784a7239142161b790850b1150f61e1832ea87734340f98ca299cb07b40f88ce49d6307bc7589320a62715949894137804204da9a1c0592685164e36e8592811300b4044413580ae04d29dcd3ad2771306e1c78c1aa77b0c3c9de53cd80424f321b9c55906e545262b29148a6eb017c9ba517d8b5245f21e9c30707a544162f99104800b152c002524b8a8e492a3aec59f0eb94d861888eeea6a715849a953078b4e4c1a431c59f10c54bce2d593609cdf015c73747eb80261faa971c55925e54b462d292e2a59f1564968519b8ac64b3a8c5d19b004e462aa1cc00f017600740265437861e00a438b4aff83de2bfa389c30f0e2539b61868e6ca86b016493e5433840a15840b654318b4236722f7c5ef0ba907e60fc8308a85f08ec90b42d584660b540f2542d9ef64b02a15c3d5074d50a6593801111d5509e0bd90eca62b0fc47895099884a42620a3c14f028e05428ccc02723164662841c54b210506562ad81952629477602b91dca84b01c40265423833e00440a9542180b607228ccc05b233100160028009210504ce02e83f3005204ca386c30f0e193ec61f98fb0a55f166c957541f86b2396a09ac5ab026950762d0859b1b3d4dee1ac918da3c61dbc3b2937a8dcf07343734137a39a04dc0c4886d03aa4632999c2492665506e2cd8db2a8330d640bd8f44a41b062c90654158842505236cc6d70db219fa8c6d18d0611505e2c79415847617b2a09cb030b322b92899c3592266478aa08c5a51da9420e2ad9082a81f167c68d51e38e521cd48f1540d8aae3e72a05d40b1b7a166c691540b8b3e165c68e54099d5e478a33ec6b10cf9306e60d859d187d501e3d88574a80b130c1cd54038a361b32a00c1ed15d54ffe17b86d4a7bf165c9ef53b9a77234a29fec3b513c54fee5f581ef18654fe6659859719594fde67b859719e14fd69fa8d3b0b2e34da9fac59f0b36380a9f9d3f31a4a167469d53f38b3e16846e74e1d8b3e166c70e53f19a62165c69553efa7da39a46a44ddb9bb616742cc8e1c9bb7377c2cb8ddaa7db167c2d08dde983716642cb8c1aa7d724442cb890aa7d307c40dc537784924ddc31053e78f7a171a9f2c4c319bd41de83b85fd0bf635529f1cc450bf64eea9f0c51b0da50dce1b9865f0b1104ce1a6813306a146de8db86489f8f194c7e353df8f4e1f4c27153cd826e4f329eec3af074d4afe32c8620826704cc1f992bf24354f6e0f582a921994f6625d83a69cbb07bc72e53d783b605523a9c7530e954f5632c8648a7a716ac0e553d1898e0e6295ec621257a18729e7cdcf0bf237329e6d1cd21c60624436816f02a608ac176923d061148261ff920aa107420c0c58153241205429e5d23d11254f2617586d4826b47740ed8134a78f096c0aa53c58c46186c9e1c2a122e54e9e2d493a6a7834bbc21f527d8b4a49f29dfc35306954ef62d48544a77730942fc8c26a0ef34e42fc8d3a8b8b14d40f78e3120ee171236dc24b0c8104be36d812e859314e4249864e822f0b2408b53b98b36376a8f5c1cd23d54ede2cc87aaa76b14cc820845d087d4ece1fe83eb0a653cb63b28e731e5a0c6a1b1c36308a20c729d8c599275f0f7c73d53ad8b3216846a153ab8b3214da989c1f52625478e0bd91e2a627080498953a98c2a1a4a9d3d34309aa133c9a54eb982f607bc75c5343875a4d0c1d553a585da08528dbc64f05e246da9d1cb650a922e629d0c23d047601329cfc29b0cd53e8e1ee8fa30f3947ae1d78fae8bcf3c548f585e70be14e762cc8ba2a7374e742a5939aa73b2f042a38bc6a737153c6164e619cc221e29ccc5090f154e5e4e189091f5e29da3c2c78508a94e565d2854717314e4e8a58e7ea7234e446bc85491be14e462a3854d1ae54e3e614854718694e360bd928ea7172cbc2a88b649d733ae488d42d3822e0b2416981c8a7130124783804ea703112c9c05387889611245d25385846e3c129c1c44b089226ba9c0c44916ad3b7e76f833ca6ff097c8e5537d83560532870c35b21c132562cf8c94a6f70cf48a88878a6f3116421f53778ca615d29bac53b0a720fe491c820b075a1a342ee53739a16166c6c351e3827e478c88d537182e20a5c0b6536fa6de2da42a48b9ca6df151c2a68b62a29309f48a4536d817601fa935c249028146d629d853923d9466629d853904063e8493591991c95438687091b4a6d705ec88b460782fe181a9b4c35b06794d9e1ad918ea6cb1cac88b536388a637e29b0c2bb03914d7e293852f08054d762cd8d34a6b70d6c3f2535982f605fc49453579b66166c68d51eb8a7614e436091eb1e294d5678681cd1f5d481e903906ea6a708140b85351894e1192280c07f0106140408d534f8a26436205ac0b50ae54d360bd817911b14d2e02c83bf0a660f8c1d451098a7a44223e4c7c90c154d2629d82b5048e0bb40e55347855e0b340e45345875a)))) (q (q (ReplayFast.packedGroup 6 0x547e0e889e29833306461184c1188554764e181d117d51e5e3c28796aa3734a41da8d0aaa332ea48c3c0d3187109be102918b230e15840e591e102da0a041379190aa2f144c71f55158ace470493d85130a653ba60058ee8a00f144c2788457269614cc77c9006a9f303b407984b329f1544e0e88142aa23111c23794acaa1f1564779848901124d3aa86c5ab0b4e1b4a897c597225d519e2cb83df28ce0e6a3a1c5f90d620aac0f78742aa170aac3a14191831a06441845509882e0de419755078a320cbc20b91c8a69f11049a78444a7c7117c8d14ffb8a920cbc1e38ffaa7774f8c2fe93baaa0b129c24a5503898239eaa80c1ed225952865f280d71a2d52362d48132887f12ec21f51a3a3461102a40cead02b93c5620c84251e2951a62678532a32f05f426d433986721102448c891232d22a644888a8a8a32244a2852239122488a8d1c89123454f2e44893ca83f322440fc51c991224722a27c8912941435644890d4a30722448c154499122513a8c2c89123094c9644893249eab22447aa5435912252029dac89128910f1644883c4a66b224499a53b3912251a298dc891263500164488004a107224484151dd91224772989c89126254e9e44893b4a69722449d9534391224e9a96ac891268545f6448917c877f22441df52a991224d2a93ec8912869499e448927c88c322442305219912248620eec89103b947f644891fca44b224493351e9912248920ddc8910375464e4489192a33f22448cf5191912246427ebc8911fad46ce44891e8a33b22448ce48939122224a044c89101113fee4488ffaa0e322448385041912241027a7c8911e9d1e4644887909e9322447a44ef991223be23c6c8910f1914ce448853286132244184466ba1520912307c02d112214e41a8851324f611048d992d484e7183c258915f0cd609cc078457f8a7200ac143816f0c9e15fc152860f096219aa83cc3bd20f23b1600183a8864f2244193907920223b1400392a8a0f30d9c1de83a9065e001c83c52a9a8920eb2193c003064e0ea27f8c05d255108d603d82349e2314d47f840cd819a3c44a4654ff84fe48baa7ec0ed29f30a6408054419122004c1b6848906960d3c29c94f91df61f9c8ab841708ae5102a7dc30b0a9a4852762c5591d8953e629c8345065d44662a89118a9ef004c38b54f58ab23fcaa79c3db1c854116822833c9e47004479154f183a206d275ac5a11d6949ae395926aa427017490946eb83a21bac94747b983a21ee2a77c3dd21f91b861da86e09d333a643cd54ed85523df2a75c20523c153a6154914e80d7040c03554e7a22a074437554e58576091aa71ce85222d53861d790d6a9bf05e4755ceab02bd22862d38ff4912322840698890a9bb05e40a0484580023bea39bc73702c120ae009871280cb2114032882aa9b707448a754d98eea1dec71994d78dde4182a61d4c31d7d535619384429da30254768815ca9a705e40ae46e586d61b92347c68f204d53461a98f44a99f117c8b654cd8aba192c2e48588a99707c489a4f6187be07c47b054c98316156c0b554c78b4206d2a62c79b298738d480154c1861a3ba2805c59b2015393e72781b4a97f4be40db54bd83da443aa5dc3e106811c5e1878716a97307b40ae4ed9861a3b6280bc1ef07b6405a8e2c02d2389508e2a594228e2f007438b54b785d60af2a5ac4f908cd52ce1278242a96315242c751f3a3e619a2a57c16504854c6e821817105e60c2227ec4fd263552b61ac8e3ca9570ed4731545b85d2516a99ac01919d646440aa503b8aca4cd2354c6a90d5a133481d54a980ba02baa53c66922e64b5a8efc3e10b8d410e0b7822d02e107f601781fd02da08ec8ef46df8d52480c9a386aa8dab1b5436f9042a8d712b425984409c5738aca3594a589564d02a51c23901a13c8e2a58f22a943129c27d8532a93f168c816549d85da0b9c123549b85de03c2a4cc02501e1525e00f80eaa92b52546d784c71811525626184c11829524e11785d89e673ccc356549188460f52a47c55102a1523611781c6a8ab10a4a2a548b86223a520e1c05703b6070a8cac1d5032e0542454c2572329223645480d511194d1e22e8442878b0a541e252238a8200249115325852a4bcc9928ecaa52314ec02b9347252152261078280a90f0a1c94d523b82fa48eaa42c0db0069465e121824502a6465c0aa54838a920de42c6548189e214542994ebd82f23af2104c5ab0d3107e610481f897ef2fdca4084c3098a35c2a40cd7d098e35925fbcc0517f213045fb547f8b4e15848d385d4a89716b402f82b50402072a9f2c02b01d5448e99d844299d700648914cd384ea05a25e9cbd319d62f542638cd297a74f9426284c117a54f969f28be0a1ab4bbca254f55873a3d5486c8f4c8b97106c2e590d4873b13cc1ce84dea8fb000c0e3547b80be16b40e35479849e4a62a3bc4f309bd51d612b854f029d51ce13f8650a8e345b4245827f0e2251be917946da50e03baa2fd45f09c15186134802b28c2090a0a3c1f5028d51ae13e85650ca151a6016927ca8cf1dd4a32c7b51e01518e5e486b11789427e84f8cb91982113459c509fa8c6427c59e546388a6112c673546184d60a7c075545f89ba13cc309545d8bba17642aa8f04a8b70bbc1234147830a051aa2cc02702d1515e12982af0481140e281811ca403) (ReplayFast.packedGroup 6 0xa4856477d8a5616943be55f18ece1cac3af8e332b73057c78dd10b02811e6e9b38f1b222d1ba60f686e90f35058e11682ed02c6085aa92c02f0ace05b2841d1192b32431232dc02b21050dce87a8e3521fd0a962ac836b0a9216241b9865b09620a92a70c36b2b714f8e1a994e0a70f19d42e352038cf2171a48bc0030f1315349f1428f82f205fc59f40f781c20a3c22a80f70f111afe26e83a48a17142c35f40a1861a0c3c05084048daf035c58b46bf8dae1afa3bec3f523d91aee48b8c7102fa3122292c8f12a4a238a25cd38701d90a9e25c82a70cd10eee274849f0a4a1df41dd45ed82f205ec49d44298d0e480a171c2e30d7508f6214823d1e0a15542f655ef8032420aaf6c02b26cb09ecaed4e679cce0e523e5c24b0c8205ec9b287caabd716a41d255e98eea1dac7f34ffb802e3feaaf3c3eb00520d9c1a555e58a66410483155e3877a14caaf0c359231d55f62d49127287a3a7420c957cabbf05ec78e464d848e193c326855d24fd20a600082872b5908ee41480f08347196429d853f2542163c11d81a2a76b17f43d04351874a4ed41a855dd89a2418aaedd537048550ae268852b0a4e111428c942aa0f30f8c83c55d989ae1f9a91ec64f0c960bac9f05043a08605c491e9502ab970b140178567263a410cae555d7860e3fdc29f853b1ff208ec2c755d580ba45f2ae9c489005a5746a7c8440928317d44a055cf888a110cae6c48122eb116c299511d8be644743204083810245d404155cba47a0c22a93c6872a4d572647380d311fd571e36a8690ab8b034c47355c38a761882ae0c5390c4156fe20c8427014d56f629c864f0c22090aaddc5f3128142de1ac90b71fd156e62a4834f069a54242a49586a883008ca2054d58a9a117c19594d51df556de85c833eab6b11ec07f80f0ab673a741e180592b6314ec1d4548f8b3a523aad7c0251d0d56b607888290c9d56ae27c8532ab5316741ee948eab4f156481355a58486091415495a384be530aad0c95f0b4224f27e0c51109bd083e1078fc105e205c20b5c565030e09c40b5508986b24222703c30903ba06640a84e059c52381c2fc8e049c5317f42fd8e289b2b56846ca85fd1af156862fa85f71af9567e0698b4eab3b29540698a6eab37034c5a454b384d252caaccc24f1125565e28b959709ba138402e80a309e60ea28d0c59923411c162cc8704ab2f145c867473f823e1cfa8a2c05d2289565600095938ac6121c921c44508820d4493d851309e2488429945cd8ac60d44328851f05d6173492155918bf2440aac7c487261d56360158168a68701649a143c5858a0f12ac5c8ff17ca0d845f4558983aa0c2417582f50395561e28c91c8ab0b152400992cf20123ce490584a709f21464a8485328dcb0dac2ac8549090e0d3c1a480010dca401c2224eed8a960014776558380b245f2ac0c2e502aa054c14b9190a7ab155c9ea557f891e0fbc1a5557d8b52118419084d5075555ee0fd8168842b0bf41828214aaf30f7419e5577857644ae122912b048d55d62218441099611e42995153a0160f848a950eb8be61954875557383a2531aab8c55f07e246ca87fc1ef21fd55be1ef859923e30ed41cb512b852a433489591f1112555b611f906e9d07167474150ef8ace43ba73bc3b51ced164e1ac87350ede3a242c9556b891646aa603cc0700b226f2a51c71f294602ba847c35b12113f6e7ed8359211d3f6e7ed8c0aaad3017c8be5567aabe14daab2c3dd0dd9558e1b2817f028249bc2ba556187be44d278ecf1d0281557e3b78765067e42de23790b7063955762378fa4aab70f747cf555987b643f49d54f2f875e0d940bf8f2ea2a31dbc3b2833d22a20c6aaabc3592aad164e39a872d0ede1bec3b28799067a0cfc019803506360c742ba85730a1212942748592aaaf0d944aa555583e2391a2bfc48b0afe45b205fc0bf0101183e244860ea65b455c996460ba23a182aaa9c48b09122dea7d2c3591f4a21e2aa8c53706c240aaaa7c15d012200ca307c60f08894ea629d823f27513bde28980011dee0cb420c84052a9b11042658790a1ab111486a8442aa9748aca38554984f6434a83dc5dd06a21abc83d4039884e00e4067531380424c4a823c2b7208e1a62aa3c0070002021a204c5130811400617a86d09d270c0436843a7874a0e9c29d800306650a962a486e51d26495400082a51fee4002a49c4a90a653f5629a8fd4915322a483f4e3f858e0c2415c81e48dc716043714719847a524a07bc71901ed0ff61c283fd1c7d551628b8128aa8754745e15541820214cc14c851901e554fe27c953d883e14ca11ac423046954ee25c82a70ccd54e663e8d1b1dff07445084ce5882e3bfa350c4830889139e27386a095432a846728ca8aa6f05c4821923d048e540e16282e70611488e2ad802b04f6151c8f492230a89450e2fe9142a91f17f4a8153cb803200bc2b3816d21de33aca4782ed279554d68da8332aa67115c2994ff98a7614fc7fc553187b607bc75b552f8bf63c94844552d82c238d4a63544988be5122a51c41d29453b461f081f31da154ae2af8ef2aa5310642995527887a188a591cb2302fa2cb2a92c17b11c9548e06b88eeaa43147424a503f895e40faa4dc41701054e1ea4d8128a6c7035c587444d889a54849c39362889b35d46c4844d16c954865b29387171d)) (q (ReplayFast.packedGroup 6 0x100c977954d08854bbe97784af0a6507de0fb82071126540ca1053a1855e5a6a940c23728fa4e8228fc53b0a721754940851f0da15a6e16681c4ad33034c4d741a1ac9e0682524c5f50bf22922b4bc1f5055e0c22b4ac519014d48860179220ad271cac757817b24d73c6c7d64607a21a15d412f87b324d6090a26dc7991d0a0d940bf860709b556e63d087ab1d0a3abcadc56918bf216743d5568f89a2132ca998440859309fc164568d82f607b4397568ba8fe5a267d48fe0a35f05fc1b091af1fc15a1e06b89c2ad0b017c86a56838a763f4434856818f56391c0ac965eacff17d42cf87a0acfb034c4d5567b8a7a00447c6567984be43b2b3bd46b261d4caeb2f8770a38b17d4995515f9356034c4e142c9a38a457c164567588ba14cab39c4471c790a6e2218547048a10a414d543586b257c418e4f0782f6597caf885c98ee242da117d6012c8902660038003009e012404c822f1e0d0e0622084450aae0c442a38f3d27aa193c32c84590b9250d41c08588ac4f0bf418282b12c4e1a542d186d49fa31aa41688fd0acdb09f4b368ed700124d4a0c6c18d27bd59c68c982b51c9559be2378412acdb081429d827d20764d4c1218247053a001c15a9192acd70f847c49276acd317e42cf964889cb0f743db44c989ca1322b33c46f1fa5599681a92a508de12ec7d1566381aa26a2b30c4d72555113e227835706394e560bc965e8f8307443e0500f8e521cd496d4ea9855244aa049c00f1e6901ae0e880b3201e07b439187291d521c040358092a71f4e549c7565f9d5e1cacadc539581a64e52b2ec02b04f6595ab2dc1432cb3092498044f7823213dc9a34643804e410a14dc4410486187c14d8643294d184629e85390e2209fc308532384924c8cab656578a72576ab2ac025015d46e615191b8aca7010ca4b5651853e0402b27c297053a090ab26c5f92641592e14c829f0485592674790029e6b0c3c79a51cf86ca473a75bc3df03e23adab23c0251cf943c632a85f321e107f61f881fc8c231b0476692a30c22192ab22cfd1048609a41845627848e1a5c12282d1052a0c22adbd2ef095e56d61fb8532834306841845465855651923c3c5a90f0d0da61b48477069d56260be90f4ab0f0f0c909557f87ea14ca811d023012955f66fc85f51bf948fe151923e87930f2419654098e565022a0ac58f282a1622a0bd4170b1150eea1d9627153550eea1d81ed03e232fa86ec4cb0a651c5632985908c9f19649ea864f05e21c5230ec61d0c4612c486e557ba5fe54de13e9536a89b00b4a2680f2aa7f0d840be92c38f5a4b0aa8ac1791e3954262f28f3ea7d313cc7a384de868714641a14a8b931a07445454795845608bc28043fd8ae20c843ca802907f94886278922127d14a0e32c85470aae4a0c2c78425070953360178567002643dc1b694892b0e0d32a44c22920250c5e1ac95b7062d51fe0bf81408c231844a5243fd8a560ff2a36c53b299903e614580f8a87b51b4121463f8be618fa11ac5a70469504602c957c9cd7166473540f7894603da107c561041d4ffe0ec9588a28716748a14e2b84fa38aa04ec00701394f061f893c08cfb165c33e4ed98b523b629f4c02f2a293d562898f54a66b154499a41fd8ac207f2050c5210141143e00f95b485c7143c1714e298bee38a29efc0272af54f36016957ea4ef166c9f44ce589e633928cac5492a1145261879410a15b07d4a3f4f91802e50f21cec513073939be00891949cbb0abc93b4135802a04d235ec011279919c601091488b6b0ffc8564429859610a22b8c4af2a7d148e2b094888a1b148c9ff44eb8b4e39ba24fc59b1cb9104e2fc93de85c317cc7c886410caa15c430491050aea104c27582e1093e0d043d085b50a1a19c435e52bf8cb2151c30d82d1257d590e327851b0c9541960f1823320c9590699086ef201558fe18481dd03324462a36c01f004a1104915946cac7b00ac13d80f081971c5c187800d0096016406554e18ab25382b1dc4ab0a6558e62d691268cc31984184446b8abe11aab1bc42307a20f2c03b8efaac6b2a3c0e88990ac67146428d85dcac63074455a562f933a034c4db562d8a32146c2e9447d8a3214cc23e8402ac4f589c564562b8952109c2995629895a03aab13c1ef15552a7654e81ef155958962d090ea9c9f16847275611814e1004b08562381aa25a2b10c4492959587e25980f0ac3b0c1410b561b82f258660e88372ac2f2cbc0e889aa845b08b410b561597ca11cc5f35613a0821112b08c3ed0a65583e7478facac1b145c76753c98a364f22591c6970a2a1a4a292c2e711250a3e292828f16450f3629685310799252635d894902f6248aa65c3e129953dd61f08f74ac17158c2438348a05740ac89f560984fe3da4245927f2c09581e97f827d0aca54dab02c243088a110432686510aae118ab01c6c1296d4c96a72927ba64a4b722e6c02d061a09fc7b485630b9a1512141c02d24f509c61418271061158061288255061157fe0078e6cabfb2cbc0698bc2abf716a426b83a48cfb17e433e46858d0a3fcaafcc59717514f062b1805f0b5a121c8d591b72bee132c9e055f787de0f8c29984b12ae957d602e802924cd51962cb93e903e2519439e55f3861207740cb814ca533094494c42b985720c2287ec36121fa44fa11ac20b00b6071c11a80a8a15b) (q (ReplayFast.packedGroup 6 0x13e4a9951ff81a219a418182a123fd0346ae092670c3500f611c842300ee00f406852f3804a02a296ac02906954a560148e7ca4fb115c2f85275a28a3ec629f8fb0a4cf0b443555259859a07928dbc5632bee46da7dac0131f690e0e20f8382a3db007c0275013894e45d21d3c47709020f0480992590a760e9a809c47707c657342f88442874f120423b83c124b214fc1d3836723da404a1d3c48108ee0f04ae685f1074d496683c85f10749490651481d11915467e00b8f34a3234644895456f8a4e14ac29485110a324b542b75191ac9e0abc15a9191233d4886a258308a42f13d430d51ed80020cba89cc54d278a13d495243c98a663f241e4854907150f2600b845b079108ce182823322713f2622d8fc8a25314bc2989128a3ab015c979512988ce40f61b38efb0656000481e512185423fda836c3670046405493a8539207b105c8094f97a0da4f2481e4f1f8782116cafd9529065d3b161938ec49e1f153400b94109da71d043808e5687830f04af14ec5890e4f22749c5110a320e92591c32b066610647624b11a43613cc8a24949875e450a1bdc37b065d1bfe93194e505a255b2320d26305760c1416893a124822c8c91c92948af717cc3d087a90c82111c8d14507abd24302090c5a103da54b480194c31da60b0439a82dd1ce64bb42838120891f159c220922108890fc62b292ab090e4884220407d9d5e535a031c5a50abe0fc4016912100fa1bfc0318f0f091e10944a4857b1f2d25262af92171d2647b235fc0d716211aee4a486bb2c5a05fc65d461f8bfa2ed227fc0d718090c9e1f8855f0b4a3c7c92c83a5000e0d3498a84a9064e13e4a9b432787e23c7c3ad86bf00c64ecc03e907707e2157c78f9259000e0d3498a84a90b4a0e9420f8353075e01643ad83270d7e018c933807d091e54dc37f882109fe49f42c0857b23aa44a4645861f049254f29d9c32707e23c7c3ad92590d7e157c003834d06a616941d28063075e0c6c3b288450a6d4d06acf8be6a36b034c5cb4fd781a62e5278fcf1f00c64ecc35f8007262a144426e852f07e2157c1a6805f00b2499c2d28fd700fa49f48ea854b236a3a4c90b527d8b0a50ba8eac151238e52d2894cc8b1a6a21145148dfd183e37e415594e7171d3c7e78f83f10abe4ecc003834d064e0c4c2d2830f00fa1bfc2a2857b0aa5437612382432c064d043254fd780fa1bfa78fcf1f0d7e4ecc0318007262a144426e852f00be0fc42af85a523da45ac121824704aa580c8944f1f8abe3bd62d2830f204d21166fe859f1a691d667bd91d48dff018c1f8855f0b4a175c3ac884520010c9e19386bf87e254aa2f8c4d121b90c9e1f885a51dea0e9403183a9000e4c5428886bf09e214bc03e86ff07e216941d283a9000e4c54288855f069a018c93383272a6a400436885d7060217c277ac3f10abe3c3c1f8855f22423bd46ba4821904247b277ac55f064e3f5c28d877c9043400436885d70602428a37fcb6101a62fe2267c90501a623ba031c02d00c50fa62fd85f3172501962fb8bb080c70194ab883e900c6035469a43e980ca0c8e58c81fd81ae2e3a032d27d07e2456c1f495fa80c749f4187855f0b4a0c8c8af8ef52ae23b040f1878707e20d3498a84a92bea07f41d795fb074a13542679351023214ccb15837100c60194225896b183e2ba405981111041018e0e880630896322a0fed27d061e157c2d283231d8255c40fe80d32a8507f6187855f0b4a0c8c2a2927d07e20d341a98ef506361d9c39587610dfe17fc9c7915f1d8245c472b8bc31e3e1efc9c6824902e62f64877820f03fa591277ac3f10abe0d3419185a524fa1e1c98a84a91dea0dc42b784cf268e0d4277ac3f10abe0d34187832322e249f43c38ef52bf60d469c58d74864749f4191835122b63b629c5c0d701aa2c429b1c0d516913b8e06a93629db35a843b1cc1f0bcf034c5c7456f8a660f5428883a486470fc42af834d262a12a42d28ed90ade41e419191ed074a1b0ca34456f87e2157c1a69315095215bc8ad8ee32bf515be1f8855f069a3b64b1885e702764c5423783530b4a1d8c9c5856f1bf65a8e06b8c368adf0c6c3af96a11bf215bc6f656a181aa5a7e06b8b189e2b035458f456f8f9e1eb432a91050ade1abc2ef87588ec7157c76c963102760fc41a69315095211bc1a985a5075e0e9425d84d5099e14cc2128f150eb21abc3b1563596d6034c6014763889a4e2c18e875f0ec61f3c3bf96351bf237b48828dfaac6b43e421d85fb1c3d4e2e9c580d51ae958c62a98ed8963b035458e5359a6b20502b16c1790d7515ce0be8572aa7b3c7c0e88a28931758d44c59631150554de8908f0f091e54f21f4c55f069a0c842af834d083e54da1a8c3f10abe169419383e906a254de27c83d4a4cf000c0009266908b0fc42d2962d0a2a4c540039258864f0fc41b58549064e211480854bf8b4a3fd2a5acf0903ca08dc2eb43278b4a0fc41934e3783de38dc87f4f21830a061c1844ed186d616d2427c27b23d120c60598ed0904b0c7c790876104923914a5f4069800e54da033cefb296a0cba031c063104a019c427406380c601a4418569d80ba484c7f883f909e6595409284dcaa9b14ecaa68246ad3714ec15b8247048a0bc4aa6d3a92151540e239879c881b1664206547d8be63812a10d15f076a0e52977c53b235a) (ReplayFast.packedGroup 6 0x1bb67d48beb181a4cbc61a85a30be6444caaf87a31c661f3c376816107ae0cdc7e1546d84be51b460f4a7194e23bbaa36c547209a4d849d68beb265f303461983db1d6207bc7b8c1611ebe1cc43198f7094e3002c93d434f805255c41a743ff986e0ffc5388bd89d6b3d645ea4a71982e3ad45388bc30bf653941218fa904921eac3958e8d185129c675a8b0b17fa17ec60b94e50486091c12482b71f521e8c3d587a11c661cac3778e5f29ba05040a181732a8629c4a368c3520c23e64484914f14ed29c660b8fa9049258045388c0c9f5316845f54a7188e63ea42a385fb182e54bc3d187ab2b720d4c3b5872b02e61634a818fe70682050c11885e507ae550c4858e7f14e13ad65fe8eb5182e2f0c99794e517d64794a43532f982e3ad45e1946d290e307c96cc243048e092412894a725b230349978c28a61705ecaf888789d6b305c75a8bc2a29f0d4ca1c4eb59d6a0c4460f4eb5a9ca3ad45f5914f23cb17cc61a514f8b421e8c3d58e330e561bbc121824704920aa4830860529ba29dcaa1907b9caa242275ac11b28d91a3e1218247049253a208dd07b22e2539460f8c0d1866090c123962b03de0f6c124825505521a3c08d8ebd1d6a453c222844312120ebc0e69543094e021406295e4a0f7409c2ca91710f461dac83d91e5186541ee8b894e517ca2f9c5f682471fce1a3c82943ffa616522461b8bd9182e2f0c2fd94e50486091c12482a917d616843d187ab1c8e1f3c39581eb03de07b47468141185629d40ac85a307fe00a483d54b194ea270472a8906a9135a9460f54878b421e846148e852d5e090a9bbce8d162d4c2e61b8bfd182e4ddc427930b0bf651b42d08bd9186630d422487a31c8243cc7198e4506a616d48308a76a61716642fd930b28db53945f55377861a409c8b8884f186e30cc2fd85ab0b2a2fac985cbd923cb07bc842cf631c8d213e0448c1e8e9b05e47b245cb81d64794078448d8056213a138c5650c96590c985874c832719642a48565005e406c2e59085032612340c7827108c24afa2e5c02f202254942e59254845f3bc411742718aca09c4184931f21a5492e3d587a121e61cac3cc844726ee05028f6c565290d1a6e12282430c3a0aa434d867e8e4f004c2b1836d00461c9a3d7c01323da03fc0334727869e522424691c88d0b155c18586591e7a068ca5882ff052e0a74b21864b28da492c34286d28d17590c34542c989260b242e642e182821c8c3938e850ed61eb43e787af05c1462623983611fc2462485254e1805a5382b59c01911515ac61f081f329015abe1248e8cac4311ccb1056ad852e069290ecf99243a4292b55c011115158260bc87a30f4238cc74294c982be442ca6e46898aca0c448b682870afe111432885450a2a1a2486c51af8a963cea785d4b304f64c042928246809f1114785804e9e2f153c12b907f048a10a430e4ecb80b63b2a766cf1726cd1b062228441048e581428a927f0d8243621c0c31107023cf434493d48d4f1114220960904fe51c476686a69e1740fc987404f803e0c440278f0b261d3f1e8d78fc72d1549be015920ca377429493781408a4b062401091bb0a4a05a28e1d4c90a4a470ab54c55b2bd93ea67e28fa929b9543602d93248d17192c175868b2a1a52dab53c487090211dc2a6845f227240f4299542da85a3e3a7bdd2c11ef64502ab8d57106995a962449243805a490ab50d31921b1549e2a6845f254a40d431185112a4e13d426f55cf84f641fa820d0412b9d5916224911c9f033f9c1ed8f808c7f11cc31f563b88b254b2b18c4452a22110ab16c46f1fd158ae2669346a4a707cc929437b86f6404ab0ed6090889580e0109606abef11bc81a55f596162efa258c55d0d824604258822a9d470f6c0f78ea29dd34b7415d94e5264a16ac30b86191dd241baaf4c48920694b66312846f25b221daaf1c7711d5e1da43cc817d1f1e18ac2ba48778c6e18cc31488768133009c743818d0322004c7c6830928b20a7c04c411facd644b4237811f0fc112ce25984af009556ae20b95aaa6a310f49a855cd8a2258eaa49c511292556d6a078d22ab6305e4738557f87b63a02abac8c312960ed44af557188ee4d2aa9ec1d11c6d54de69781ef1bc53ab6756815eaa6b11ec29943bb866e0eec21d4ea386c23a8c8a0553384fa159401595daaa530744374539fab362f8a984cc0522eb034c5b6503981aa2c3a789cb4f0fce2d2a630cc610fce3172353d22921b119263539309207108ae324939f0ca10786115821705fa0782281c02d09120d2c3f383670a2e45d4220429982020a6475343fb87f63c4a16bc2d70a0541e61b383e320f2539ca94552daaea1344221552b85ce587415e527180b2020a930d27124b10e962d283a523070f94abf479180b21e4493e8083084e1074ad8832e8f23115c22d8445230649843c895298a760cba977c32d0666106497742cd859a097418381e8a9fb0de419543e787ce56d2557caaf03e607c46534aaf953e07bc55752f58b624bd2a73c00100060ea429f834ca5eb2a840f992f4a9af1214012812529f12a7602e805f080e2a72a5ac5270a52119aa34c4cb20713a4e22d85f10a663a4c222542f8b4a0ea41d583e50be1504601694f90a2e1f9a9d9d5cd2c264d3c1a44fb19f62486a98ad4fd01e511ae2a88f5a881311ac20487e6a4cf))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c5f096910e5605fc88b8b0c865b305c5f0859d1f82590c81a404f97b2013c61b411b9e2a3092027c11b0e9e10ac27085fb1786013c60b92550876198c43386790b3a5a4426087a30f4e3abc3e7877f10ca004c7e5817b22860ebc58e80d521d62c4c1a984731fc60cb2432c1a712062434b5e890708e605ec432910490cf17ec0188179034e3bbc6218c15231230c2331cbc324aa305c027811b0e9e10ec33186792d221cac827836d00463d5a331cbc324aa305c027811b0e9e10ac270843b0bf600c40bc81a70cf21674b4884c10e9a1cac12f8141049200b41208f570552198c3ee862f10cd3bbe2ce969109821d34395825f2422050221dd6b9284e40a433c84c11dde004c2fd87a70efe1534a3b847320563fbc21d5477a842302aa13d6b90a9a181c8148eee929325243cf5255809e1d3c5e1811b182e5ae4814867901aa450c47083af0f3d40a62fd96089ddf0354470474f9786013c08d874f2052305c92a8c27183a308cb48817b1ddd4956a74830b182e5ae43d187ab2c1238cc39596a5209e004c92a8fad27115056589911718214e2600987ab0e560c2c6058b17185a4e24ab28a74a713395472989c1222a2fa292ac25f0486091c0f3825d05fe0c1cb27829f057a007c7298e492711413e483890d26d62382814c04f02362f0c3a7854d061615142ca8ea32776508460e4fc188be535481a832b0a2251da3a7cc1718721d3c7e085f90b3a152418596910f4614dcb04872b0ed639cc606890900260dfc804879f1dd6111c81488a11ca650545278a7b0ca6092c3055029986a2c6453b8f0d1caa54727e0c74f1872307c2fc8c170b3a152422f92a5206a4024288846f09be455c19583532c1240ac481474f8e9e30e2777c72b222e2c523a7d5850bf2305c2ce96c6854b49543a782a5209d1ede1ed87b69d47117c81a92a522723f0208dc11b186d1f36a1381a584be1a3a08dc11b1786013c60b81a51d4617ecb6485ab29ca0aec12f8245049242a43578c2902f630d432a863d226e1f32751c5fb061615348148eef1d46181cb534ea38bf6437a303c013004643dc1b695070699069608d8bc3009e305c75194890c0e307c8f281a4aa4b5494a725679acf21a3a0d2c01306165b24a7292dd1ca609ac724801f186a097418281a527120394220844718521f2c58c56c99f5230d461487ab02f61cac88b8b188c0f5b242f98c2d182224340bd83612bc6181c3148fe0ad93437ca7295251851437e7d496c69d47046c0278c171d46004c3c48c1e9d47437c185854d1dde40a46148c3317d624247518c0ca1bf437c60f411b986e013c5e18c17023617ecb64854906163bbc82596a6ad9317ecac28ff30b2a5b1eb0489089d9305e47a1411b8236307a3d7c1730f5d046e60b80892d8e17cc61a8c170a920c2c764936102354eb674b8e90a65f110c22084bb08de39aa08dd3ad17d64cbc12f811aad8f15241858ec926c25a9ab62c3c72bc95a9e9d687a30ed630346198beb1fce0f6c0f7932f0c72103281ed03d20e1437eb539034809f013c5fe4f6383de0ffc1ed825f1e023d8c86f56c381aa2c4ab60c42b2776035458995318b3a1e9c3bf84c108e654bc21d83152285013e376804e9eaf3d5c1a652a797d2270483095ff14e94846124824105521f74432c62f0c72219c90888649e5b0ed47964f5787ae523a33cc0d51641013e0278c368ceb16740f783db0cf219d433b867b0b8e3d5c976467587b607bc2ce9531037219d4953467983de16747238e7b0cf21032027c04f17b15aee47e8a6920f70c4472a905f136d013e83d96bb009e307ab5fc17b1381013e0278c172d72013cb5a8bc3182e5afc82f83111c92270ab5fc25f0e9a2422b5ecfad120d5aee83d804f183e305cb5a96b917861eac39582430492537460b905f0622270c4848e4980ae3922427c911109e242ab5cc59d18715ade3d586ef0e561e8c719831104864184124905f1d1a5374a585487876a21e283dcc17009e521c5ec8c1f04be4ea45e18beb2d6a59243d18e33062229dc82f907b02bd5ad62fc8c38a0f7270c0bc907a87ff07bc1ff5487a90e2f62b57d13f0ede0c442fc94cb07b629a47409369136e5a0672a88fcac8711bc1a9902aaae3090c12382c5057a0bfc12e54e98be617e46215487982e2f0ca438c1f27520c441238beb0552530c61c8a770bf2582482f89091caa270aa43c24705524ea45f58c390bf25a029d4c59d0b422fca7b9c90b138a395453c484f87b644d21ffc16107b63dcc398404f97fa30dc427804f07fe305c5e194e917864ea4a43552584be0aec12282492bbd53a62fd825f182e30a45ec8fa92c1d3f0e1da955a909f305c1ff804f17863f0c42794878aa629c282fc3b520bd213e5e1825f0aa6213c5ec546d94de240c72a89bca84305ecadc4fc3982e3f0c9d4ca710b560aec93d824500ae092414a86152ada4ea412a929d05e207e418484bb038a08dc0e685d702860f5c3948e7328413f0e60b8bd91f86307c6148f070c1e30327e1c25f109f3ea460f8c2917d6213c1888ec90e5a1cc46198e851c8a07bc74687c70371213e7d68c28809f013c376c0d51631013e61b8bfd17b2307c60b83ff109e097c5e1946d0dda097c7e882bb24f64b7494e800300b6015c12484bb182e303453b915f07ba0ed4a8a8f1d1cce24240b9846f009d) (ReplayFast.packedGroup 6 0x156409086ed04e20ccc9fd8c1707b607bc31a840c86671bb45f68be72c2a17ec806427184e2013a090c121009e15642aa85570ab6305c1998bb917be2fc46228c3d0cea304a5dccc17009e156c2ab85550ab204841998bb91ec62f6c5e88bcd17c22c342fc8f8117ba092ca6592af2daa29a27b1cc17009e156c2ab85550ab204841998bb9182e15542ac8c0d0dda3d8c7b88c3f16363e0461d967f2d223a1403e911514f256bc4e24f818a72117c7e092a5206a0de42bb921729253dc6997845f29d210327b1cc0d0dda2fb45f985f920e52ee63768bb717722f2c5e48bbd1ec62f12199c5550ab2155c2ad8bc3181a0ccc5ef8c3d163e2fc40f7932f08be116c22b8c410496579475e890f0f3e0ebc1e3951d202d16ce22f932e881b07bc1ed8eb10a6e10343b786391fcd0cce2aa8559181a0ccc2aa8c3286671bb4997845f23ca41ca090cc17009e155437685590aae156c0908333277616cc29b876f1ee25bd48828f152a62430c61f4f7198263054b608c0887ff2f2c5e48bbf177a1edc5e243338ab6155c2aa855906661bb41ff8bcf18062ffc5fa8be31ec630121ffc557186e0ffc2aa86ed0ab63dc45ed8bcd2d5e2f827b8c5550ab253521ffc5550dda15642ab855b0a822f446098be5182a17e4b48905f2c1201f4a3643338dda2edc5dc8bcb1792518c5de8bc507fe07bc7c0825f08de091c0f3943d01e60ba415e4121982e013c2aa85590aae156c1999215024216ce3768bcf18062ffc5fa8be317f20f6c0f785fb08e63f9c7c28f810ede16ca090c66d182e155437685570ab63dc4b7c81212deb5bd45ed41218aaa1bb4b7c855702422fc461e8a7d184a01f43b8877b0f563f9c21991a08243155437696f90ab604845f68c212dee29e2090c3db2df617ec5f38a7325ea0482b7dc5370f561dbc8618be700fa29cab7cc5590aae156c5e88c1317ca302453796f78bf6595a7b8c5551ee24fee7ef8c209ee3305c04593fb0aaa1bb42ab855b1ee25bd65ef96f397aa17ecb78cf2521853dc660b8557186e022c9fd83db0aaa1bb4b7485fb17ce07bc31ac6351ee15ba61ed85412c1214dc740876f21862414b6ece55137d4fee2aa86ed0ab2155c2ad854117a2304c5f28c09181e17ecb0496e921c9485619995f48243048431ac6370c6a3e02264d05f28d90cce60b804f242a15642aa821f066619b42aa85570ab6132413848598be641ca3a7ca7d0be629ea264d22b043210ac3768beb18660f6c53b8bd927f630dc09096cb0e9e216413184c8acaf01f43d5557b9e22111c997539783a24392981c9c70be6272290ac04f0ab6155419985411caa48549818bcf17fe2f8c4dd9313aa7a074412f868f21c94c0e60b804f0a8215642aa808b066600c490a8c0d0ab639545f58c33079e078ca8e939717b20ed480b5215809e15041998e550ab215542ad8c1717762edc5dc8bbd178a26d41da9543202d458e60985f31821423e61e85f3187540ee5f885f317dd38aeb6e8c028da70d6c15644b5921e17cc4864333982e013c2aa8271186615543768bfd07b6423c15642718ab230320e0c30b04fa0ccc010965702e205bc90a827104024c4c0e0916304824c0c71585290da50cce13e957b0486091c9bb800700020a8423182b52d2e40ec8c9853b1df60ccc20f84b507153e3602b8f8caac33054607956114dd48fe61c8c33183e1edc60641ada47e06b2b77d4e918825bb62fa8c44a0d30804b4b82468ccf199c83482a104855bae3b78e731dd5472e13d91caad1319540bf8574abaf5a247df549fabae527ab71d6e318615ba60e8946c831f0c24b4b818f20755b9e1ed8fe71f4e4bb2b72c27d29c91a262458688a40716743d586ef0f461ed40f8927727620f7c90156e3a0be14dc3b78311182a0d649639579088e541c22096e188de3f82793c0571e4d5b7e4e48e5514f95b762f98c008f1b1e340e256db8b563f4496e956d29c95b6623796d8809f57b402747798b3a1de497656d984be104ab64cfb52d915b5e1ed948ea0e70f6c29b8e7b0ede41cab6ad5af136d5b4e1ac85a1055b0cf43f2876d088e1ddc1568442ada3166461953b78e564eda7dad449122e3ed2b64c54d1f824a94b6490348457145411556cf982e30c461685f527115b366188c2d120e17d4b0444b189621102b65c3dd29b20e6ab64c48308f20e2c29784de8cd70aec33556c79f4e1e72b5ec0171cd95a9e2fe85f71885597e02d88a2ac8756141b58684aa0f29fca838910a6ef48f4123525584924dda8cdc5370eca1e047cc8e7b066e43e22e6ca6d1caa26ea2bed255120d124e13f8493233615f42e655079caa272a0acc159028153566068c3317d619d461c54899d0a3a32a3bcf6904fe48f2a13c3d90f15495672a8a74a42330fc2fa8c3aa31330542fa8c10a20b309c5f38c210cea302281ccc270bea308a164c2c9092609fcade85cc8ddb16642d08bec809f1bb4027502b8b4240e2027c04f183d3fbe3958e8c809f013c353c48b0d4d3f8e0bd8eefa5fa1cb47388e8505521f147464e9187b63e7a58ec1ef1ef529c697e8e351d21219e02d805714ce3f0c4da486587b643823e7c17906b65824b2f955f0ece1ca497b860302811dfe90084428e9f3ea418890172182550ca6c8e5514ed198e53894e48703122c1c08444865b2f7c21d8bdd0a9a0cb221dcc1717be)) (q (ReplayFast.packedGroup 6 0xd8401995591e8655e405a43398bc22f0c057804f182e1f142be83390b421e143cd87bf0ac22ee484747bf97be17cc5ee479b86b2150429b905f258e1dbc2239579088211bc7f08e5b1ee61584b5d47858b420d64215854102f65b4cadc83d907ba1d3c3c284b51caa4c0c0e883b50f7d1e160bd85a10f0a31043cd8b1e8f0b05ec1ac90eb2a7e578c45288a70e461d7c23894dd10f20c7491980df07661e1219cc35917e22fbc81d865512922f342b086ed17da444c96383db0ede111c19c494986b205ecadc8575259a1ec22becbe91292168482f89c10afa2f5c2b09073185515f63d585412c1201f42be47c597861784057804f182e30a45f585a10f8a2f642b08c3317730f6cb6947c586b20cd40bd95b92be230dc96c831d04be111c82894188f5f16840e883b5104917865e180af009e17842b285630aba2f445f28c0b1fc6303a2f0c5e1181918065dc911a8bc3013c2b38bd9182e013c2af86ed178602bc29c85e10c021ebc715903b1292423c29c8a710f8a074425a9303202a3ce422b83c72081252661785f318591ebe3d7894917fa117c80a494992922fb45ff87890f9a005ca8e494997d61f1448447af97f62fa4615845f0f12405400b89072c362702300cc17009e02bc5e185e10abe1bb43d785ff0be640ec61e8c2f03de29c40bd81d11392180425a95ff1e0229f2300cf7b0c02180cab147af982e013c0578bc30bc2157c37687af129240ec6168c3b14e205ec0e893032bfe1d3c780d5a521f609245dcd4890e5925262af8c29186605ec2af86ed0a7e2fac538951d2bfe29dcad294d9234239c425d82a921411f160f7817922821cb47388e8505521f14a6e47af921205e4614836518662fac97e872d1ce23a1492282a924aa09122f0c55f0dda17843d796090f423a144a49441209d252622f90df20da41c22f0c55f0dda17823d7cbe317f605ecb04968d1e86240453695ff1375178682f96091c821e8c7228e3328420ffe953890684e3115caf2411b87ae0d2a057c04f0ab6155c2aa8559015e046c5ef8bdb17a2305c5ea812188e617ec99f411b809e155c0578121182e156c2aa855907fe178408d855b0aae15542ac83ff04e2306c5dc87af1e0230fc61090291292242a780c5550ab6155c2ac83ff04e22ee43d793bb18365bc49dd8c1b0a7e0ffc2a08c271e0229cc02d87a10f463a1471992db1d3e2412780c3db0a7207cc7808f7f0f761db43988e7321f63bac0bc801312093c4644981ca977309c42ab93bb0aaa306c2ac8bb9187e5b046104bb98a6e1dbc2a083db21863a049b489bf1c9224123d7cc0517f21edc5ff42718aaa306c2ac85571826305460496c104e22fd22f0c5590aaa155c60b8bb90f5e30f4612859929ca097c93d805b14fa3a2c2f08e33086e1e8a3d7cf110aae15542ac8bb9182e15547c08c2108e60aec2ab853f0a725394122825f24f641bc124805b2a2a29e448583dd06fe402475686170f5d3e067c085f30bf6308c15d85550aae14fca72824504be41bc12486172a2a40244824f818b320aec29b87a30ede38cc7f38473048e097c93d8e8b00b629ca788c5570aaa15645dc8c171e2230f46128c030b320f6ca72825f24f6016c02b8a7d1392178421b8e809e2315549fd85570aaa15645dc82bb182e3c442fd8c1e9e23166429b87a30ede38cc7f38473048e2fe4b74825f1d1629ca5dccc171826302460785fb0b321e8c71994e504be49ec745805b14dd0ffe5db8bc9177e2ef45e283ff08e63f9c3b88eaf081902be090804f0ab215542ab855b0a7e14e460b8bb9183602bc7888bdf17b62f445f083db0bf25a44ac891350e561dbc73981eb201a2f3c7c08b0d17ba3c340e681c70006016c7758a68a01b15047409369136e392447e4f11815e013c5dc81211e22155460b8c1b0ab2155c7c0900d20ea31148828c3ca0eb305c2ab85550ab23c447c0900d1836150429c94e90a6e58243b78e7320ea242c0098e531dd629e283ac555182e306c7c094e920e5403660d85411826303c8c496091206004c7298a6f03e65582788c555182e306c2ab900d1e2230f46019075163d441662085f520e541d61ed85411ee2243c83990171c92272280bc3db2af53c4660b8555183615047888bff187e17e4b04905f121639244e24f11982e40345fe855518363c4238ac5df0e293c461ed8541265e1b4c22390730bf23c444888e49139540362aa8c1b0ab2155c2a08c13182a303c5fa85f920be3904b04946d1efe0f7c7c2c1f31e013d8e1288bcb84d6090a057cbb90242013c2ac85550aae156c60b8bb717962f245de8bc507b6564489a876f03d607cc7f38a6708de016c012934f08821114057812521b12ee602781210aaa155c29f8bb90c6a15642ab8c13182e155461e8c0307b64c9433a8057265e27242238f109773013c09085550aae14fc31a8c17009e155c2aa8559024230345dc8c330be63d8a7b8c35b26d249143b44f6387b614fc15d932529ca4b7402b906f265e111c30b8c011e22271a5dccc17009e15540908559181a19d45ff96d10aaa4c9402b905f138919d62cc90728c6b4c9496e89170dfd13262a084c8881b4c94a72805b04be3a2c53343338ede39cc83a4271929240a448141218242305c02785550dda15642ab855b04e22f7c5ed96f317a109c602785570242046c60b804f0aaa) (q (ReplayFast.packedGroup 6 0xb8460f4bc19842157c6044bbd97ae159c6054bb997aa159c60448a797aa158461047cd8f9a2f6c2b38c0e90d33d0c1ff484f82f643ec2a08be503de3d0c8a0946c8af7159c7ac432d8af60b8419682bb0fc63ad23cdcbd70ac230aa196c57b009e305c19685990b4221a2196c339182e013c05782e10af61e6c1968e410f461e84722876b1d0a213c43487c1114e25262b2855d17b5229e2a088a70ac230846078c3d2a0602d47b948a797be2f545e889b72a0602d4b408a6890d32f342b08bec909f0ce460b804f015e0b842bd879b065a1504427856517a22f345dd88fd1ed21c4415482492aaa4abc5348e55136d213e2d88339182e013c05782e10f360cb42a0856910d2229c78a8c17009e1504170879b067202bc19685b10ad221a445387a30ed6430c3d08e851c8239142a0884f0fc5229e6048bbb0fc64c0415482492aaa4abc1ff48698f461dac5f28be721862fc2427d3010552092493b92af28fe51b23cdc57b009e159c3c2c2e11d6915ee17080af182e0ce41969525065a50842d0902b17cd0ffe48296dd14e50ce617095f4865b3f2c60e42e18d4e305c0278339081a0cb41ff80af05c210ec2b385610af631146098c3d0bea0f6c6208ea30992300a2bdc04f06721034170843b0ac2159c60b832d07fe02bc2fc94e9182a30fc75183db180a13261ac82ac88772f7c2fc8be085c3305c0278339081a0cb421d82e118262f7c2b0907318790cb62ce8c1b0ac22f82170c43b081a0ffc5e18339015e013c60b87a11c821e8c74287a91c8a1ddc3b584c90f363a8c427941505c20cb42b0886885c314e43d1876b1c821ddc3d087a91d0a1504453857b00263d0c8d18eeb05c2111c7298784914f238488b890c90d30d845dd90eb1875213e19c80af1d4610345e183ff009e305c427856117b1213e0bf81730a7215042b4884f0026468c22388690af63bac3c28e530f820b82434cb131822092c88e484f9206213c3dfc1eb21891e6e6028bcf17ea15845ff83db226a1bb60f584dba6024ccc86244c98f4214e43cd96e30f9a2f4460784c906ca05fc26d87be8993417c4de85410992240c901800f1f1a2f9221dc40d17860ffc19c80af009e305c2b3855f17be2f8460d86ed179e3a8ca208bdd087623f2376c7a10ace14e443488fd06ca05fc26d86ec90d3159c2af8bdb004641ec4538a6924062f32206c869081a30da434c3ff17860ce460b96b9284110362fc833918710ffe057804f081a15945eb856307fe2fec60b8339186216745e096c92d9e5b32206c0af009e10345eb85611856305c2b38c0b07b630bc1ff8bfb162e0ce46188bc11d4630b4b4891350e5607ac88b886782e64312206c04f081a157c19c80af186230bc2fc83ff17f6305c2ce8bc11d464e24b66440d815e055c0278569067230c41ff8bfb182e16745e08ea328825b321ffcc17067202bc618859d1782013c2a083ff0aba15846178bd70bf210345f4960920be241c72489c0881b30c461785f917ae1674b5b825f0e9a592443343ff815e2f0419c8c31009e305c3538c2b0b3a150461785f92d2256447208eaf0dde1dbc7bf83ff17ae159c605886907b62fa474093691ec252c21ffcc2b0a82055c2b483ff2c12417c48389c100463c9a1ffcbe903de55ccb0483fe867302bc0278c170672103444c88a512922ee42b08641179d2ee660b804f015e0ce42068899114a25245dc4bbb86c255625dcc53f05764c94a7292dd052a2ee42b28645179e1a4c48b82d104b92ee6a7292dd264a000c15d853f20de2ee42b396db0f12185c5ff932f17e92ee631a8bce929325242b087cd05764c9491c805714d23f0c4db4949929215942b18bd117b60d642cc83db1cee26dc4dac057264925264a485690a7e0aec99294e525ba3bc402b816704921b540e28699039a12ec0a187292da239cca2389c29293159c5ec48a78a82417c79389b6914b226460b804f015e0ce496e824929ca097caef840c91370aec3f14899815e30a2320c53f264a4b7448b864090d30f6c2cc85371d021dbc4e0936900ae3ca4483486794ea241c72a905f138110365e0853f05764c94a7292dd00b610345de88671776245c93182fd060a4e8416881670d26174410e440da64a015c4da805b14ce000c96e94e50a7e158c2b3855f17922edc5e28599081a0f7c39a872d1ce61ea41cb956f26460ebc5dd9055178d1f462b2856317a11f362b0855f17a11efe9258c108ddb492c5ee46db939257fc48745e1805a1f9c24484bb088239ec22385cd87ae4efc87943398d4e17845e180af009e305c19c8c290f7e0b8437685cd23ca30da2e6c2e10b4202d43d085371c821ea43b78e731c8a17342bd81d10fa115ee29c85410af6004c8d18eeb088e5b7c3c28e5513321b6c4e34785949e1b6c53d457b8a72243448788e1116e092c00b857a8b9b168405a8541179e15845ff87e326020aa41249555255e1732376c17b0f0a1bb4715874f0f9a0744ad793028ddb05ec2d095b885c314e444d889917e22f8c5f7903b161e092c1708bcd0ac21bb43d0911d1d0a111ca3f91a3002623fa170c24b02f61f2c85c82e08f7f30a43df8bfd0f12004c48447c583a209ec34747bf8a722ff422f903508de3f1a2e6c5cd12011e162d083dd2d9607b425d9053290115f6314863310d102d62d085370ede1e843cc86f702fe) (ReplayFast.packedGroup 6 0x686abb81a0951706c45738a8b15d615c63089148836307b46018a2703a206c20d0c10501ae06842b88c1901a639b626b844508de110c22394ad1731396e7af834104be1da48a682429833034c52c8b8d18074904a5e45718342035c2b84be1aa96567a2b8c1052b3e46ac8ad846f088e52b494641a181ae06842b8954b2482034c52c86c383da06c20d2d4c5034a3fb20d8c7111ed2092415481431d2e06c22b8d54b1a69068658680d7020a16a418780d317c2296426b91ab22fa456c82384a70006001c2238c03209a45c4b4186671fa21b0cb1381a10ae1300e82383130daa1a4427d933b0c2e18ec52f4be181a62c3408285a9061e07f426b91ab17c245c4b0b8bb897c311bc82386d50d320aa4b358ba283fb034c0fe463383da0f842cd863b00fa09243b887bd0f56215c1a085c70c6628ba5eacb912626269a588c0d314a115c653883530ae21f941eb95fa961b034c5a94a9d9fa2411cae34a71809a51542c8410581ae041223fc02308fe03fc25c486b8b364182430c0170786449c95885491df20cba33cc5a9061e2c321a2c1ef0b361cba166d23500a108b61168539244e005c1e191271df24ac2116c0590a72489c74e9127256e56da082c2cd020a21ac2af8559045a017402c805f06ca2f544f7422d8abe16a41a2957710c205ec116921b153a27ba116c17b075e08b45158d37251e074439487011cae2e42116cbd5045a34d40f7859b14e2074446084d58cf23af2116c5a9228a135458883f30052055c116853306ea11fc1a54bd582f62a7654590fb01a61cb474289a7251e2d3a545cab115163ae2430c55906cb034c5c643458a721564abb8a9d0b5248649a1855f17aa0ea41a2909302ae55dc2d4921b043205ec90c92f50ade069c43080d311de0d945b04bd59bee0ebc0bd8bd500520fcc7368077252a07ac23f834b06a6459412f815b0e6a1d9418d8d7497ab2ba49ae817b02ae43ec396856f1d0a4d6412495a51a692a762ac8dec93df28ac69b884f15d508b601183f306e2108c96a924d0152038c091822d00a121ae0828bc68cf3092431d44778b3607bc7f5434789ae11dc2d483ad24f20d1c1f793a688ef11dc9bc410589ae1f9c166810509ae16a4ac195d52d0a19e456a886b01a63c4a435d539297a36c2420c52b07a919e62aa8db28b9f173c26b84450886129c2d490d5000614e478f86c324bd173e26b84430b52455c27d95fb0b9e1a42082c4d7088616a486a9583208e5754915968502ae16c410c95d9153a19e42ab86d50d32436c0f181048cf3055caea85b12a9615a22b7c02301250b362b782cd0cf22f1ca4689ef10824b8c9a148418b36490442082492b4a2ba2420c59b108115be18785a90ade0b32240d15b2356135c2d492ab09022f52166c679059a369c9de886b13df55dcacf486ba91a2ba42cd886b113f0924ad2486b83de215c435805922123af4300896890d721ac51348578b36215a435c84f22bd215e0e88841a75a050a166d6a5277a45f4ab4958322b6575426b8157153a0b345568d19113e27ba30cd54b1a410b362d88157043248ac31d86190aa6116c08c82cd020b54e4420886b020a215a33cc679178e018c8494bd7803e024a5e3c0d316e119e618785a90cf215be81384d71fe646ac8ad8bc700c615bc9558bd59f2e13ec34b8ec50d212f1eaea8ad52ad22274ac195692a72135c2d48bb983da3f4434b82a903621cf439d8e331d0a400c88581428cf319e403196a51bed2c2e0e890ec8cf319e45858da6961b4dd42a24b0baad2560caea915f15aa227e427889d81a62d2a434c32508b60e92427c1d1297919e633c86db81a62dca33cc0632d4a37ba219c17b06c25a2c8858f4486bf016c10591e086bb0d7c1ae8c17065a10ca2bdc3db1edd10ceb6b867886bf305c2d8832d05c202bc027835f0fa218942198c15292a15a47dc8f7c88670d74027857b06bf0d7460b82e1065a02bc027835f086618942b18bc7182a52542fe85990f423a143d18e33275639cc9d88a6f0a8214fc427805b25b6240ca368e530026511c5fa443382ae16c42b493bb086631145e384c1276229f401485990f423a143d18e33275639cc2a0853f0db62fc402d92db001a243c00780131392511c60146db8f4638cc0bd81ef1e86450436d44339f964eec2cc8433055230e42608f7c8d373df4322c2a9086705ec969824687ff07cca33435f96160d7660b85b1065a0b84057804f177e0ffc19a835d17aa159491f8c2486bb0cd460e8c270b62055c2b4817b0c4a0f6c44f889d0b321c4412481410e461ca43b58e731fce0cf41cd835d06be12f425f878a87ff0b846048bbf015e30740278bb902f6305c1968c270ac63094b488eaf21f629cc01485992776390476395911ce61cac35885410a7210cc02d9609001a24141ff801302822c545fc82490496511c34d8c18886743ec5f3960910d10cb6170804f065a10cc3228c1e9293252461e856117bd191606a86450aba2c6a219c32d05c2013c60f843301aa19142b28b0c8c8b17ec58f4433865a305c02780af05c22f5c60f83390b620cd40ab85690c8a035421946458a7e0aeca7286450d3212ec21b8e6a88670f6c58b817b161e07bc97e94810e6a10cc5eece7325d92f5e196804f178a17ec5eb47d18fa2304c2b38bde97af3c542b196c2978f302c2b18c2e978b)))) (q (q (ReplayFast.packedGroup 6 0x577c77483dd01a6042442489a90d4e1bfc1ca8b630c824e8c9b04395876a399c1ca885d88de1dcc2208e5f20b121260fe847f1e263ba4992800325ba16ac0188f29107b07f41ee94e504be4b741248f1d02e60aec99280570b560424a72825f000e000c96e922b066a0c4403586a70dfe45c4931884903d64e8237fd32500ae0aec96e922b0b56087c37f84f70207040c41e810710b93d660698b809e531e247fa92570dfd3c9ea778a709e2b034c5af4f1388fe3ba41ee870916193ba60358e5b81a62e0a5eecd6d0be635ba23fc47f1cb62f722b8c5712341396e0fe806b17eb4b742d586a70c1e1224a6084411dd21bfa5eec47f180e4b74a72824904be577c36d447f980e2fd4069806b03fa396c91580230c1e1f9c2448ea7298212ec26684d304be11fc299837106960f5c5ee8ef99d163b6e76d91a09cb7034c5c08b4d0c1e267ca60859b17092fd6069806b180e2fd4718cb73169616844cf4c0781a6301a60cd54d0489301e03581fd2a1e2dd25fac0d316dd192e32c93d51f2a192a5eec6ad16a926d64da89a49077106c20246ad97ba20ea349c69309ea1ab25f3c17b1bd929c60bd87290e6a49aa424cf831ebe05841a9846f0e6a03b4739953b072a29c4aba41038216040c424470983da168445987091ce6025c086839a978f155c9234bc3a642166c03e4bb98a920caa597d4ff240a51ca4cfc1ed02f6267a558c0d316fd267ead2911b04923aea41dc5a1116517b60fc81c48ae33b6c87d44a783a23fb2087c44b08922e1a084c4bb021e043408486990d2e481416b883a874b035c5e3406b874a01ac5e143a580d60c9e0698b2e834b16a418783272b4e1202035c1a52baa01aa0d2c1a52b0601ae035899f183d06960d2806b133e17b42d48be709ae2ac45368989088a110c952845b0ae2129c5278a7b074a092c7184ab189ae16a41c781ed156226ec222844322fa15c423783a7094e000c60395fb1d260f5c8ca96bf29012ac626b85a903a2213c5fa8445088645f423784a700062ac45dc845b0ae257ec74983a5232a30aa5dcc4d70b520c3c5fd8bff22e22ee25fac4d70fce1114221917d17ea302c23d84850006152478f4be7937e29cc5fc81d103da213c60e94f524ae3fd46048c25184254f455883e10b3618e403e93e68bdb0694035899f17ce135c222844322fa306423d848b090a000c2f68f1e834b3be40d78e5b00d6267caa18c1f14ee135c222846f0886111ca568c2909ae16a418781a51772166c8b88c329df301ac4cf8be72ad22faa5f3d57717cd396e035899f1df2396c26b87e71819396e5398c09137e0c9c72d4ef99df255dcaec8be6846b009411a499f81aa267c58c4f01a41e1da277cd57717c93b1644f8ebc9cb707440d2859b186538c642b8a78983355dc5f1499f8856267a2b9c3610ae508d61fc823524252f861ba8f4e8e7f166c1f0966b0e7e5402543ca8700c62a425a4c17d239d2c4662e806318cd2bbe1ad915082671564099486b8e821cd443546118c224a8a575cf931c8d267e035929691671cd43a0906080d701acac181fc8ea30bfc09446339caa23a22c9c7410e6a07bc3a88e3080d701ac06b85928b9f1ca439a94c88b2757542f341a183d602a2035d57700d5041626b92a480d74c9cb3e81a10b9e18cc2d4884f03a2035c035854d262604142c986111bdd04162f68dec80d7068431985cf109e041403580d701a623c419a93bd1166552c1b248b382ae15a40098aeb171906862e786330342280c42780d316c5173e2e7886981a6267a2e7c8b301ae034c2e78be1169e17b62a684d72d365a0c8d5915b0daa129c43445cf820a18cc45980d701a64ef45f0833502ae15a457785ed09ae4a942e745ed8bda34cc69c8ec501660d8421994df1e0200ca577c1570ad2004c5a78aeb8f12173a46cc0b306c200ca459c1a12b3515c61de84f90ae118ce0d085a901ae18cc58888b3158e3fd492b8a9d11b2263254ec5a909ae4a9454e48d991ae586c57548b38342035c31988b30f3e0ef480484f901a615c452c48b381a6294a319c0d7020a16a445988d915de15247fa92572cfa01ac545863295df068406989a100d623a2558c3e11f1243fa46cc8b301ae068408285a901a62d242a48ff511b22a2e8be91ab22b6115c00184851e3d236649c81791cb522ce06b85a9161a034c459879f20123fd427c83bd0ae22f52459c1a101a6268406985a9061e07449898b6722e235d42c9c4d7177115c626b92a52356404c28dc51b24bd0686abb81a083630d6c8a8900e834330640d0810501ae06c42b88e9d15ce2ac44c6938d15161c8ca9f8aee8ae3235c46888d91166456c0bd835903a2111c38d41b1820a068460c80d71df205e42c98e9d036215c472d459382f23a74789806b2972164c5134f1386b605e469c89f11a66473c2c98f8f08663c0637d8631280d3be606b8ec501a646ac8ad846f088e52b44784ec592d2230442789389833306408281a101ae034c4658e9d15d13ad676280348d8707443614c19820a035c0698c191d3a3ad2762c6f90e46537275ac9a700d62d3a74ed1ab22b611bc22392de9cb727c44188d36983304140d080d701a630642d488ef116a239c26b81d1177130661879171183118ce49c863312d9306647788f5116a239c8d583e103e607442378e5a980705e49b4835b2a9d) (q (ReplayFast.packedGroup 6 0x40e603191b68c9f155c3274fc18a9a3f02119c23904651e4600b879081a314e4068423184624a02816c489282140ae22f91388f2b0c143ca4edb8a4e3b6a814d6a72071064e0c996428c933f443244b23877a2c8a806c2012d2d0ff625783fc8c9b193422250038a22545a04ec001013904deb3d8136834b10ac0d2422d802e08b2249c55909254006278935080d315940344fcb8c4a51f27e1c31100193eae2d6968488330c44760434388320d0a7cbc59d27a13e561de907881431074050415b8276056a414c56510513e4e13f95ac9f1b16742cc8cfa9f13131c2fc93ae9f070e3ca874f8185563df2777c5672bd93b6e27a944f0885327e2f98c9e9ce312242474e679ff2175c80085d2939b12242ac9242896754344e641099d16042476d409b8966026c1a54c07ac02090a4f6c05b27a522262cc94aa910f221c44487568c67097ca6843958c662682152c9ed1caa24ca0fec9a91caa23c20adc06b072a0cb4048815b054a3c1c0fe80d3180e399c0488e7100d60cb406995af135539c6035832d054a034c78386a7062202444d08b6b1caa23a421980b506c218dc314910c9ccf3e045af4c0782f61aec2d08b8283fb01ac04881fd06590a96035832d054a034c5cc472d81a62e6a35dc1d12cf23d9a1b3c5f3276e445a0adc15b072a1aec1b346db81a62d9a35dc06b065a5a942af8b64881b034c5aa436780d611fc196415b80d60cb4206859906ce05ec0ad86ba84e31f9c26684892bce09c235dc09103fb034ca868b5282b707bc0fe825f0e5a056a1b3c40d054a0244a868c071cce1b6c152809106ce034c73843678fce133425d8489012200a40f782a502ae1ebc0e88e4f07ae0d2c81f95e506ce0dc435d96189ce30c444d48e5509aa23c2733c2a51cce0d92603c0d316a11036035840d065a301c03580d316de5a942af8b84980f399c0358ab0881b10340358091180e0cb26cdc3710695349669286a71a5d301e0bd8eef180d1cb63968e851ce21f1c0a04c0781a6301a206ce6700d60a946cd8dc505923d642064f81ab5e26927b9c5a10b3234647d98d3e94e314d45384f6f84924be47174f679c821e847228e850f813d7e1648d029dd305ec7a14ed39b422594aff8a229d5b16644bc4e6381aa23aa5eac0d511cd10d63d18e7b0ed610d41a04a719fca216621884391cc50d3e06a8b5e854b0244a8682a4866738cc74292da854b0a941a78549072a4134035832d012229c442c833316cb034c5d1485994e2152482680d316aa1a9c2cc932f16b2117c42c8b5694e3152482680d3169a2e14ad78bd4854b0d3c2a48395209a01ac1528e67065a02440698b6f16ee29c4ad78b651346586c4754b658f3e0ebc00987890616395401882a503de2d9450881d11da655ca5b2c2a506263ab45bc81d10d4e43942f98b7a869f0d3c035832d0f9f034c5b2434f81225434035832d1dd20e541a7856b0122034c7af8b530b420ccc5d1904d271e1f3c4794f61855a0d6c49e4f5f81a60c4472a8b530f5e457a199c5a107b60ccc2c94f298b32405c839445188a24e62793c9371e2717a42e7c1790b9d3ba60358e5b06592f5698989a48bcb17940f44697a2261dbc9b443e987d22e520acc25f048e090c154824902b2391a1f5c173229d0d3e1a78089072b399c03585e706590d3e1a7806b065a3ba404883eb2a1a1a5c826856b1a3616844ab938f072a1a9c6db4697a176227426a895687d701ac1d2832c869f399c0488bd51e2648249058377259e35d41f58559069e121c83884cd268e13ec348949f1ff11a4634893c90d2d3c4e6ad8bd5812254345ea4e978b3236ca5eace970112399c69a80912bfe4824733806b065a034c5ea4e9780d60cb47748e670122034c1d283111caa268c53887af8f5e419c74b44d583de1352774c06b1cce371c0448d9c9d3f0c2c74f4ead96ba23ac89289a29d2f1684a2387730ef63a1437787c09ccf01ac718c0d70659301ea868b4c94ab232cac28a5494e32d2ca878b4e936b0c2c7b3485181aa2dd2424c0d5169520f606a8b58812301ac048832c8c97155c32546e581aa2e0a320c3df1f550ab61ed8599055918d601687e70912134c22084b929f24a1417f95448123024499345e986b6557a16bc5ab264a4b7415d94e52ada015c16b8102872b17ccb0441fd8486091c12482a902823a5c0dc4091872a07f40ab85e90122034c147863507ba1c2432086e506c23c9a372d28d24564c94a72800704be3ab423795d08c8323c4a9288e68c6b034c32086350dc91bfe2af96a48dcb549471846418c6a2dca048c06b03fa0e542f4864102ae069c06988ed051e2e049158a7106c210cc3b786fb067a00d4019846f01ea023c04880b301de03b442889b5134a001c00082150f2a4e92320c0d316de18d691595d28bd3301c2b5839503fa3ba406985e9209a23cc9d1817907ba4cac9b445e980d607f46038ee901a60f7438485e902f218d43728b5516ce1a9c32046e5a1f65ac439a846f1ce6111425d91a08c6b0f741ad939d055917a60fe8395180e3ba403580d307ba1c2447386a70b5618d441e42a58ab253d42a486e506d6168c81e845f08ae0a949d985e9084240b482b8001202119062d5863488ff034c5ba427386224a8c00f848b22da09cc8c043959e26539412f81fd25ba09249928057057616ac23f833500d6) (ReplayFast.packedGroup 6 0x1b3e1b78eef176e0dbc30795d91dde31640318c530d6217e43f388a50976311c0f8950a86df273436741a5834a156424392ab0882132c81c960b21960dba367c8a50d9e1bfc413922b1236167c4cf954b0b3e30bc4eccea70556568a48dc6cf2a962fc40698b58904f1b3c777954b17be034c5a346ff8d9e191437f88271236552c70b491b93b214d44cf46ff8d9e3bbc322954b1a011b3e452891b0d9e17e42cf965712361b3c2cf85f90c1e3bbc03187ab0dde1bfc5ed875d005a0f8c0e88f3513c91bfe0f8886317b11b3e30780630c8a246c37f86cf13d614d44cf8a8f81a62e824f5c60f00c6191448d86ff13b22f0c70949d98dfe1914307806302f6213c1a28a47005a0f8c79a46ff8dfe3bbc322860f00c633ec244802d0fce110422383e31f863cd41d189eb069607441a9900b22220c7248dc645104e17e43228eef0dfe246c307882700c648ac4ec8d3f225e097c75349d9a456183c031817b2b72165c244802d0fce0f8c75380ed08823f0c12f946b088e0e8ca1685f106960dc449f491b8c1e018c9fc8489005a1f9c220844707c643cc7e1835307460d2a413cbf301a62d6a366d40328861b32367cc3f0d9e30c237fceef0c8a183c41388a500c60cd437f89d90b3e552c48d49d99ebe344248dccc3133e360a413ceef0c8a183c41388a58c1e00b41f18712904f018ca1d86ff0bf2209c2cf87ab1c8e01f41558bce904f328c6868d092236165c74746ff8dfe344a384c2a909763df237fcd93198a1b3c6c24269805e159caed8269225640348ce4645abb2183e37f860f008e0b840698b288c1f011c30782e101a62e12307c7e709761224247950f2a96011c3078ae301222a7c5728add0bf23df42cb86448d9f166c4cf460faa96011c170860f01a62e22307d22b1d4e097c2448441088e123c01680470c1e1b3c9a7834b06a60c743af87651c6656447458cde8d9f1224247804702b6335a307ccb702b6354c6b845cd8be637a225cd361057630621f1c0032d4a14fc8c284d10996000424484b928d617c4954801b07c6366a2bec5f9272d0dbe1b785f08693158c24392ab2782110426886130692432c7a745718b3e4fc2048ca9f01222a22281c4452d42110224fc5a11a1510261eb913c87f7140c20442998abe122401683fb05310a9e1538b090bea2c12236c7350e82127a21dd46b08d9011e023843b0a0722a412b8011048a1f9cb0695d28877011c1b4838f081312240168441261e4c5c257840906950ffe2f98e1e86d3183c016848900325104222850323450a0ea20802d09120a0c779829906d2487c290954101d904262ce8ba8808f10ec023815b151e1bfc21d804702b648ac084857107fd0426023922b071e10ec452815b08560cd41ef87090212318475384bb04be3be2084c5ab29ca0aec992825f00ae04222b8c38f114a056c24496a5005a3a9c0768441191a097ca358447285a584c48d8bf506e2319c1a583d70e110ffe31a8c74808f552c02386ff0ea23e0c1ff8a9515222a5c54685f9005a12243f384410976111c7be82a9048a092488e8a93206a173454243ff808e2bec7c180470dfe42ec1ff85f915f90ffe2448441088e1f9c25d9035005a1d4421d85cd158a2b3c34d8ac8854f17cc8394047808e10ec85d8f830dfe0e3c244802d0fce110481a84bb088e48ac170934f1d4e0d2c12f8353054e0ffc0698b3287ff05ec0af87350eca39cc18e91a11b210a9e0698b9e808f42ec7c1843b0dfe011caf490c30ae2122401687e7088212ec22382a719360ffc6364571a186122401687e7088212ec22390df0afa05ec4cf85711a9d15f68618e131a820ffea6c91a0808f3e0c85d838f1d463e0c37f843b071e0c3491582e1008e41ec244802d0fce574c22084bb1c92111c1538c7b29562762153c5f907fe173463a4047871e0c34244802d0fce574c75380ed08824d3c25d8e4904ee0a9c223834b0d9e011c02290df0afa16640698bae8afb15f40bd8d85295628e22bed5b90afa209a86fc59d0bf20ffc2e695b902f635fa86dc30d0abe447a85dd0bb071e40b2861c5a10b3216746a750bba4564286244802d2cee03b26aac5f51769354e2fc912e9aa335446a985f31aa935462fc85f51aa1388667f8e210be6388a67fc5f919fd1d461c78750a0f716642ce8c9a8ea31674a094299805a1224a20836909720a643a881008f770f7c3bd87bd270e468221dceef0875189e3d887bb0aea189c2e35079828e3974184507581a6298a839c5f9160d387e2fc8bb299ff17d470f443baa9610ec67f863520e32f3c830c0d3167133fe4e6838f091200b43f38cff1e2e41b41704cffa45603b4a359310953707c47b6443baa9627341c7843b19fe0e3c244802d2d4a1f9c220855f0976111c7c6902d153510ee830843b20db034c5a0470583e21c12830d6a50abe3e342f0502d891211043f390d9288240b22e6c5cd1cf541661d78e8299ff33f4751905899fb418467e85f919fd41862fa85f31a01416666285f91985413e4f485f913d5401e0f591348a07401c22b850326292a6e3d08e7b1cbe0f5c1a58353063a413c54d50558ac65a92829c59915ed41462d08944887f111c21f4635a88218d2827d3b1197d411e00a88a8a0830ed47cb448180c612021bdc01306f540f62fd95309e3f115c78f4e9388ae3a4a204c4890811))) (q (ReplayFast.packedGroup 6 0x337466c8cdb0be6166c93687652582249caff809b13be3d9c6264375805a12247d980292b260224aec848f0882111c13881e102360dc46968d27194e34bc8cb815b126e026c62f43719ade35ac65b8d6d1ace1334682413983de0dd208dc1e1005a00a4186811b0272394404d83710b4212bc2448441088e111425d8089005a00a4ac98fb3295612cc2f085f3146e232458e8a448967290c51a8b1d118d12be01684890882111c22284bb091e00a4ac994ab0bc2183c4f34371891200b4014830d027239440f0809b0236110422384450976123c04495931f660cd41b884af0b323dcc6a68d4b232e24fa257c1e1027200b42448441023600a41868e51088e111425d9593295617844fc85f313ed0dc6656888913b504e608d81e106e204e4259808902b61684244802d088209c42238445097600a4ac98fb3261e51ac25785e101e20d2c12f83d725da1dd471986350be63244a16891e8c6b325c6479589123912ce044815b091211042238445097600b401495931f6657fc2d094ab13a6273c4ea81ef13ae0dd688e85f306e904e62d08489005a1104223848f011200a4ac984b30bc218d42f98cef18ae24bc09c824b168d18d6aec848905c2123c0698b44896700b42448441091e16842238445097600a4ac995ff09661784a55860f8be627a2259cc550f5e279a1b8c11b03c212242208447011200b401495931f660dc40ad8c6318ce31ac63485990be6465c82f89152bfe12ca1b8c11b03c21224247802d0052564c7d98cb1195a32bc2f985990bc1046e0f0802d091211041388447088a12ec24780890052564c7d983710c1e046c2d0809b261e40fca35834b01e20f5c12f92ed0eea1ddc71986350f4a360c7c789508c6b253c6c095891b1d046e244802d00523eccac9844104e2078422284bb1a22343468785990235183e244802d00523eccac9848f088209c40f08445097632fc6618cc11946166c08dc5f3261e39ec81f811a86e30dc40ad8c7118ea31dc62d8c79099b19542cd81ef0be6182c1bac7c71ed90dc66248cbf198633046518cbb0b3644741258b38813700b4244844104e200a41868011001a4c3c1ba809a83c300b42448445011200a4ac98f170912123caec81e119ae056c64041e1805a00a42448fb3088a123c266844108b24d2caf2834b084e107c1b894f9024607841388447097657649dc860f02b631cca5589d08c1f32f4a5589e283c339f40f08217010a0c1494945cd9aaa2ec22b8c0d311d1121e2228f170a0512060698bce887700b4014805b1f865434222844109e24d3c26f834b2452440480143fbac1222ea1f8c5f9193d0f8e2a3845d04aa188a1d3d3ed00c638721d1c0d305c10e360698b3686df1d647c74369802a4f5a14cccd70b3233c2141cf8d19b2165c66f42698d621a0a0cbc1971d49011e1da8e82805b011c141826924560a64244802d139a1f9c07684411e2e132c21d429985320a0c13480470ac6121caca92ab088222a426590392196563a16ac0d314c90a6614195772cc20a6416a4349869613445f043479b1a44d46c542d58856120214cc28309ae560c2d48063008e0c342a78ec1068e000c8d5915b2c561a4435186171e660b540aa4283808e0da41fd8046834f034c60b41a58bf21732048c57127e2166c6f24047834a09a40d28299008e069c141809115ca069482a8ae30bf22a2454f8adf0b2e5104b0488d485070d240d241a7834a09a41d1804706de0694141838d074606940238c7f034e32241d385f924a605f4a208918874f0a6464143a3834a09a40d2838d02b640b2141c55905050e360d282691dde011c66b436fa0aa321a1a4c56705070a641414269874e3e54b4787e683c70aac93b41a78c6a069619a860f06de09a40d38a87152a2a1424383f10692564c0d2844115022a0c0118c4b151a111c7bd88ce834f22941d181570c1e018c10c836f0c8a09a41f18563090e5654ac992ab034a110400380230996134422381a7269a40e4b0590cb06a60e342138f4f0106262c0f1871b2876217a1f1d07514f90e8eaa5836f04d23bbc55342698c1e0dbc9158063066a18941d18a8704d201ac54b86cd07c644ac3848faa87c71ac40ab8a83043207bc42d8a67021a1d0a1d1c60f06de09a41d188a50bf2018c1f18a79156e167cb0487ab11ba1bbc5eb875d03a2264a1f1c5f90b2e58247208e4507c64e5c97d869b93122f5c46643e38bf2165cb0488d109121f9c96784bb0d362aca1d1c36f0c8a183c13483a3114a2af21d1c0631606135446f8bd70912265c96781d11d722bd2134c60f06de19141d183e300c644ac7d58269055212ec7be8aa487c70e8c03183e31dde2a921f1c3e30d9e3df425d844508de104c12f8243048e572c55146cf85520aac1238a6904be59bc24743e39532159c017848f2db2576a1d1ceef15510dbe1d1836f0c1e018c1f1954b19310f8e1b786cf07461bfc915954b07c6229463543e38b2e27645e443a38dfe1b3c1b7860f24560cd41d188a51d4e2c4412f96688747183c031922b0d9e1bfc03586250d9a055c18681f30d62122401687e7114a0f8c0768219001a51ac42d83a30be221d41a5808f084e20b237fc36f0c1e1b3c0358063193648ac244802d0fce22941f180ed08823f0c636946b0746166cad285f106960dc494346cf86de3bbc367954b18ad) (q (ReplayFast.packedGroup 6 0x7445194add8b423202562c14303a2289ca3f88c095671ca474287a10b3635dc577896c9553034c6104aa781a6308a552cd751bee25ac577926c953f30cc2cd8bea953325cc0ca8df4952f17ec6cb41e182ae078254ac35d187d00f601e870c9527167c7b340898112373c2cb8dc895230d6c73b411d823a2a3602d820304f643147d094af0a7e0a74b38411d9dde0472541c24b255d04760ab811d15062a262f38a868ef30f6c3bc4a8786ba229c0274a83823a2a0c2b08a8581ae013a541c11d1503035c1ae8fde94d306546e244d989e61362522c0bb001e0122262c3d7015104760139607023a369c386803d203a212426283a51825131651a84c52d8528d606a8b7c823b04743b149f781a6307a433c7a11d0a596a08ec70d007a047484b425b81ae2c6a08ec25b146a0c3c4fb8e5510ce299c71c8e0f12f6362c08e8ba690cf38e4afe85fb0f423a1413d82470486079c12482bd0282083443349f784b61c3400d827b119e55c212dc70d007a27dc12d80d71879096e386803d21ce53dc4fb861f0b761e8c3b5802708e6096a4fbd0e72bfa27dc41e8a4514cf035c9dd4a45a60209249578a3e93ef439ca7b8e39004e17ec23987a30ed6096e4fb853f216a096a521c0d7182528de1d28c08946b156c4fbc02726c927b62fd85fd1b8521f66f985f91be921c64b985f912e121be7e58e050bea382230fce1d1a8516fe2fd861e8b7717ec2fe8e268b6f28bc2fc8a308423585c5a9403d8ac201741fc8211007a484a1fbd0010c9d0eb6297853108cd08ee8b9823a84b701741d683a909e6137428b83f680a7096c43788710b6e014a12dc1eb00a616fc2dd887c82db096c311403d804e02a401e816c93d713741fbc05d0a560fdc86444939ce61902164c493059113162628f8093cf159c13d9549293a4342049c0210125047622592c88207047408149e5aa1a16ac17e830527420b4410e96e52ad9277e2fa828693b7165c7bc49d9a18a518480649d7a60209ec12381e7245a1f84a3093e508f609747da810093ab0d642cc90f320ce15ea4e9d271256927461ad89cf876a43a24e6c4c70af5264e188864492c716b44b148c78906231c7fd4965802e3d024b1c54d08be4a9481a946916461344a9a496183d60a06819855b0b5a017c1409193203d253eacb80a6924f001cb03491f8b420a1a414c07d0d5a1dc4b63428786b6559a01dc03b01490106245828723da0104414491d821a042c75b491b86b20ab248cc35b05591de635885f9098e1de242fc27b0fc2091c237885e922b11bcb3948dfa0ba59aa46ec02b04f648ac3f0946101d6235623d81009053122c41448cfaa6609ec02e8717031a233c0918c06919f007ca4b922f01fe00ecb4a849491933c949b448c786f2404a452c5f50ce92226237900481333ed4185930104f6079c12e82ff060e46c404c821a90bf0aa4b3547bf8f7e391a42dc56500560a1c24595ac905b11bc3f0477985561de2413c0d706b9197e76e809486fb1534298837d0cbe505a3f3c47309c51f3632c923c8f87155ca3b87111ed2197432c87c28eb30f84a32474387c23e1238dc3e1218d1c261f091be890f016424346ff88ae584a367d1ab2a22456a351c7d516651a0e245827f2b79191602e88a28c6b0d840be954f067918c62d2805925a24354b1d85f086eb0d641ba460fac2e1d7218bc5370ede1d9418b437586ea4a2a2f0cff1242613441de83c124fa4b822dccebf1c6a52e2266c05f1d2912ce1b085b8895f0354a14448f889643ca244c1ef1ef65624223873508821dbcb1644878786005c3c892ef2b6510ee94b8bbe834302c40d043fd8ad215121bad0b921e50dc6245961c869718c430541e181ae07821a4d2411d0e2ba2141c3b51fc909c60168335009e0d745e041e1809e0d743e641398abe29e208dd22513d903b60e881b6813731442a78cf2812331940ad8d48811316742cc8e02805b00b40148489088202241f98fb102720ff41a54089812212242208445011200b4014811a812312242228441088e123c04d8089005a00a4ac98fb308560cd4018944108764d3c86c8c1701220d2c0928353214203b4b558045015654ac122824903c209c46ef85f91a4a321c6f188571da509c68798f1483c31224247809b19ad04e6244802d00520fcc93a83491f61026e044802d005212241c784450882026c08dd02d0235026e04d8489071e543c044802d0052564ca20848705c1026e2448441088e111425d838f2a1e026c0ab8089005a00a47d9902d269e436421d834b024a400c8618353214203b4aff96ab008a02aca95824504921f3ca55831d0ece28cc7f789d08137026c18981e1005a57fc04d8e7109120e3c2208447088a12ec7d980292b26022414194ab209e178204dc38f0112026c816813883c30e3c09cc089091200b401487e70882046e80190d881371224a20848f19790226016950d005a12242208271088e123caec80890052564c7d981e102360dc41ba84af02b612cc04d84cd0c1e04e42cd8dd3232e2582307cdd712ca54dc7bd4139805a12247d980892bb2110422381e1023600a4ac9848f04e20dc41ba84af182e056c259809b099a3d648cb813912c113366ea8de1163a258a259cc83190e31fc2668c84895f1224aec8375023602240f0802d1f6600a4ac9848f0882111c138837119aa) (ReplayFast.packedGroup 6 0xfbc08f909687df55dc77141adaa6606b41f79086835b0fbc52181ad07de27b428681af281610d20c6c18d048d20ae3768e468a1b0fbc286827b091a4c0412382510a462122376c72b0dd9148e13d802b00be512c116919302d114360d683ef203a020c0ab827b01ae57b42ad8243049230546088bbd0b2e59120d6c1ad0a1a3bbc6db450d8bf6035c7778c0f059b3ee454d41adaaee16a406b8be52cba3c62041c42f035a020c4158ac3059a0cd410f95330a4635941ee8d771af635f43588d6517f22fdc270850c8a4735dc13d811f29ca341a166c083035a20ac56195331af6257c6be85f912c235dc2b082cd1a0e167c3d08e85005609ec29192b902de301c0b98d79222e2d824b0cd7b1afa2584a658d0692c30f846bd8d7d071e017ca2585ad2b2244d43b781eb12c243148d48191128d257e4af842f1aed257eabb811f1a0d21fe2fe8a969057020c9c547d192e617d44b7411f8b3607c41f087e30552047a3b1c5f915251c6e69d8d39005609ec38d90071df91c6e69d89391a7243f4699408381061d8a2edd35d1bed143692e887f08de14343f0422d84f600ac116427d9bfa17e46fd422da01a0a7c2e54083885e020a0fac59f0b422e2a041c083035a07d443396030459063e2fd818e845b00848cf8b1d045a17ecb51422d8f561cac06b951d2cb507d60d681f510cd08462fe85fb161107d604180211055020e2178082838303545d44083aa6606b443380832d45063e2fe8e228107063c2fd8083154a176c015919f1316596a0c7c083035a063c2ad8549277a187c06a85fb2a5e0d4c7c8861f0f561cac2ad802b04f605bc0b98211027d063e0c780d50bf6187c29b876f0e362e8a0c7c5a92bda08b406b81570bf60cd454f951d0f5654bc39586ef2b1604fc8058a8302fe1e6a041c1ad066a020c13e81c12066091c0f382b5031d020e0d6833503ea130c041886683eb06b43e881f510cd1f463e881ad10cf035c27247d1835a55dc06a80d7212e2c7cafc84730bf62ea47ba952f11960d8452d41c184fa1594b3694e503811e363c6859d20a11e364b3859f126d06b60d68eef15a9020e02f8082835b10bc0d642cd805609ec9a94083840a169c0e582b529d64c1c2b0808303d2469c856933d249d0a0606a89b283eb09ec140903320d106b62a9802f2c0e0b341f781ad0f1a07d406b80ae8f1b488c4af41ad805e581c4f383ef059a06b40f081f59afa35dc6b28d7b0bf22fdc9d841ad805e159caa4827b2cba07d42e590ef299a06b21f7c9e7005e159c8ce91b307de433c13d946120d10b3621782cc89874c940038ef10b46081415d94330f1a4b72166c2cd1dde1f446d395ed0aca1f8c154832d10ce130c75b8db290cf2b142fd8da08fa338c444d8d168f0f0aec2d5906b29c90b3616680630aa721446d342cdad52312c62482cd0aa63bbc6ad45538b52055c3c38f0f29f6159c77f8553146e17ec433455396f6034c3e842cd989631242d482cd0aa63c646ad42cd8b523bbcaf68565045a3bfc1668da91b5636b42f99640859b0b344334c4baaee3bbca504c499892166c0d78a9f01ae37da624d577153e035c69a45c98ece1722623cf05249d308e64a8c6495bb2b746324c219a16167c6c647518ea2504c2cb8ade956f308455b859f160530862cd85971579307e3b3877106b24b2c19f45df8bbe4a821c1c3830099127e24f8d68983312141bd451b88b6135c8d5851b1e3d2a965528ab498132fac2cf8c3897eb17d4ab24be181aa232a599c6590c364afc36f496187c22ccc19e8d651afa35ec1b0913512c235ca5e4c1cd1f9d2f0e2cf828697830f840f8902320152efe1b09688922b456c48a91aa976f16541434b3387c24da2594c53f04592526577910289cb055c196804f182e0b841ae856112922a1c53c84e5187d2c461ee8e4292cb0c2c4b241df8056077a137c4792505077e2d3826e810716b402c8017078658e48cf81df25623bdc93e841d0105077e2d68059061e0f0cb1c8ea1233e4ac404e851303bd2b1654d8d9e9567005c3c44aa58b362bda541c1af12165474b20495f805e159c016854920364044894943e8d1317d45414041804e01044c98688919f111448a844290ef0c4481347bf8976276a334d5d5013d187e71c861e8693153422f92a5206a0e7c9e2832b0dbe0b4425483030cd2570a11dc39f29fa17c204fceef013d049674b8d9c823b3ab44af409f813e04741018eca813f10bc0928d35024a369c09280272c0e37ec04f812502ae2a2204fc1252bfa04741a4823b00ba16a477887e326020ac404f8aa50be637e211dc1252bfa0d24b54811d045e07ec183805d0b52049401396072bfa09ec46784db218a1c8c559823904761dac38f80a90a1a0f5c43b834086935aa4013811d1de2022c87394f706921f8c13d930116220aa41588c0704920974562829d0e4a1cac8628e450f7e07ac29a81b2962307ec13d84db0e561a3c3dfd3211bed0b362fd85f71b7d063698082a904921efa092c42f1621027e13d80272c0e06340c8830902d20a7ca3080f1024a027c1664b119dc62c44afe44358f561cac3f193010552092421a4b119622009cb0396a296231f8c98082a904922c4458ec0d7153d2c462fd87bf8f561cac21ac14102e61efa217c5612bd90e46889919b0eca10d41c8842e887310dc21c8e6a960b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c0c6810d023e0b8421781af1e5648ac01681912d5209ec3f09461048e079c237808909b61c8c3948e850e561dac73987a1041208b4166969129e62c02166cb03283e2bd2116cad90bf22b6a0c8c2cd157d047e086818d00d2020c21781af24562adc13d88dd17ae518412381e701120aa486284db02e63a1437587a1132e17e44ca410d885e020c034818d245604343a8827b0fc251849f2824703ce11ec04490c509b63a143d0811f056a0644080410da45609ec1f79461048e079c55b811f011204343d0418d885e020c03481e324560b5c2068435045a139457b8afb2d52597498087e30fc2063457993c3085210f44ea861b0be62be2272cae315be5aa4b2e93010fc61f840c693c3055210f4343850d0c3617cc570422d95822b3456496a92cba4c043f187e1031a4f0c21e84bb0d0e15ec30d822c886b00b456a440d8106078c21a42d780d2226c55a42cd95822b345678779159108b62f98aca84132b8c2fc8ae4823f2aec2fc8abc80d310bc03440999bce17d46f540978882118c32640698106552c034408985ce403415e4069810648ac03480970112139404c885f023d026604b81af010648acb54827b2cba4c043f187e128c24f9423d81e70132063421e8687278a09720c6d5ed0a7e13ec3f041678be65592044c097035e020c034815702ce0634b5495ed04f6022412381e7057a0b9c26d872b032a1724396879a832b1b6c5ff418da456217a04bc083245601a4016818d043e139404b8209023f1f8423789d7023e1f84237827b03ce091cb5481950e461cac3b585c90f3a374a08fcd6b1b26167408f4209810601a4915818d005a087c272809704f61f8412381e708de52ec3b48e85032b0654104410d9d0a136a04bc0971136103204bc3e105ae1f8423794bb0ed21db40698e850e0e136c0f58097021a39ac5a64099813204020c6c083245620b40418069031a0fbc0f0c40d17d906360b394bb0ed23a141f7827b09b6091c0f38ee082cf135c8ad85a923562a740b3411f898e3e8a034c42f010600b40c68617010607840c68619023e0b34291806883c3063408f8069010600b40f083df0c2d078604182cd071e48ac1708e430ee63a140cac27b28c241a426d418d823e01a4041802d032a430c0f08dbd1a3a09ec2fc818c83c300b413d824703ce0aa40f082099dc2136a0f0c7250e563914b4892771a45065608f8069010600b40ca8dbd04f64c042ce85f904590656034811f032a020c016922b2bda09eca30853f048e403415a89d909b6464c394872b00ae39ccb48956f1431047e0ca808300d248ac104811f0c32552c016838f283a0b847788dbb0daa078208fd6e5023d08260168db30c4a0c4caf687e30fc214fc15482091d6e12ec27dc1670885082631284fb023f3bc436a802d0576047c1048729097639cc8d08db2832b020c0ca89d70359185eaa58dba8a470e3c1ef81f1227a0b82166c02d2a96370a0d6c02d03590656041802d032a275c6ae419580d216640ca838f010600b417081e31f12358a0f1c9d701050656041922b03c6552c44d802d032a35820f1c083005a48ac44d81e3032a35720f1c069010600b41c7922b0c4a226c0f1941d1de21b5417081e1923a07820f1c02d032a340a0f0c3df03e21c1489684bb0552110c12286950c2e3f42034c083005a01a40f185231b3e368c2cb85f904f64c0416687ab048e078468a4619805a18620f1c02d07de502c34d802b04f623745eb824703ce0aa415e82e719a6136c0b987250dd6391450c8a1303c626f234dc3ef09f700b425cc89d17c901a6034808309f61a6c8be8927097113ee01686251b3a12e6189843589ae456c2d491ab02cf1a4427d93010c2e4cea08fd4e525ba12e415d85ab02ce1e1a034c083005a01a4291811f035b552c6b0411f81060fbc044406980d2020c016811f13ae355a08fc083005a0fbc08f81ad1aba358c2fc82cc835b0224041411f805a340c044c09911b901a6041922b0112189497f869b00d245f2044c02d0112047c6ab8195813209ec3f0946111aa4f9208fcef10daa00b426b95830b522a7434c8d5d1a0627f415487c51535022601694e52ad20aec2d593251aae41bc48b8648810706b4574842f2a6606540d6811f011210d404181571b9a38047048a8729e6131c3ba857b0ed65aa4744887c823f10bc08f4787a2620712044c42f086a020c0ca81ad023e1e1c1ee808904f613944248e7b1056131c70148498bf246d2415c3dd11924ebc88384c715311e1e04486251b924f3c13d83e11192441c534895c823f10d40d6889b023e34d238dc2c91b9910d60d684348c2b00bcb03856729ca0aec26185ab0cc6091483786150f0d1a6e7778522835b06b40ca88668a4754cc6d0422d8f56091c0f0c72b045906b60f08195885e06b40ca8ae88a1b166c4159320832b06b42868195023f055caf6811f2126229a0cac195035a54cc1f78d38832b14340d680830a4606541f78d36832b18941f0827b07de4fd483b871b220e065469943ef8b5a0fba291d577268114360d684359dde369a116c22d09b506b621781ad21790fbe015827b22564c041168523053a05a20d6d533212e06b41f780d701aa4eec21a8473163d10d67ba8c3887df54cc0d6808307de10d497892e70b3611cc2fd926d0ede3f1406b8f670d3510d6abb92ea87df) (ReplayFast.packedGroup 6 0x231c61340718d4e0c443a78e55015a0054454802d0a064fb4237807111a62ef458488492516228c0698a7491a74fb40168bdc80e30c443a78015115202b43538e95003e140c23793ed005a508c0cf8f23049e07340ee807104ee01341238353055206dc39e8e450ed60cfc5808e40909301f40c696570ee23fa442448a394ca296c53091c514ad1d3e6258bc921363044613802d002a22a4353874f2862228c5ba802d11a6595c069916291a72b4c4698ad724762b623a7c6a71792426c6088c27002a22a462581af11461d3c2d081a70b991d3e3a78a6300fa06342e48b8094c74c1452d8a6311962764ab3474f8e9e06340d3474fa60a559c069874e98970c4401680ad035e0054454849f0d4e39645eeca6d2cae2f746af85f3035929b65368a5297bb06345ee965694db034c5364c4981a638aa613c0150a9622441278e069823231c5e4c6a71791303e47d85f511ed1dfe949877e9793005405688a911464fb45e48bf7915200b45decbbd2b392f26584850308de4fb43d196570ed60cfc84a80d314a60a1c46548a380aa00544514af9a24611121fec5af07f9228e18888a2957f2be49728abe977b595c580c3ff01a6462257ccabf054e2b4c96488d2834b0054448824f04a622a418481dd02a208e457c84430882144426f929303492be62819201267606968ab8084815b02b40d288c7856e2bb20d2c0ad002a15444488253049e468c22b8fc90612077488c96c5046502b618880ad00e6154400a889104a6093c0568aff0622395457a91a3160222a458481af27de15440d28f8b15f106960d793ef0aa2224412491a3088e22a45848f8b15e6447457d40ad835e00542a88891049e094c8d184571f92055c4638bbd17920c240ee9119047248ac2808233000e0f1c0d29063015a57425e4c157035e231c57a93ef0aa200548d1845711220c04a2d90812232073413b824728de0aa42378485036e069439e83c721192ef600a85511122093c1298055177a0c240ee80bd0a012ef600a85511122094c8d18457005a0c44180920110de069478286cb0b5e15142b4848384f2120c04b46cb8426100436585d8976f516c22b827728de12140d283791ff5231e0d78551002a468c4488253049e58fc463928715ea4fbc4548bb69303260c2fc8980976f0c04ad782771ea22c2412380071c820aa427e8e45179206da591c5f30bea2612584c2a7031a0262581c1af27de15447c580d314ed2c0613c809709060dee1bd83c720252bfe18481dd032d2bde2f985f51b8501ce791879f003e01ca463d257118e16ba57ac02d16ea00b40698c0c95db09dc12348c7918e09e4364960488c34f342304ae58022067c791837f238e3d2c0264ae38e2e29e2570c3811879146e3c4851b22b52b7e0a2950924b12b6e0f5969c959f16942aa8418959b11bc7a24acb80321e22564c00322f92b16245864e9583167c2cd8bae957b241c826890a8e7359fc2298738887f0ed4a23843f0631193e327844486d30da429b4abb81ae2c8255bd1b5184d27f61ac89fc954b348c2fa8d1e953f344c2fa8d0e953b0c14163937c953316945434a97aaca2aaa54ac151238e3d2c0244a8786223b52541c5a5249129a64be859712f124ee29b87650f461dac14390b7127526f60168be5182e25844de4a458c265174516c4210bb1285660d8c1694273d947ee860486d32edc577429787ba0f7c6ae414d86d2076c02b92910a76152c0a69159038e090c14b95f3246108ae294851104551b6e36d8d1693fb0d6c49d49ed8556131c77241e383c645024f3d5bb128527661ac89952bc618dc7e249d7876a0d647d28fa71cf127563b28e7312c1265e0f68afe932b078c7c7498b891612c2362c6c50d2525861da905b0dc111b6236876f1ce65b9a49bc961050e24fc33a893692c3341433a8d0c92bf54fc3af49278b3240c21dec3e10779032e00f80ca923b07740a8411b9c7e046a46ec1ef07b6393a349c6930d31235610981230149229e2c590990b1d226e0f7940090df01541e380be90d715441ed846d0ede39cc19e93e32181219e69885f51a59217e50c85f5142921266ea85f51bb120b60fb81c68e5b1cb42fe85f71bd120ae1ae890a905317f42fb8e148fc302cc78095788f8b035c363479b84be583a3c8c17910611e1e56a8e5514211d4651685f514611cb66e785f51b951c9e57685f515e11c961ae8c328e0b17642d746f19ca608d2375c1f90bb11b6e0318d368cd716ac335468b8b3255fa1e4c53f0d15069601683c88133069404c4097812e090a2e6cee717050ffe1ff85cc82db153c0b646c7865a2a52352c2e1150d121e016848687c71a941f1469ba96641e234ac3c30f21197e714886e8c9b00745224645861e191230bc52f1db5181e016872687a70f4c0414411813e313a034c13b00d1027e04f8082877710441dd45238aba4372286c5551ccd13ee29c91fe826304c437844e58a9a436a249c49310d5136e2a68606886b16948b7440d8aaa3bd21f8c55d0d8e1df21f7c01f0e250ef69b480b30cbd0c9618885a50aba1514192952d0a620ef4a17432588ae0c94a1742d78622153422f92a50a8a2c8ca3480d12b9a40d2166c3f50eb508262fa837483c73abc2e441918b3a55920c6c5a107ba20a208fc07d0b9104361f88ca10bea3272041d5fd00d3020caa581e300d2)) (q (ReplayFast.packedGroup 6 0x58944d2421d86b60dc45d689150be6247c5c241ab806e0c4406988b5043a23c406388f50b360dc40d588f8843b58c426b88ed03eb16844eb416d800215c4069816d16ce166c1b88b6b035717cc0d4416d8622031c5b1836102fa18445b590a521d61ec43d985a10ede1bec7578b5f0c6a575452940c78a96412a000c037005a000406389b917ca2f8c47f8bf306b605b45f785f51812559a0b6c35b006e055c83f825709ee097c12282e5057a0c1418182c705964aec0b68f3702e606ac223858702be3aac39a80b10eca208c18c40c7961a00060168001018e30320dcc02d1819031e0008144810b034c4754001810a055c06381f5043a06e4621907f04ae091417282bd060a0c0c16382cb25763cdc0d5857908321654000437b83de41fc12b825f048a38b41548e4c8373021406381f5043a167c000c00112120d6c00181a506f641fc12b825f04ee091415482bd058e0b2c95d816d02e611640af917f1e8a3aac39a873d08de02c43b781b9262a4da40f584c524550dee62094e9050d08762ff8001043a166c1bd8287034a05221bdc59b122217d40d4421d8bfe00dc188821d06b609e45908c3f26ce1d7c3b5917f1f8a05f42378c310a06152c02642798b3e277a10ec8e1116e2444485859f0bea1ce4ab39657075e0ed484a9213182d07d60638bfc835307bc5758eb0818f021400080030f9e031c06981a5035216542cf81f5158243545d98acf1e2d06a60d2821d20fe095c12f8277048a0af416382cb257606a40b9844702be1cd43b292f711e5087647b83ff050d031e2ff80d3018e06961b8848b0aba3e4a042c02d1152021425c80ad1aa22c345f78b0f034a2f8a103c5c90dfa2d22042c8a9006e00b404e8085028a30548c4859f2cae39043d08a6f0eee397c32289bc828b00b423f4085813a02b44548145010a24346218c4106b6167ca749566810b052404281a598123b344844149a9d25bb20a2c09d015a22a406980c787fe034c5d480d30b3e0a1c47940ad8d4e264caa5409d8f9e2ff2042c8e117862c82040cd930bea363a038c59f1b7101362d29048807307fc38c80aa806f005402685511122094c127877f0072076c02b846b12ca3b0c01b823906123f3c15a8207038500e600a804d0aa22244127825323460c4401c8e5515fe48ac13b922f090a0dea01cc015009a154444882530efe093c12491a308ae02747e48039115256bc353808100e2231caf2830903ba0f1c063808480e3468c223802d27de01c468f8619223a3462040c0150aa22244127825323462edcb1f4071a7de06940698a6b182e40ecab2404d802a055c026805900e2053489581db28f64cc412782b5244a07e43ca821c80e301345eb8039002a22a4016804d00b2560c0ab80ad273e01c40a489fd251a02042ca8c091a8a351c8a880d30f62239c0be90a4810327f449d838907fd01c600a899300b23cd4454854b1122094c3bf8c27060209dc7e7943d028a121423d9121077e455404084272619013618880711c920c4403880151d2a00b401c86a7003e39544548279009a346c01c839c809b005484d8849118e1dfc1c1850f00990e761888e55002a22a49f781a507120d4c1ac928d002a067ca128f228713559c069903a84f300b46818d111a0a127c6878167155506965a68b5b16ae2fd4528407180e206940ed91d4834b00b4353803900e2426c00a88a9273e231c613814913fa069449d8d472b42173469e953f0b9205f43af86fd290a0c720d2c02d0292279c81d928d01a627645ac41499696347c49a8d1924763482038c01500e205340ed805704a63f0c280877f265a551a038c02d0d4e00e41888015115239649f78149034a09e4038893b1a3506969f7802d1a06341454f8a9682934fbc01c8015115200b4353850308f6199c1888e592456055c2a58891034a094c127830104ee1dfc08080eb000e3f3c0a28d0b029209e403889371a3501c69f7807084f323445568a51054e3b3455c41498aaa3cfc2c785e3070901c60168867154a0f74369893c807301c404e8bd7007103a61738afe813b00542a8809c807300e40ab81af00e202b400a8f3500b200b4ac188a9070e05241e48279048e091413580e904a6077422084450efe0c242808087088e4c643ca8389075e0e7436885d91c3a11e47bb83ff01a60ea223cca6d2cae0f2e62483fe8793055c00a80711e6a00b40a48039115206bc05680592b060bf418082770efe3f3ca1e81cd08de121423d83bf285e020470e80b10792388429b96570ede2afc982833e87933874536894b17ee1ba45e0817d1afd09e615e830304f10ea62ec908f1fb6014a04ec695234500e600a854b1122094c6138aed002a152c4488253184e0c043bf8157035e01c405680591e6a22a41728149287a121423d83bf013a02041d4838900723fe20a4c0150c8a01c2056c0151e6a560c4549479015a05247b48279857a094c54e414980b20bf413c84830efe090c123809708f252941df83c9013a0ea2056c0151e6a152c541837080e302b43a7807121361dfc4698ad3009b0054123824504d6007c57f830914c6052406191570796107c0264ad391a602b43a780711092426c3bf80150706143e135823f2be50e0e00f909b002a00b4121850f049e2bfc1848a630292030c1c14a6383ba0c24061808491a7231c0384849a136) (q (ReplayFast.packedGroup 6 0x44ec5d74119916a24644d640cb8622152c06391f92db5031e2d39048800300dc016800100225aac063811f13722f945878be317de114c0b68be906b258c4a56846f08824c3c98b84f1207e51ac08c81f50196305a0fac38f076a0f34182416d818e0004b55811f17c600b45f2803700220c442a5816d182e1c5c0268a6b17da0dbc1f081f317e644d40568bf082db5aac5f78b0f08a600b45f289b9076a0c7c3b0801f0eee08248608bec823f2c34063c02d02da30340b680012d56004401b8311023e300410e81f50a96031c61d836f08da305a10ec0012d5605b408f8c0100220c4409d8c430b3e087460b871714f601f43de85c9273630b402680ad18761d0c620421d80025aac01b816d023e271c600838f031a0ed42818a7b08de00742838c3b04123e946164209ad5600442a59423033e3c8c12981e5152a5424056953a823f05b400096ab005a0c445fe811f0412305caea84d722b658c457c93172632455caf5840b018e30a2104c011006e0c442d082091332275c58b854b018e11b458d42098b4200dcb55801108a6082410e83b513ae3ddc2f980ad185d08764e08359295a0ab4ab3846f138a12c4981420988a6168401b96ab00220c442a580c708da27141da8f77015a423a08fc00102da2ff4b558011006e087460b80110e2e082460482730bea29fc08f8c3084e7595cab3835914e9082600896ab0622152c791804d039a08242cf8272841330fc10490e484e717d4b2b90e515c508764e18b19076a16842298f77041302b40a4416d805a11fc00096ab062205b410e820901a609cc1e38b87018e0dba139c0372d5626bc2d0827313ae2e72139d6ab00220c442a580c708da2eaa104c00102da5aac104421dad560044188820901a62ecc2cf82ab043a2e1c38b8a6100fa530c2e4825f173a007c2a5873f009a2eaa10ed6ab006e08240698bb32d320e3c1da85031f2e27b42378775039a1dac7918fe9173908260698b6882db00040b687cf043a034c139837b0706164c3b78765216e2e04aea91ab0412296a1c1cb9b0d9e2e121bdd6ab00223c8c0e6836f170a43942f980ad17110dbe18884d70b5246ac57c91af0c2e1a42139c27301a616844eb836f1e522e6a1b7c0110a9611b45d14273806e457a10ec311018e0874069836f1cda0c440638b8106b209cc5c485f30b9a559a1b7c5a113ae09cc5cf89d52225087618880c7006e087406989a90d9e269210ec311018e00dc2d080d313520d64ab382730be626c2104c46f297505b600096ab002200dc3e7816d0412034c10e859f1751087610e8ba106b2559c05683fe843b17d4b3f85372ace595c72f8e7306b2296c4b087171701082606989b31352167c104416dad56004401b83110a963c8c0e6816d043a034c1b7859520922b021b7c311015a2ed41ff81a922262ebc3b28e73009a25845c5421d839a05b406989b282db167c15585f50c09000601b802d0622000484d877f02da08744dc8be5161e2f8c47f835b06f62fbc454907f1592097c60b83b5139e0dbc5f680c717d10dee1ad85ff26ce1d7c3b58fc508de46ac9878c17207e0f34a3583b5060b20dc06c884a843b05b4016889d02da000401b8311043a0c14063959b01a6239c5ab8b5120fe097c4ca4305ab3657141ad886901a62d5c5aa88a9139e2b245a6421d82da000401b821d2b3627f4ae2886901a64a34b1884d7169a1a9c8f3895f16b108760b68001006e0c44063959b2b8a0d6c43480d307062d542cc8915169905b60b681b902da000401b802d17fa08741828fdb03ea095c38883c883eb271c616963109ae07d460b4305a13600dc18880c706f60d6c18283891152095c0018ac9048a305c15b85a1031a273c1da8a791d660f5c1ce8f6306110e76a28819928ea3d2c78480a887130d6c61d81ef139e0ef460b95d514f50c1601b89c7060a27121bdc54b0ad6243455e83058b360dea10ec00102da2ff401b802d060a3f6c1ce821d071211bc7e287691cbe4d9c58d8489162d087601b800102da2ff4182839d0b6208742ff936708a61d7c3b2876b1f8a11bc22291ab096212ec60b85a12956444c4e4439d805a3f6c47088b7120e463cb1887610976135c3bb86e1182d0c162ff8037062215ac2a580c7060a0d6c1c4846f1f8a1da472f9367063a0c6c4cc8447076a456c60b4389888a46ac25d8c170b420ab473c89c4860b2af42cd8371096a06a20b6c16d028906ae0168b7482db00040b681ab0712034c1d4839d084e0c145cd8bab2c620dc478b44278b420f1c454907f1592097c4ca8b80878f2e743678b86860b168c182835b06220f1c2a78ed507933c5c46743c7973a275c74e8b86860b00dc18889af1352153c76a8304873b0d6c069839d07530d6c01b813b0b36164c31d837b0ede266c7e289cf08de46ac5c3439d8622031c84d8037175626b44549451118e3d8c0018ac906122e140cc85a1031a0ed4a3a8a5f1d663d2c78484c487130c4406988f70a9e095c31d88f5018e4a8c47883059e2e58c20d5c16d00020c442b880d316d241fc2a7825704be18ec5b380c725462d8c78b836102fa2b34222416d800200dc0b681ab01a608742cd891907063a744d2421d86b600dc188821d018e0c141c189150b990e0e1ad82871d3a17cc46784bb1cf20c663538b88860b0d6c18889a92c6205f430884d71362) (ReplayFast.packedGroup 6 0x44e00080190aa2224412991a308ae22a4089816d03eb4c9415d94e52a1a001c91586490cd64a74178843d03ea4c520b6c001003222a40fb800100321544089851b112209248d1844701a617340b6821d16a24474112421d8aa200648d1844711220924069851b0b9a08745c0911d0631087610e85510032468c22388910492034c28d85cd10d62e6c88e86a7175908761888551254600648d1844711220924069851b0b9a08720b6c0010226034c0b68b52844b1a9c5ac416d8032154428d8e5b01a63ff400c886b1745044e00085510032468c089816d040f017c7d58f9d256e49f20b6c16d040e00020b6c22502d9082600080190aa22244129803706e6082471b42258002154400c91a3088e2244124811301a62d4c2cf8225174652fc8a4821c844b000400c85511122094c01b92fb0e7a38cc87a8e2d041305cc12f911924c2091a089c001003222a40fb8001022600642a88891049200dc0b680d31cb6468c22383110b3a08245d188a11dae08765cc911d174d082626383db1cd653cc2378775088a1dac9f49044822700040898207803222a40fb41138226000410393ef0032154444882492346111c0698ba1223a1a9c5da420782264fbc0698b830002154400c91a3088e224412488a901a6094c22b820717322d4c12f911d10d62e9c2918ba2840f17d400c855116a60aac5094113806e000400c88a902fa044c0fbc0d3174905f62a8801f15c9044e089816d81a62ea208fc0190aa20c04178811e825b00642a882bd296e0b9c180811f823e079488c411f88ae116c08f832f1e8e499cad58a2c823f0de42c286cb0a65044e73485f5006e000400c85511122094c12491a3088e055c29b87a10f56182c3b78e730f521bbc329860d0d3a396ca7984c72276390c1d7840f065e0d4c19f8113048e097c7b281732232073456f875d1a85044e24d846f1cd20aa415e823f0fba0b64360862d1162142a000c001005a044c6064001800205f40898001006e0c4409680111ca65aac08f8bfd099a05b20fac0111cde22440f1c24f061105b60fa8c1702da0d646188a75034b17d40c8412d8226078c09681a5041207dc2a78c3483ef0874000912b056a39742d69191006e044c01681571f3a15a4a3c830903aa51d4a3d814f03ee081a10ec0011f5600dc0898311046a081c2a78ed71e2d081e48689c7185a081c53d4209800206942d6805f03c6044c1048909187217d410e42098002069401b81e3022604b411a890922be29dc1038c28834b00b40f18113025a3f6c01b800102da06940facc17138e140c61683b52ab905b660b85ff0a0611bc19f87691cbe463c8f38998825b044c00083110a96031c0fa816d182e44ac7d59191281a397415482b5025a12ec6218c3b1efa31020b6c1f5062200042a580c703c600dc0898c1b041205b439a876f0eca39cc112835b26d23f141ed846f087e2712112c90b116e0f6c8f84209987624344e383db152107d618880010a96031c0f18037022617fc0fa8c1700be44ac7d585ad281a12ec0a482091642244461f845306b60a1c5778e3d26b616f439a846f07c205849878a7f04be51aca4c42098bfe052415485ad00be0c442a580c7041208764a48c328413242c7be890e83eb17fc1c78c1b0a0611bc0fa85f52422405c4e541f5850e4cfc48541e397fa044e016847f0002044c0bed09b0b564c9415d94e525ba000c12b824f0cd60bc418481d5038a07e405696da8227044c000831102fa004472996ab01a629845d9801f2a961c4c1ff8191170d05f60be81130002034c5d281a5a8a241fc2a782571cba1b7c0d2861c82fb000408f80010a96044c06981e302fa07d489591911cba0ad40968ba483eb0c442a580c703ea05b439a8e7317060ed47cb90c1175d07d65d588f713a22e1a0bec3110a96031c01b89af116a26cc4d688a902da000c39a8e7329e605f42d68aee83c70c442a580c716d22db45b3825702da091439a8731055239cc76394f316be2b147d587bf16d504b612b812c82fb0c442a580c7006e288451288bf143e095c0b682450e6a1cc4154876f1d8e3f1423784450c9e12ec4ed8a2282db152c83f825704be091472e815f056a05cc096d47503aa198495e4113800217fc089909b2aee16ac15d94e525ba093c33582f1061207540e281f90d4e5b6a089c00102260c4400884cd006e000408980110f9e0c44729811f1cb617fc1c7850308de034c0b688a3076a0f7489d8f9f1741047e2a594231cde094c127811986120ad45764113800200dc08c87cf03ea044cabb94e504be034c5c0899511d9044e01b800102321f3c0fa802d070e034c08f8b8300be46442d682d311e60d6c57787b11732078c0be89950ae60b7c41f90a50aea1b74112812d02260a343aa411f916a26944d4811f06b646440f1817d0b9208d437e922b130e00cc046885283eb07d4a72950d04be034c10483b5043a265487083dd14b508761da88f12ab6232a104c8b5132a26a20fac38f0bfe034c281846f02da0ed489d8fa5174105b64d491c51365046601b85ff00020c442a580c701961f3c08c80d302da07d447d8b8b281a0ffcafc828683eb17d42cb8e41050e3b1c476912b1f56503415484bb13b623e20b6c3110a96031c5d1411f916a26944d989ad00be16b42fa8948823317fc1c7850308de034c08c83b50a0e)))) (q (q (ReplayFast.packedGroup 6 0x1c4413f8f69004a0954a5b82bd1ea2459cb2840ab81020c9c0d4815b253215340d780010e2209fc7b4802504aa52dc15e949d1ea20ba48b38f490202124400980c1015608a42ae804f01ae000419c40c18026030402291c8867315742f3804e864f02040d780010352056c2b841a980020ce40009296825b0a742c8408181021614188812d0a76056c193837d1caa0ff4b1a81a902b645d415580d316ce56c447441a982b630145ff85f903510ff618885a51fe20fe4909843525a2134426583bf1042116422095cd01a10df629d815b2c6a4c242fc87cf152626ea1a4c9bb1dd22fea193c0010f9e0b820a1c01d0a660304b08412da54a117c2a6853b02b604b416b853f0b4a0d241be823a825b056c0d7812d206a4a94288854d08be0c440ab814309be3f0427a861b0aee16bc81341438a9a0c441fe412d82b600047da8ab3206a4a94288846f0a9a512422f81af025a0b8426f8fc10a5a0f8c27a8f630c36188c08086e304923d4415e86d10612091c0ff825f0bb254541eb895700020d043b480d31d0a585c0a1412d82b63a8a086ca190bf2285a040c58506220004086806b00ba0c9c1e584f1025a3954a1585cd0a1a02040f7800100d61eac9cb86ef1416218c4dd450d9fe20fe490984cb07aa107c29885e30a1a4c3a096c00100d60f2c09684f0864f04342c2853b000201aca7b81af2ae2097c193860b0bc258242de460b8b2600dc0bc8b0a864f561c243410d8b0a0c4408684f102b60f2c1938e5502b6280c5498d8c8b9b056c3d5872b0b9a3ba45498d848b9b281c4d0936b14010c9e278815b079604b6b04894a821b1614188800105c204b472a810d02b60c9a086c00105c2173408645ed9d5e034c0b081ef135a2a4c5d745cd8b9a174606989ab15262ea22e6c0d307fd043600082e1021a000406987ab0dde183c59a412d8b0a153c096450b82b657f2096c00105c206bcab8825f0b9a56bc2e8874d0a1600de01b812c8ba300041708001064d173600085a305c116f63d585071d5e38b446245a381a623ca2c9cb23130116162c286a70b130dc43418a988b0b1a9c2b9c00100d606bc2b8c27f2ae1153e0ad853b800257f2291c46f0c6502060408d931526281228dc9af0bea26ca287cbab0bea2eba285c1d121da05e40698c0e8a0f58249cb8a9312fd13de8b692ad29ae4362278c00118e5133606a8dec898b005412c854f03ba4f1c57f44619f2a40541b68460896b153c25a44b985da4c7a0cbc1dd032e085a1f5c3db03de16841f5873d0eea531c8f58396896b0044737825900b616ac25a811b83b2046a25ac82d02a909660cd8258829f0a8c0a744b1861e013224fc2350022127a166c4d10599127e18786f089370064b2f448b8622597a244d1690bb10e9e2a8851a80e30e9c03843eb9c661dac19e83eb02b9121602a936c80e70c44039446d8976233a139c27312d1052e2d58e5d057611b43318245049e052c2f6446d8b560aec72e86930ba24b740e2824f03aa11b41844483802a247223fd207048d11e64638afe88db168c362446b834e2e0a21fc2c9141d10f60698c24884f035c47040658bf60192205c0d511e509ce6f88df3171a17cc13943cd9562305a1e4c0d516c508e61b28c1c83c7305c1e483b5116d070e5bf8047934e011c5cb414d802a076c02b8e5d038614ec9a481c7029a1e540f141c380ae39740ed801523a63d6c280823906120ad484e81c2845308a420143c9982e450c48843c7a46a541477d43bd8bee17f45d9436f8bfa17ec1b743a98bee2c1a1cec0110e2d0e262d28ff124265a74279959713d50e0e2fa8df886f70b1c15e43738bce2c521b7c2c917690cbe4b9896d25f6241218cc0d318390c162268f7685a7093c8eb428d88a643ccaab827312d106762a5824f033a054a139cda51d9a35ca112cb970bea2e4a10ec0d32051082606989be8003000476c420781aa29920fbc5f70bfa292a0fad6eb116505b64c680d5130d05266c285f91b0504b65248a4a823f093c5e541138cce3fdc96b40378bea17cc526400195ea000400c85511122094c8d18457115200dc0fa81130002154400c8037025a224412488a9023e30d2096c2072345047e8d184470622305c08f8c33114a30e208fd6b911423b5c08f40378226000400c88a9186a04b400080190aa200dc28d8113182e22a40a48bed0cea1a9c81d4149800200642a880370a36044c60b846d186504b601b8311000215449518ffd0032146c0898c17112209248d184471f52047a01bc113000200642a888910492468c22388a9006e04b461a8c091852447461b914906e104b60898001025a00644548c34825b044c60b93a9006e000400c8551112209248d184470d4e047e614911d186d00de0898001003222a401b812d297e047c5f789c7029230ea08fc113023e2c62096c001006e055c096817d00321544448824f04a6468c22b88a90aaa05b43338adf22320664184945b04ee3d2424290130bc60de42c4411f822600dc08f812d138630cc5f58149800200640898209039a446479189090c8a05cc4188a76825b044c0008019182e30cc4358bea823f044c00080190aa2224412782532346115c454803702ae52fc0be816d0292199c56f911903320c2408f8beb00020064581411fa97e00642a8889104a6468c0968213023e091a0b6d4bf0d4d) (ReplayFast.packedGroup 6 0x406a837c82b31e84742815880ab01dc29d808102b60e5403b853b010201520c6c7c31bdd036e0bc835b2be20c7406d80df1d69015602a815b040e0f7403e80d50d5a1dc445788ad1bfa12fc25e95790f3a17e41ab83550f1501560c6805502b6000415385fd06f901560ad930b06b205ec1d783b1076657c41b1831d089622bc4568dfd0bf201544b58f71284e10ca02ac17b00aa056c0d780011caa003c05d8faf09c2073483284f50cf61ffa0c6c001031a0ed406a80d326160c9a0c6c15b145217f45204081810206343d78f13077a559cadc835302e607d41ecc9ab14ba50e447943bd8f5e06340fa83110bfe056c52e8ba9135617e472a8ba711e605e41ad95f1063a111c220846f08662e649c78b32844b0ef4112434b8ae2197a0d6c7d10bfa17dc4c1408182b60c4c0d68e2107b2130406a8dfd07d637ec574844d1bf259a47b5808106950fae3d08e850a6e1d9418980d5089a37e47bb92f7222a0ebc1f544c1971e2ea481e8ba687d703546fc896b26aa28a21ecc18d2652056c0d68e21050e1ebc18881f511e607fe72a89aa83eb00041d141ad82b606bc0008570827b034c0fe408183da3fb409e872e80ef01dc0ff8081158e595c00095fd02b6358c2fc85fd035a3562040c07703fe0204b2b8ac6810301dc04081ff03ea2b1a1e4c87f1af617e46be41f5800257f40ad83c903ea36321e4c1ed000257f40ad807d0f7a0f241ec8d8d1b0e17d42fc83e123be36246c586af0c950f6618780012bfa056c21a954b07950f2600095fd02b6267caa5814884133a141a741ff810201dc0ff82092cae07b400095fd2b4a092475e815b00020eec1ca8e9901aa25ac8a392408777056c1ca899f09990e565d485fd171d0ce619c8b7284130004afe96572b4a09240f6815b1d7a08242d284871d3207444618fb5148217d451e42e7ab4a09244cf8b051d310826ad2815b035e000416b957104be0a54a6294c304ba07340e882cf04123a6c52042098bea0aac61a41ff83fe0b9c1ca8209000257f454996091322451c46d439584120004afe87a11d0a2bcc1a7c17b1e36583a104c0012bfa056c103c209040d07fe055834f000257f40d78395090e07fa1cac0012bfa056c2d294bf05ae2bcc3cd9570869f17e4aa58afa810301dc0408d69000257f45638d5b02b606341a784ff1af90d3e0c695a91ae907d62fe8d74810301dc040855315aa595c00095fd02b6569412481f515660d261a48dc12a962bda1a4c5f90bea552c6df41f583da3af40ad8e9903a222f47da885e810301dc04081f485cf0004afe815b040d07d60fa965725d10a0606a8ae883eb0004afe815b03ea084c00b820705020a9e06a8dfc85032e5c1de82a71715084e00095fd02b6081cad282491d3207441408a30840f081c57841f5800257f40ad85fd0bea084c00b820905ce267c9c880d303ea305a173cb7f044a0a9e2a681f4842717f400095fd0412569412492411d3108262fe8ae881030204b2b8001074629720ffca9313210306aa582a681570004afe815b15f9020600095fd02b602046ef818d15f902062fc954b1bba063457d4077810202ac03b84f0816b155c3e640779ab602d418781ff041201dc0608e5502b621fc83e834502f24092060c15b10fe03049cb907c8183056c43f87ab1d5e39047bf8a0914162814239952f03de1ac4149834525fa0d4c2e1865302e64ce4500407782b601742d28ff107f2484c06080250c8a5a7403b894e8183056c104887f2d3a03040f580311c823914a78830f01aa0e52104c30f02b635f46bd85f9041235dc0f7857d042508260ad8d7d0bf20c3cb4e81eb0412084e4ff8e551fd6251a104c1d11c7507fe05a830f02b606bc00081ff04261c4413f8f69004a092416282a904121f0c1738e552ca252dc8b342e782b616141e4817b1dd20d14502421382b600046bb871104921f0c6b9817b1d764bf20ffc15b035e1c447b480252d3a0b1410482e703fe592c18440b59aea0d3c6ba80b50776084c1a483eb20f90d260ad83491b2e364c505847303a243fc7c38fe6869313041ec8a091b22074446e421382b621fc0d7834900aa02ec2b98213048d0d260ad887f01ae0004057834887b31edc83e43bb9aea02d42e683bb02b613fa1ddc4c100c2523c8a183d902b621fc29b87812c1225444408883077654ba2e6c15b10fe17345058ec912a517360ad887f07f72a4c1fd40b59aea0d3c6ba80010b9a178405a8e550873150454240b59ed20aa40ad84391c5e056c000894d016a1f0c6bf44398bfa10e46c945e182b600043888f6904920aa42c287c30792035477489a08b9b35d42ae85bd80022a122c2c5fd29b6282a2b9c25f0a19084e0f382128a1b1e8c7b2876b1c6605cc0b0943903d60d4c9c944f582f63eea174c25f1f59084e15e821305d21c7a278c001015602046378001164908267a882bc81570204055853b2b5e08221b9c5fb0bfa2612104c20906e653dc1c4968701aa13c49cb8ec911e913c60ad80c08713056c0c74373971e53dc514837302b603045544373ac3205e4267433981a6302a104c209067226ac0ad85bf1dd2000406b80af162d0ce606a820986e6056c000833904123ba41bec0d3064d0ce606993ba864f02bc60e4229a77616dc0e88fbb01a60aac5cb40c1804a0e22055c0ab29ee15cc0d7800100d6)) (q (ReplayFast.packedGroup 6 0x56c2c480b7017b034c5be85f916f502de60985f9182902ae0ad86a7021a1ebc6d185f91b4101be0ad81af000215c4580406d91ae129c460405591822a4c4b94037806e14ec02a806d000201ac08580aa80db01b403b853b006e000402a806b061e02dc03780bd1c823914b048e55054d02f61878ff107f2484c21a90af075e13747bb852907e2145422384fb0ef901be000806b00de02f49cb8a931c0603545d740bd80de1e84742834f0f4638cc000806b017a03540ac8e2d135902f62ff87a31c6639047638e45144e28c451581ef068a38b40bb817504be091c15480b5036628bc0e786b104c6276c443867f0cae139a037c7a11d0a0d3cb0485370e020004035830f242610d41d78f77017a0744549806f01ba2e8205ec30f144e03540fe40b78f4638cc29b8765000201ac18782872ace02dc030807d1caa02f406981591c5a23d205ec05d01160004035830f035e055ca838fdb1216050c0f78e2d121e097c05e40b78a6e0a1c78387a31c661d94000806b016e068406d9397152630fa0d0c7ab02b217b206dc05d01160004035830f035e055c4e29507138207bc716814304be272405ec24703ce44d4a9582bd07ae516cb2a406d80ee14ec01b800100aa01ac03680db017a042eb0496570215036e000806b050e595c08580abacae17440558a93131102f6b2b8ae901aa05b45498a6480db01dc29d803700aa01b405e800100d60c3c72a80db03410a9e205832e83431e8c7198e411c8a06bc0009609065e55c412f8e2d02c3035447a406d800201ac05e82a7003a01b43d18e330f423a143d581591c5a0d2a06dc31324260ebc182406d80ba390472285370e020fe490983af1eee036c0e8806d034206d206dd383215502f63d18e33000201ac18781af050e55c412f8e2d02c207ac06d8e55017a242c1bec0d311e902f602e85a507f2484c96892f3075e02f47bb945d088e45ac22040db8f4638cc00081af00d655c412f816103d638b4143805d0f423a143d583132856036c00e834b1fe20fe490984cb292202a21a5c5ed18762c6c88a89c481b70174000806b06960fe406d92f323de12221a5c5071189036e02e85a507f2157497991690bad013639385fd075100de03b853b00aa00dc02680da85cf29cc4318af081b7000403580db0bfa070206dc00100d62f5c26780db072904f606a813c84df380c2fc8e0084270354267413d91de17f447d404d9e260134000806b2a96084c069813d0bf22f5c47d413d97ae04f2109d6b5186d042e5eb88cb01a62332026c04d00c20004035830f1caa01f40458f131e0e0004035830f0626042c17395f102e6084c137864e85cf022c187810b0286084e09e85f92a0e034c47d413d921e034c47c410b83fa041e069890680fb18c41fe404d809a22cc39a800100d60304000806b061e06bc72a957104be057c0bc807c809b3c1c000806b061e04f49158001035e01acab8825f02ae013410c8213018207b4ad294c304920a5475e825d059e0b9c083810b10710b9e5eb8910842700040d7957104be17d42fc899702c21cc472288632a963102026c00100d60134a8c418d951e30c2026c30f0bea06349c7804c831b2e740698c2c827b00040d7957104be1d9437d842b1caa000403e817906b64bdc01a9515063613a430180f680fb15c42c9403780ee14ec02a800100d60c3c01b813d00fa0b9c0e89313042606342fc85fd086a0d2c1dd8ae686970744193870125121d943b783592616267c7f4833d063a0edc1dc8a5911161142173c07d000201ac18782130bfa26344cf834b086a0ec203ec00100d63c1c789807d26260b9c1be8baf0bf2552c5d642e7800201ac18784352a960b9c0698ba106c717e45cf42e7986217e4617407d9e263c1c000806b061e0ef4173954b00fa26b44cc898713661d644d8407d86c60df4069807d139659344e442e785ce263a1dec30f086a42c209ec13d064e457a0c7c18f0b6d0ec651385fd14710c9e3a087290f81050e2a3805d0626050a09ec037000201ac18783271e0e3c4c05b813c82872ccc223845908ba0fdc0a1413d827a4c4c1be8baf173623d42fc838117590df60698c2b121630fc2fc8ae0827b022c09e8363136622d42fc838113610d8e06988b72a0e17e41c089c8816f3c4c783805d0bfe0c3c2d29213086a45441d7835706aa1d9418f842b0e02022c09e81d10d7601b40378175016e037427687830e1504f609e89c0864f0004035832706960744989818d831a2ebc2fe8b90831b000406a8e030bf238040c68f69055213d21a5c34b134e17f44d9434b8002035451585b71fc61f0c51343278eca01742d2921322a20ebc1ac831f061e10d42ff843110fa4e3c8a4414387ce4f7418f40378286000403581af064e55c412f803703a253140604037aa9600da193c65f044a035439386c30ea1050e000806b064e0a9c0a1800100d60d2c06983712ddd0d2e28d93130a1d0c9e0d780010695050e90983af07f20074000806b035e050c39a83272ae2097c0b081eb2952039c2b88441006e111c0e888248287484c1d78ff109e6017418981af0eca0c7c223832728561104ab880e708f6050a193c1af06950a9e00083130036191202ac05508d502061da885880ab01dc29d805502b20204b0487ab00fa056c52e8ba911e62a4c28689aa81031e84742834f0102) (q (ReplayFast.packedGroup 6 0xfc0f6827110c637f201fc02d15d100a629d802900dd006e29d806f003600fc1868e5502ba0354b0488f2807f01bc00d853b2bfe00a4b04810c8053056c0168dfd0bf200b41648dfa803701bc29d804d061a006c018803f00aa1eac395802900c603541f9920b00da3ba49cb8b9a80db07f44d68f6f1d1900a600d805500523ba49cb80d505062e149048b808053006c02a87ab0e5600a40ad834f0e3a07bc519855924120ddc50f8f57148d01560ad806c807f14ec026806f003600fc3d586ef0e561f04037802d145100fe03780290a7600b404083f3241602dc0e88055069a017438b803f015207ac5f380dc816f018c01680011456289c0f79241221d020603780290a76056c0168335017a074419380551e5a373c2fc871a80ab056c01685630ab2157c43e8eb904dd006e189800100aa006ca1b405582b6015403680d72c12078a036c4310bfa17ec036832701021d9418f80b7063a0ebc1f9943706a6539a05bc2c91bd501b601682c9031d01560ad802d00da582402a406d805a25ac0ad8179005a0b24114404d8a7601bc036804d016e00b41a840b782b606bc00080b70046050c8cf855f150102deb5e815d002e035405b800102ae538414740b781aa1cbc0f68a5c809b01bc29d806d016e013406d81d10fae056c01681b281b702dc02680d713750136085958501b607440268ee91fda422a026c1d12b0a056c2fe85fb009a05642a684611e72181c1d785bb0422124c6f5404dab0a056c016855f09b60eec02640db821656140ad802d01b6598cb46816c82c30d74615410ba9ee0db42da958502b6042c0e881611dd24e5c3028c2b0556384a0b0c0010bfa1f120acc5f70bfa056c4148eb91c49042e00080d706ba271206dc02d03ee063c2b184da816f02dc06d81790d7602dc0ad8a0b0bfa0fea06dc15b12a622ec2fe81d10c0a0aac48040b7821602dc06d817902ba11dc7a190a681b700040ad815901b64e5c0b040b7821602dc0ae8ee908ee429a0aec2c9071102de01680b682b300b42fe8373035a064c4bb413d81aa23c2085c55f00c616f205bc0b71dd2036e06a88b4816f056c09e406d80de14ec05b815b005a06bc03680db021605646be8d7717f235cc15581ef24160ddc72383d71b2a0f242ef85c482b3008c016836d2b0a050c8cf8c1d1bea158c43d8dc510fa4162085c0db016e056c016810b1afa35dc5fc92fb0e7a38cc97e410b861a056c01681af0286158c72a889b02161eacb4686ef05cd042e0ad827c81b702dc0ad802d01b635dc4ff81ef272e07446ca83c901ba3ae40b98d7306ee2f1a06dc0b7005a0cd4ac280db021605645738def113e215a06dc02d2b0a0004a7b827102ba036c1b2415d83a2457a06dc17b02b63ae47dd82ab1c0501b6037853b016e00b406d889b00da05744a38ec515850576016889b02b606bc00b81cf034205e4397815d1d5e081c1e190571bd9081e01682070b5e53d2103cae71bde37143dd8df48343005c0d041cf805a056c88d87311c8a267c173410b835e05ec4f796190215036e037853b016e056c01680db1aee251c23b81b385920f2206dc06f005214ec0d98e87005a036c0bc81cf08ee3d0c51541cf82f2056c0168001039e1d440c781930761036e0ad802d118225cc4b688ef01b625a4344939702e60dac4b78bc710e106ce037853b00523a1c0bd802d01b606cc23b8ee9145506ce0bd802d066a06cc0e7c15b005a5864164826e8367056c05e40db918225b40f780dc816f036c05b855f00c6056c01681af0002055c13895ff0366050c6be8d651ae640dc204920a828756140a141b3816e57fc000806304e2157c0ad802d035e15ac0bd81431afa2b0c15585b8828700040ab84db21ee55c407287eb0f26030cb5640db816e00b406d81431aea00b400b81a102f206cc39781ed15d106ce0ad802d000237b4abe819304f9068601694e112d1050e06d802d02865a34574414382b6267c10340db805a02dcb5e8d74816f036c05b855f02b600b40a1815903a206846b98ac306ee54a47f681731b2a2f1c1e441a1805a56146f64159805a27fcac28a268287056c016833502f6042c4278ee91586136c026410b82b6042a086c02d12d5036e05b806d805a0cd406d806d02f2056c085952905022962085c98d03da02f4397406d82b600b4000894700da25a40d6819310e1036e085810d01b63ba2086c98d01b65a32085c8c1109e235a05bc02d0b6a02dc1b68d74816f02dc016833502f2042c0868f4313fe3b44513410d82f2056c35d802d13fe3b441d8410b81b63ba451440db82f2056c35d80bd887e063a05bc02d00c60004477807d81a609c203bc001191501be01b885100ee01f403780372c1202dc06d8955001e5824b2b89550e2e2b4205bc15b14222a4c6dc4077806e214401b806f00fa01dc06d8da680ef01dc01b806f00fa02f40ad810b016e2832085ca1105062a4c6d740dd83a23ef205ec0bd01b7018418896092cae02aa05ec15b1422417c05bca931b4502ae3c3895680fb00dc03e406f806e01bc03e815b015628d46d740ab8bfa369a03ec00118f901be01b80770a76056c000806f015601f4aa5822d03da56941248ebd016e2f5c05e407d82b60c4472a80db00fa0dc405b84d51b7617e46de40db82b6000435380bd817a0b8205bc95b0bf22562055c0ab00de) (ReplayFast.packedGroup 6 0xf94a178f4f08461084028954b01fa514c37540cd80be435406682d10be10ba64fb80d506450b9e15c800f07de07ba168d191207e51ac0284085810a240a162c90701a623c2077c47b04d603ba15cc5a312110ace009925b07821e7a140c2b31746034c14042b380420a0406995f885030a042cb8c32854f07bc0d0802127ed0a060108c38829707bc010814b026a0a0411a837d27d50a0609a830f029607bc72a81c7040308045d1427181a62f6a100c0d31865071e00e805b04160fe442180a8826b04d4010810982122e0a09ac135037f0e8c06e81bd81a6013a09ac0210269052e0a585970042461a0a5c0212bf104d60698a14823b017c2f780bc82370004035402183de55dc0108271000207bc08d892d002222a40a5411b84e20a04010c27103de16540a38021023604d48fe411ba96609c2010c59503de09c408d8021000e06f40c39433023906f60f7827123f6001c2ca811b0042051c09a81bd038a076408e820f061106f60f78205023904d615982b88043051c0c48021286604d402b83d3038e14e4871816f040206f40df83091fb20b448f6906e838f04d402b83d3031200840a3886d239a06f46698308826b59ec09b813507a5046e13881ef0b2a016c1538147231646641018e4b026a071c08d811d23620f148eb42a783de09c4000828106be076c49684b500b6000474f9269079e32f41888469213e20449fe8cd68503000414c427183de09c4285950d01060a62138c50b03de092c137d06d0659098e06988e48497462c041423f81a62d0a0f7c1ef04130004104806b02b62b72116c3111e7508261048229961a30220c7d40f031d08465ea89388413167c5d480d3181107be0e781ef0412187c2b0803d01060844b2e86bc8423082449e859f12f908260e7842f039e084410485950106062400894b30ce24944778909b08fe59740a9823f0a4908460f781cf007a0824aea809f00221c32104c93d0b3625e2103c0190e1907de46387e326020b1479041ef839e07b621793b883c71bfc22041cfa0da2f620e0cbcd01ae32a20d9c38d179906b606a8b3683432a34041416d92621e340b6419382f605e44bb416d803625120aec1c11bf9037606e80d52d3e03720accb3b01a62f4209cc14b04ae4b72086c59d19ed03760ae853b01ba0434594800100d6157c29f813902f627dc5b88b97134e05645a7805f016e478c52c86fb136a236426741398aaa08e2086c55d021a10f45ca410d800210ec2aa855d0472043409c859d079904e60ad8ab6821b056ca1085f9236a4eea06fc00118f234440ad81591b2d03761a88555035a08e42ae81ad02da06840ad827d034205b42ae855f035a037406f81cf02b614e408681932d2604e20c9cdaf0b3a366209cc7b30ece05ec1ac9487063a15d46e6844722f61c8c0d9410d82f6056c925853706b239cc6cc9495288d037e086855d0abe03740b681ad0342073c0ad85b10326037c0ac81d1109e443c56d8af081bf0d640bd8d3901be3a34961872281bf22ac44685ff0492037c39a813881bf0d643b787651fd211c419e8879063a142420783b901be1e5a0c9c15b032636ba086c55f02da06b40d0810d146d073e6d3817b02b614e41ac924b039e28c40ac859d13e2043450d41cf82b6073c0868844839f0d640bd815b0a7e4fcc02b91332812111c3b887670f660e4c2ba81b31b9a45ec39141ad82da0004afe81ad02da15740e780d516b2056c0ac8bb4806f14d401b9076839f05b40e781ad0aba155429f81ed03c607bc02d86e502b6035c53e95a9188907bea048c1e83db05b40e781ad0aba155408681e381aa2e7a0e7c1ad0abe157452141ad8abe21440b6800101ba11cc0d68359211238f43b484471d0a1e64afe81b39d1a05ec12485750ca657020d6c5551f99068629d816c8327056436d418f800231740ad8d2282db057406a8561168105762b08ce28287034c59e40b7841648e405b969c821f035c5ef410d86b214fc02f918c81bb157c2ae85550ac20374000909f021a043c59e8b3b167e1f545a3410f8ac2037400080d519c50436000810a81bb0d4406e810d01aa043cafe855f0aba15540a1831882b3167c00d41438496114c3e592c51b59043e06a8aa6821b157c2ae85550a7e04345ce8b7917622e4c598835908e642240ad952f295a1dbc5d9859f0b3a4e04087805f23c504362af855d0aaa04345c68b2b172a2dc40bd865506b215d48dd87b304923abc09cc2e9048504362af855d0aaa11240868b270d462cb2086c10d0aaa1b5a086c4490abe15740bd810d286a2dea086c17b0abe48741ac83a5162503762b080dd02172ce406a8cb881bb15842aa855d0abe042c06e85610abe042c84f810d01aa339a086c55d0aaa158406a8ce9082233842f9865504961f24af0410b8fda332206ecb45167a2cfcb108b4681b7035467040bda8f6176411b8a44816f017c11a83f91fe2082c33c801d0d1a176411e80a8810317c4350406da66e0eaa02ac5ad061e005cb2f8860809b0354472403f8bfa08249da40298bca175a00dc53b00de006c014815d2cae00fc031815d009a015423b92f080ab15bc5f0404d807e057403180d5009a4e5c52f404d805a05b201fc15d2cae000406b835d0272013a014c01b00de00b4014803f00c6226c38e403f8052006c29d806f0f561bbc0ad802d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x19442ee85d52c6620ea114c0c30a7a003c0ee91bd15fd07be0628271018600041888115061e07bc262822883df150c2a082850d92194412585dc818b09c4061800106220454551853d0a8647741878541042a2bfc18082f505e612e414286510522092c5e985d3102e1fec0f7808f0cb21fc40628f0485230c4418784e084e3030c29e909b08f103a629e8543018647741888115042a03a2133c2f104ce48bc07f8f5284cf0bdc178949681470c34005830f001e028a125c30d00160c3c007849101471014297841d082e45da050c30d00160c3c17980a101461484133949b080908a65e981ee814b0c34187821f01764d7c004800b014a14842018217882e45e2053c311022a0024005800f017639fc05382f30f2a085a107c407199d08265578cd8840b081466383df199d08161f083dd19b1080e10c830d061e087c551830b196e50ec14b880283df0c44185909f08d220720f6c31100120c3400580a7245e146424a41d980423ffa0ebc0211ec90726010872e821300847ae40c3818603c413581ed0485030e00585430186091c122827702123c440e44109861e150402780d702120c3c2a081d7009d030e084830f0a82013c06181d903af008400d83112b3d030e005800f056a0abc18480c303ae14020f6c29f053a1932084c30f0a82042402741df859e1212084c311022a04220ecc30f0871072e004800b05da0bbc052418386220c34187821f1542200a08ac53d0a821af404f40fb8522045407d82f9030507060108536837f00843d1418f86125114603418d88be40d495283790c36185ca49416ba06a258c237816b04920504391876b1fa63f020b5d5270489054eae78082829f458412341378afe159409b414b856e0ac4790414380420aa412282470492097c304867321e104d609a8139810648ac066cef121363c84a59802b2cba4c043f1827b218a224c29280cc826f1af442d41358a9e2a8a092c02106e904765b68f1316f9043655d8b968213035c0a140cd81d603cc85f829f029d03261388b428167094c1204071853e0a8c0a94021804202ccabb80708043008405981090b2a01c406680c917b10426010807101664fdc067c1a1028e3974a599220819b068402f80cc8193165403880c9034202cc02f80d3019e0336a75811d29664ffa064c02120d901ae37d8031046a032445082d501a6063446c89b28043008403880b300be165429d900f02122bbc76c8179000201ac09280cd17fa0c944508963021a30dc6148c352a7e1c8c88b4125816601c4010805f0b2a14ec807810915de1f3c069810d821201c401080b300be165429d900f0df605e4000806b0062033c11a88a1019229745cc88d91355042657a8ed881fb30340a28ed8819f57e45d140cd9866165c61c40c9846a4b4427583c3002e033c4e9407180e208240e74071885e008403880cd0b3602cc2ca8e1d023633c407e810d1c160d84064891526e5032606495d5010503f658e85da80e303342cd80b300e2046c07e941b1dde33c207ec0b3019a01c408d8063085e3332066c0b301fa018c08480cd031e3292066c0cd01fa02cc0928135297e308209ac1250212033407e85550166165408d8ff319450496010835b0212033407e855501660c3c2ca9027024a32ac6a28001184605e478988452be23e62092c02106b60424059891502360702084c0cd01fa02cc2ca803d021103f606696a901f90436aea81099dda020a07ec0b301fa187a066c0cd021a4d5c77780b3019a03f4084410d816603340848063023610bc65241098166187c03195b4819b08a406681091dc610bc2ed4109816603f608d8caa819b02cc08d80211592264c8ad91ab088e11bc69e8fe10ed2397c9608cab0166020c064842f26e5032656483a680d304ec33480688167032405980fd019a168465540cd81fa335a064c1ed016711ac08480cd021a051c2618135000e47ec02d805720a618540108599147602cc70585eb024a0d8406481370fc215947db40c980420d84018808b07ba02cc3f0821f019220cc41781730ada0e1c41a8ceb054247ca09ac109021a165409a94b323f904de01083dd06c2025476e9578826b0aec066410d821203f40668139053104260d0810901fa04da084c2e1034241b407ec54f019b042407e80cc8213376c9f781df1bb64fbc10285610b2a06840a3800723f64dc4107816b061103360868cd680430084066814b19ae000409a4021804203340a5859d19ee03f60008ddb037e0422078c2ff003e09ac07e80f123a203aa0e2d4090b9106ee06b818985c20374027414b8b2a07bc0d080cd0042376c102814b000e47eca19820f1e4205ae0ec82af0389052e0f78021019a077c6ed411d834253ac10281cb037615842f791a4819b07bc2ca805f023a03340d081db23ba53acb3d82a6819b04740668bd71259047608e814b019a04de3ed8ce2823b052c0f7805f0042165404f8147026e0a9ca758205023a433429583f50376311a09bc1892cf604dc008815307a60a541019458823b017c125856129d6081486681bb023a47d49ff816b0da10a9e0108a688297033401081ef22560ad40a582a70d364fda0a5c59503de0334217814b00a20a0613188fc829707bc24f814a80a3017c02840cd83de017c2ca800102960a0415c82e71db20146166912b21aa464415780cd0a62) (ReplayFast.packedGroup 6 0x2cec046801b02f2057c5bd8b4b0e6622843e984e316ed0566593947f0e4638cc7c78b3b2c0e020c5bd8a8d0bf22a4c5a5403988be1104037866d0a9a45b47b18039278a40ac8b9862104aa1aaa01cc06f0cda117c221844122da512423d8fb51ec604047a89223020a04d422f844108860de4a4986170a9a0f8c0c78acb05c20c2c0c685770a8a16041a9806f0cda144436884bb08de2acc48b944902b2228415e824701ce00e41a185d903d61cdc5a0403980720f5c19d876d0eee390c66b801b16990566170846f0cda00b4afe84030b5e0cfc3b687771d8e056499492251f364bcc07380b1048e537c1548b4313b62d1a0accb1119ae26943c88b84826b01bc336845f088604147e0408d95963ed42a686850cb20632037c06f011a117c8b69223091a0b5c751406f811a01bc67b41058a9a117c11d82d6811b01bc082845f005a023409a815906a60cc40418cd7041e33320acc08d020a0afc046816d011a04d416a83af005a0b3c0ac42d5811a04d4082845f005a40d49528f4d08de12ec0418cd7199a0f7419d82d19cca029a167c1b507ba1dd43b595f706750afe66b816d9596020a046cab308be245c2a69449254a1104b15808d29260de48b693c50d0e05b2046c54d0f12006448b95d508be0cacb15963728924a9467280a9032607ac1d784bb08561a94afe950d19ae01ec05d877b0dde02341c6419383f608ba037c54f00dd05b6a4995bf01ce091a037c001005a01bc5be83a3005a01bc16b85ad0036348a037c06f057e05b47da896682db0afc0c982bf00de055c22f90090b6625fc450816c857f153422f82d7057e1dc4221839f206a599c1954193859e01bc0ab8fb5032605ac0b642cf80de00047da892080df14ec167817908be1104221846f057e1dc419f835317720ebc037839f05ad01be15f877b08be110c25d802d00de05ac05d8d30859f05e42a6845f003640d42378fc702d6350215fc2bf1f6a006c29d9395128a22844b1897f0b66259a15fd4cf0a9a117c22093c51ec6529c31082550dbd02fe9c290a3017d0ade74280c6815b45b41b880ad0d4e0ca48a442a78c86020a151c37119a10a8622485f701f1049e1ac8126807f53cc73a875c8043008401f401b8042006a14fc021064d0a76010942080df00840374273804209ca14cc0212aa10a36010828c852f00841b442958042477a148c02121090a1e01084c882cf00840b3428580421b4a141c0210d2d09c601084b284d30084ab2426780420e42076c02101d90966010831684970084ab3422b80420a0a114c0211cf108860108268842f0084313421580421eea107c0212cc9082601090f2840b008482f4203804218fa0f7c0211d9907b6010874c83bf0084b0441dd804256e20e5c021223906de0109106836b008484841ad8042511a0cdc0211d01065e010913e83070084889415580421812097c0211c8d049e010952e824700843ee411580421e9207fc0210db103ee010940481f300847bb40ef804239ea074c0211dd5038e01087aa81b300843d340c780421e82062c0211c81030e0108396817700841cc40a780420e6a052c0210d01028e01085c6814300842e0408f804206da046c021036900260048e48810f44ac15782b50b5a017c86a830f1c924b4427582350be20c24915946b01dd01fe01088c880f7547c65540718042123a025c547018d01260108720808b17e4021c021050d003e0048e548017003c0068009801e0184018853d061600241888115018604ec000800b033601c48ec825923ae012403c807b08d2427c15087f70fea20443fe881f09de129406c80fa801714f42a180c323ba000418881150616002c0078031010e0114262848303ba2bfc11480a5033e055415f8215059e1994234909f00fe20144058801103e010c16d8221025e1fd2022c0870a7a150c06191dd00020c4408a830d061e150401882d901422a8c022812705e60bbc17b804b0146177410281831006206c4048815035a18e40f88cf880972a8c188830d0a860c3c2a0923701c654842ee84970956081440c881b10121fcc31780f8808b021c188830d04ce023402580c300020c4408a808701422a8c29e854323ba0024185830d061e15040078277245e594ca4b962902a2011424a807b0a4e119412380e90bba080c102880d101e0c54409408d810e028491b8277245d012e06180010622045404380a115460c342a1830f0a82012c91782ed05e20b94047821f0baa106c2028513014e201c3fd808d0fe1023e1868543061e15042ee80ba8097021c004800f011e03fc254804a811f48dc061800106220454551830d0a860c3c2a08f53092a144404780a701d258cc05dc20510061fbc04687f8814f1a645e9408f902e1fec04787f0814302ec09181cb245e07b42569496810f002400580870176028446a80a5818614f400781dd15fe077c0aa40a1810e029c052830f061a021c053935f017614f42a180c323ba0c4408a800f014203140e5922f042e11f2062c53d0a86030c8ee8311022a065a053c53d0a86030c8ee80a6810f14f42a180c323ba00041888115061a0c3c5518271010e087c10c82050306200c104820f2b5232cc0f88cfa810f09c406183110a7a002c1878541001e031412584c50906077457f819f02aa0b3c0f7822b09b2021a125c30d0a860c3c2a082850d92)) (q (ReplayFast.packedGroup 6 0x9fc5b541198492090c006815b04fe0ffa04bc0cf001a0004afe817b02b6442c0a0872b012e2ebc2fe85f517222eac016803916ee17245b34097801a0004afe815b019e025c1ca410394ca17f452c4097801a0004afe910b0c0207cc0ad80cf02f60504395825f0e461dac016932900b6040c2fc8097020b0dc45bd4097819e003400095fd02b6097c0bd910b02821cac391876b0c0207cc994805b020617e42fa85c9012e05ac1b88b6a812f15ac1ff8b69012e3a7c237968b11ed040e016856b16fa17245b680391d3e0ffc47d96e1012d033e0068001053a57f2065d27f05d64f8422240c9878a5602006c00d0192051c13d9457023103260d0800c817f035c3c2400d8fb6003205dc2b71e1900360068ce280f30ed4150400d805a0034666402986c204fcaeb87231d0a1eb406386290ae900360148cbd017600c406480cf19ae032c08280790886111400683ed0802404a006c20b06be48e4163805b0622009400680a9003201d203ccffd04160d7c91c805b09761a3408f846f029a0f5c08180bf00f2591a0a6c2d1068102fe105835f00b617640818237002e02fa08fc68d0882078c27e82d707da040a082c03919e633dc2fa80e30e5607043b780c9019e335c05d80cb06be073491c82a90416016c01888a119da0d847df829908de111425d8123035a1abc8a581038bb245a497940bb8192033c66b80bb0206032e01c80cb19e5040e08180291671040e0818cf3007200a42404103819e335c064802901761204065caa3020a069467b40bb80520c4405d92690936248a05dc0bb11ca00a405d8923007233cc48980c906be07347868e85023e031a05dc02900b63a7c83840298192040c551923906be0b1c10585a70622033c66b80bb0aaa21dc67980cb029a076c4729269001e00a44ce83d70335076e071872b039a114c78681db01f105362d3855510ee047c67940cb817603242d3855510ee33cc0818aa30196047e2fa950d19ed032e0f78b40817705341eb8ced02062a8c064835f039a033c66b835901961724467872b09763efc0ed88790ec21ddc05d40cb819e335c0818aa301920c441ac811f019648e41af82c70416016c45c92691ca6007411ac0750151076e0678cd727fa06b60ed8c50829b0c440818aa301920d7c0e680cf19ae0a14143892b24d20532061ce61018505360078cd713c22cfc1da81ad0e06395c1704103819e335c13480cf19ae0f74142831102060ed4b17814d1c92098c1704103836a21747ea40cb801e24b2064c0cb19e600e40678cd70206032411a8bcf2d56411c47e89d1136d08d601c9061019e335c1ed82572d564b7467b94f30eea034c3b5936911c9040e06782e1047e033c1708cd7020633dca798e7301a60dc41784103819e335c1ed80cb19e658ac06782e1005a4b74a86932505760b6410f922b00ae040a065c0cf19ae17fc06580c905c208d467b92dd05b2498a11ac5f5139904d61348cd6819733c40678cd70bfe04d42fa8cf70b56032c99792dd29ca0aec23190a91fa2191cab690b3253904d60678134838f08d400781c685eb003c4f442f38b5a071c02842ed80be16b486a80d10be10a5e2fc829681a316b4543852d00be45f422c82ed1f3a12c422093c301a1033e17980cf17b10bce067906c85e3065c5a342ef8bea070465e8ccd15de24b2166c05f059a0efca1742ed88b21884255844085cf13448d6875a835b0ed43bd876720b606b201bc42b006d02f62d380bc82c302bc0b042db83121c9216cc9e529c9019603283e882db0bfc0b64137826e020a16bc01710dd0b560c486c684cf00e43244217842e0702114c5f704cd047e23682288233047c08c42cfa26a4f6c7be41b18b5a06c211dc23b19450afea7180c684ab44dc06340678716019a0f2c307060607948ed42518a4214748e0423b807233ca110c0dd223d083e06e856883ab0f54036418f8c26517c2798840831b009c041416d85fa0bbc98d41598002097209ac67519ad020600c925b24ae155c2a8825323460c2422d819902a208dcacc81d5290614cc04086a10a2a134c7aa8704820b3ff401c8cf3154602c40b380d313162f7a058c03915460e3c67981670d4e2d1a037c53f2bd900e601c845f01620954220806f0cda153436f916d278900e622f80b104aa1104037866d0a9a00e429684ab0d56186a046ccd70036345201cc45f088601bc336810500722b2c1d140398162092401c808c8163117c221854d0c4610a4122408d88be110c7da844100de19b401688eb011a488c472801b08f6239c08288a111da4cbc47a408d9f6a2acc45a8acb11c601bca24808d2c0e068447c876311cd02365658fb511c600b4475806f0cda2394147801b02d6239a01ccacb08be1104037803904be023405881352bfa2b2c7da828f08be1104237806f0cda15347e38b3f003605ac5a84135805a2c9c59d81df0bf2554a058c45f08861104288806f0cda5124b0391e920560b5c26f408d84be091c1218acb011a156c153408d84be091c154824304a2079c22f8443088211bc5658fb500de19b448b9449005a02340d5847b020a594409a8f5101d60d4c1bc96012c1a49cca4982e1244a22849af95fd25e60cfc05887690eda1bdc763803302f22d1c66b8b430bf2088201cc45f088211bc5658ab300de51240168039164e268c0ac8b732446) (q (ReplayFast.packedGroup 6 0x26d40b0816b0b2605ec8f185f50be601ac62240bd834a017c2d6800d0236435426584d1225603e415a9453021a3d8c18481f928f602f411b91830a3e03420d6d12b056a4b4416684eb05da1164b00829a834b06945c141ab812e06960fa800c8347003c9944085801a0004016842b010a066c5b74085810a06842d6912b00be003408d8001005a043420681c7245a068c0d28c150bf251c460941a5805a16b402f81a1001a0004042810d081a071c0d1811b01a62df42fc954b16f5068e00680e328120ce2042c5ad001a000408681c7010a01460438050810b003400081a1021a071c2d6805f023600b41a481410109068629d800c82830504006419b81a62f12053c3dd0ee21dec3ce8fa7014d063e0e2800c82d705ac06994e882d7034c620416181a630b42fa8c30825b090c333812c828f017c2d6800d023640a4071872b1d5e4b6c4844141818e0ccc0df41338bea0afa08fd025128d04360868371021a3eac25d912b001a046c154811d0266047c61c4133823a30da08fcf7d186504760698096821b0ba404b406d80be16b4006811b00da075420b818f24f103e6157912a81d3035404bc0e9012e2e0a051c9b511e1025e07c80970dae003400095fd02b603e408685bf00be16b402a811d018a031c06c81bf1efe3a143e9876b1c664b6c08f813301ae2c7c4708a4f0d62050490581f307ae028a099c00d0b5a056c2df81bf1c66017c0638e8525b6047c3b580d90fa604cc21380d70283017c2d68b1f162611cc3f3834104be0f5c3ad934528be145c917411f801a056c55d411d84b603e2086c0f9012e1b5c00680012bfa056c3e141058aae09b432e937681d3025c074800d000201545c8838f01ae0582074c0e901f301545c740e9801a0e3c000882680ab003400095fd02b62ea45d1802d16ea03a407c8105012e003400095fd02b601545c08b87158a2e2202ac00d000257f408680e901f20154215809702b60584a79925d0ee60ab4997846f1cbe0d5c1aa84470a06111418f845d09be0ecc282922928e2225c44a878a821b03a407c810500aa00b404b800d000257f40ad8b6316ba2da45af8b6b0c9e11bc92e835c81d303e40748055001a00b400095fd021a17e408e811f02d62d7208fc5f9005a047c4758b6f040a00244d1411f8bf200340ee817304960d4c08f411d805a2ddc5b3814111e9046647b8009135d043607c80e900aa003400095fd02b62ebc47d8b6d171600340ad802d16fa0434532800f1e5226ca086c02d16fa09a480b810c81f3003400095fd023a03e408c411d820a047400680012bfa056c0a387c31761051e2d683111e7a2e9a08ec09706e22e7a07ccfab097603e40168b771d523df207cc4bb023a10ac04b8ba300be16b400685f9038245440628ec7059e19f41eb83370c26104c14983af04c2128407c411d80be16b408280550622025c00680012bfa056c5b18b6716da2da486a8f3d225612eca768b6a820b06ac0828055023a2d9c0a3816b8cea2d7a0a3c055001a0004afe815b16da2d9c04b8b63020a03147638fab225612ec15493a313b650345b5414182822e1208ec11d17450506134820514be003c4d6411d801a0004afe810504960d4c0ee817301d2047408fcb830d1609a41ec411d801a0004afe810504960d540ee817702ea031c72f844f018a3b1c7d5912b09760aa408e80a5024603fc34e869f0d721adc44782fa823b003400081192bf9043600489b2820b17fc0068097000257f40ad85f507fe1f0c5d040e980aa003401680012bfa056c07480570bea0472074c0e9001a00040ef95fc81d3003402a80012bfa00b40ad810516fa03a45b64105801a0004afe815b020a17e400680012bfa05e40188055012e056c0ab810d16c62da49b78b6b253208b432c864f0aae068c2919376821b003400095fd01d30d6c006955f0b9d015600680012bfa056c01c8055175e2eac2fa80c71d0a03a447a81791e3607b2074c00d000257f40ad8055175e00e45d585f5005a03143bb8b77012e2e6c18880130f3e394c1d78a5f036a05045c2405783be003202ac00d00aa004c00095fd00720034479811f03bd015602a8039001a00b418880012bfa056c02b854901d200c4729837f0f3e40241d784f9028204342ab83d1084216340b9932921f64fa439a84451ce611bc32096b116dd050617382b2821b056c1ff80c50eee3dfc0868a55124e295a086c64117162e243a18b6e81d323cc00680012bfa00b402b810d0a92056c01c83ff0aae3e7418880e92cbe030208fc1190bea2e9208cc15b175103a60bc815b03e643ec39a8eaf0ede39cc5c180e9042a2df2086c00d0a9200b40ad80c51efe122c086822d03be23e447588fb0e86232a086c00d02b616b40ef810d1195015e04b8b9880ab00e40068097000257f40ad815700ae01545d08b9d0bea494c004828e80ab0024006805703e600e400095fd02b60154086817903921f0c1ff410d807200b447588fb11ee06944764057a652005c245400b80ae002a082c0cf005a2df42fc8104819f033c5cb836f16f9033e2fe85f9172a0b245b84097801a0004afe817b02b6033c04b8f1d0492090c08c810d0bfa17e413f8b948233033c00680012bfa05ec04b8f1d0492056c0af8eaf048600b408c8b7d0bf209fc5bd4119849200340ad82430b92046401c8b6d0bf2) (ReplayFast.packedGroup 6 0x164685408f804a0164685805900d2009404780952a66024c2f98d46812701640128069011e02540498d43018e1e6409d9533010602e4aea8ef10daa00946a38d29177e15ec493893d09760ebc22184452d06306205cc0c70f5200946a38d490caa050c1498fa71ef9025604980251a89024e01280391a15023e012808f0126056c04a829d06e2051204ac02500723512049c0250475023e0128cab02f60244012813316a501a60128d3c80b3023c012805902760004034809513c633c46559047012633cc994800f125a246413c808c812b0c44a9980952652021451f89ab0136573c51e409b86b2060c3b2918e812b54cc09d8025012a3a24049876f13e6351c0c190471a890256a998a3b1c36411c04d8e1881270d6474483e122a607c43b6876f036e3b7c3838e451efe04ac04a92770e120a5411382c105ba1b7420a867703a61d143a487470fd21c3c3ab82e30172060410b406980b200040478025062234f47058a3319da411c04295331c1a4ca470794cb02ce3844ac18dd080b3023c01280cd00d234f4519801b2b0601646768e112a66024c707829712e901a6afe811100d20802088cf0713c6560c02c8cf706e22f5c67a8297125901a603481110126045c2e4872b2cb251fa088d533004a28fc4e189f30222290208bd533004a24f44bd890912fa044615585f92c9a1bb47b640cdabfa023c01280cd13e6350c69e8d291e0e32ac041800f1ec10336047842b019a020c5e28e5b0222382c5198919001e25d2088c91b16c9033600d8cd719e2246c676408f80aa023c06680832bfa54cc16d80252baa30e45f58763186d03360478055019a029461c40cdaa6630dc2fc80431e16242204dc5f30249023e02a8089804a2fac00d8bd880ab022402a80c2811300ac04786250186026c03080252d5209ec98081e7048e03347088161057a02241ac94a706023d446699259022e2ea4a3584b72372208c0888847109a18ac12c40cd84f6091c15480a52bfa07443478154811f030c0668041011e1cec742818f19261ee4980418f831e0294066408f831e033402080c3011e07440528c92811f3ee4047418f819a010404d8e22819b030c00d80cd0d4e33d2066c09b0186006c67b956b19e9030e0c78025071a065c18980252d5234f41ac89151a52546c06183db085e350a052c7e30562231ca5980cd03ee0c24052922a832f026c0128d48831f026c048c001004a02420c6c24d08aa1bcc3a5409b81360094586409b803606340c7829f013607020c7c18d032d026e2fa818f2a660dc4353809b2291063e6498cf52b9e33fa0c6c76f0eca17a485b801b00c20634a9996a92bda4c040bb89750ac209242fc8f0b1c164abcafe418d803633b4496818d0eba1bbc07185f50bf233cc1c08cf4831b00940e6807b1e4631420bbccf52d52383a0bac2f5125d05aea8987c701d9058617f8303057a49920acd0e701050526069827b166d051668985f91a2105066a785f91a9904de69885f91a5d048e4a285f91285046601c8158820f27ec2fc89f881ff090c12482548083010409b40d1831a05a2054d4db025d02960fd90c48077000c01d40a383f60834184408d99ae575467b4085804e394203ac039197901ae6a385f91a91015600d906c80a300940168cd7011a006c7938c5e809728740e88d28805300b4666402580d64ca402a9239056a082c02d85a723520c44014804b06be00340d0815b00a20e3c00086a72cbe00947b194a7061201d436f82370e3e02a428f922907da4d3c30d847b2ce90156028838f035500a607f806b2652016c0518085001a06840ad8051071e00040ab805506be07340528e9f11422e7447b84f7051e00a45d840a5814a028c5b4406b81fe015407f80850342014400680a704d21cac757806b01a2442c7d640ff885600340008051071e066a068c00d03423a34035c051071e1a9c052800d0342056c188806b00720ffa052c00d014a01441c781f4814b003404281a11e0e028c02880a503be09a4102932902320c4404b804b03f90296006808503423c1c0ad8051071e0c44052809700962e843538362814b00340d0815b00a20e3c35383fe814701440d08085014a09a4994805b038239cc006842b00020e3c5e281df0146056c188965f01a6034472183d700aa009402d800d0002169c1af820b235208d2068c8fb1d3e2db2051c0a3014b17cc2fa842b001a0004028838f178a06840ad86a701a62ed2051c00d010a0684028842b00020e3c5e281df04d2034c99488f300a2081418881fe810f00b4508408580a210ac0068001071e05145e2406b8796012c0a44051801a0004afe81a5001a0004035808705e616b4028805f01c605040428ff52812041c0514085834a16b4028805f02820034000806b010e0bcc08d897d001a02140d285ad00be014486a84bb22560aa403580870002071caa582f30282038ca04897509624e3c06c87df0382048c07f80a50d3a1a7c4a5888512f645440ee835706aa1acc35a817502ee0bea028c1a500a2003400080d1038e552a068c37100a102f6439866f10e901ae08681a480a3069402f85ad001a021403581b1031e01440d2800d0002043420681ad05e60b12028c1a5021a06942d6800d0236017c042806b0362164c00081c700a101ae00681a5023602f41e583ff0b5a04347fa805f010a)))) (q (q (ReplayFast.packedGroup 6 0x94001802904be01540eb8173037e1ed406c87d32bfa056c02c8041049602241a980c303c227ec4fc806b88261ac419b863d0e2a028202ac003004a010c00d95fd02b601aa021c0590106016402a8043000657f401f80410ad60dc40bb8bd70bf22a4c4f14055807e0e3c02c802919ee02342d484d723564ca4678846f0c8e237a021c059125a01640148055007e0d6c02188cf09ae33dc2fc80b880ab005402c8cbc802f056c00d8029008200941888055002e3c4c79e812280ab00a401280431279005e0ad801b00520094789801680a3009400d80511a09014e0d189f4807f016400180b10006009400d842b161a2f1200ac0032bfa097c02080250072005400d815b015a09ac6a8811303be075c0b9803f0b5e3fcc029837f003e408411e859080a7009449e403f8072000cafe80250082005400d815b015a35440ef95dd0566572200bc9411289005600180590082152400a8cf7151609ba00ac03900b233cc2fa8029000657f40128311168202ec03d8017090e396466b81912651000e02c802900820094000854b000600e4133801923460674448825304ee0c240408199022605440e688a7046e14fc2c8956d06f20c8467b8e9319ae32ac678803f17b1000e020854b00060054448825304ee309a001c05900060154000804119ae152c0128cf1010632f49fe8053033e3c8c00881cd253e2a8c00e8a9501ca59da02ac00119ae411cb558cbd00a733c401493fd10ca24b2001c04100020164014802506e2015482394511152095cb5580031592091436682a905ca01bc8ae8163057a0b2c79b85790b0e160c20c8cf100ea11141d08053197a0d6c1404083804a32aa03ac02508de039ca5193292cd605245e6406f84ae091417288a9159200941bd405580b20dc4020854b0002009402a9423033e0b4c12981130d5201bc29f956d19ee33f40628e4500ea020c0d9407580aa0044a45405580b20004679802d06e2009402a826b022601bc29f807509ae33dc67e80c51956391417780838082152c000800300ba054499481cd0eba402c5ed407580aa0dc4135811300de14fc016844320c62be486a931709f24aca02ac0410332593c02c800106e2152c01482770612426c1298cfd1122005465e804311fa015445c406f8082152c016858f0b16229c81f84251e460e12034c2a7049e470a014c02900b35aa40204029804a00b468d801b00510106016804100d200e402c801b00de00642a88891234609242238075199633cc0e582a280eb00b402080692a6601bc00c85512346111c448824900ea020c0e58db6810700b40208069007236d203ac02d1b6101be02c801b005a010403480391b6636d46668c7d2a6605646db8a110be604549908e450e5605aa034c041005a36cc043802d00d254cc037806100b201041888db11b6e01d4ac180a51b3a020c63e808b01562dd40bf83671b6a58ac1178193260243141248f2f046501d601695331b6e01841888db90bf201d40458085015657f40bf827b01fd01d603a9328810f00b40208d5a80df00b40208db3005a01a4037808300824ca402c8db1014a01d601695331b6e36e40a985f91b6a031c54d87a9028501be020802d1b6601040168d5b00de01a402c8041005a021c03a808f2baa36e2047c041005a367203ac02d1b721ebc01680a518f901be0348059008201bc034953300b2010403a8041005a06e42638d9c80df54cc02e806f097601d601680751efa0aac6064075805a36da037d1852bd901a602c801b008200a202cc041005a009468d4041808201bc09c8074808301d4020807500de054c03a806f0106023c0348059004a0c4404a855101260e3c2d785450132030405386ef24ee402c15481cd048e059488c409987b649b42bd89270ede12ec1d784451112435a04ad32903e20f841a3409380ea01bc0418551011e01a4012831101264ca4a59848703e216bc04c82910a8a09d40b28482812701d40378025010600642a881e52346115c785810104f658f40a793e480df01d40128093007201bc04a827b2ae1025601394b30032154478591a311224a1412980a3218a3d44790406f80ea024c03795fd00d209eca9990e70072091c12181e70552092412e964f01a207ac054812f147e17cc51e406f9de2099ca9994b30032154484d806f11220c24790956d27bd024e02c809c80eb01640498cbd012a154400c809300ea22448d18249088e33b40e580b986e233d204ac093012a02c683682da812b0164034808f00ea024c04a95fd004a0e3c04685f5016201ec05d8b4081630164049848719790256afe8025154602542fa8cf70162560c8d5807b08de402c7c394ba8163335c65e80b101a60b6a04ac025018a3914805807b197a121c09a407580b2024c03a8cf28127006c034408f80d2023c00d8cf0811f024c0478551003200e4a9988912346092422380b901a6025205ccb9b1756072c5d64095985630f40e58c3a811f024c04780692bfa056406380c51d0a39140b58a3a811f0dc402c808e812701640ca408f832a00e404785f31756034c847408f975a034c61e4069811e57f40498069000200940d98039004a54cc04a85f31a8902560128d4680d30094034808f2bfa024c05c80190002350c6558ab50e1a34a45dd8094817300040128cab004a350c1f08271012b3c2c49e4093804a) (q (ReplayFast.packedGroup 6 0x93201ec03b06b6003401e92df02f2082497b87e50ebe142437c8e33006a534c0af849d05160b7c31b803f88ea099437a878e807b000c01d8077001900ee1ad803b041200ec1ad84371c7900ee218835b085a0762017d3cb030e0614017856700324c740649043266900e613d80b28053000c09d809f053a073a00bc2c901f900561da8a7104550046001810d01ba15347ce40058006004400a8005013e00ea002c005002a1f6c0028017006e398a00bc00500221b940028037002e001406b8005005200dc0908039024e240201cd6b3121a242c9bf8202805300a401b8029007a003c0028015001a00e40be87d88073004400a8cd7007a00a40078005008200e40ba803f198500e6b5580388083277465a803fad5601e4679403d8006027c00a8011007702fc002403999e608a480c40298006001400a8029013e0132014c005002a0134002802701ae09ec9068906800b000c00a8011005224a44aa895d013e001401c8968800b000c4b88005013e472c4b6803b2d663a444a340058006027c01f800512d200ec8e5896c800b000c013809f000a57bc042803c807f000cb599047007b251c1da88c08077000c1ed809f12de17cc077827b120a23bc263809b12e6251c77881f72106090a01bc0031e16027a014c0030052000c54440299e16338a00ac01b002a00a40018d34805300540088029006e000c01688ee806f000c02d8e9f1ae900b6000819a8053007401480030a9e09f2014c54f0002066c00188ef0006003c0238bc4803b000c6e340158022035c001800102ae013c057820e802300740088015003600a400d8025107900a600180251a710056001801519d200fc4b84015802a0e7400b40158006027c08740118052007401680370076004406a8003013e11cc2fd805d002a33cc0c182a10ede1e041d7834121f20f5c9ec40158006027c20695fd11ca0314722800d001e2cdc5a1899d01da1f1c9574011806e005432280d50022239200ac54b08e600f42ad91f7002a097c06a88f5277a104c47d403b8006010401d89288083000c38b8011013e338a01bc003006e33244aa803fa3ee027a01bc003006e249401dc09f007309ec00a403780061c5c008809f0fd900b6001801b005a00949a0402d804a006c771402980060174014801b005a3a7c0128210805b00a400d802d00060094683402d804a006c9b14029800600a4a7b87170022027c08540298006047c4968003040e027a00ec01d005200b401b8039125e006c0128942807357f4496801b02f6000c01c8025127100e62fd80e30e5607240f5813f039a51ec5ea403780060074014802d2bfa53dc0128039007600dc674801b1a7100de00e8029005a57f4a7b8039004a00ec01f8359006e2d1c0ba8cb108960c743b2829e806f006c08d803700e22d6201fccd10036348201dc0030076006c08d9077053900ee0018ce3024e1fb201cc0250076000c01f801b007232e201fc003004a00e4683403b81be330a012c003004900e62fd80e30e563abc80c801b02f6446c09f81eb039a51ec9cf402d873a000c000804d125100a6001805d013e009c3868855002200a4477897112aa251c04d95cf12dd00a6001809f002204ec25780170bf607043b790892049007600e8003251a009605b810c803b006c3228003003a036c59f401d8006027c008962311e1005e06a88f88007000c012801396a6034c5f540038036000c5a080d30111000e21780410006091c12180130ab601a2009c0890026153c8364013803a000c12380290082009418880cb0b5e004c01680b52c0a495c8d7846f2bfa010c00d8051007e4cfc00b8a9e805b004c012801d0b5e000c121802d0072095cafe8045003600ec00b8932808b00a40168039002633dc67a8cbd008a24b2016c013003a00a4016804919ae33cc6788cf5197a24b41ed8282809300a4012801b007e012c6a88674805b004c0018243004a00b412795fd0092006c6a881df12790126014801d19ae33f433a8cf0805b007400181e7048600a4012811919ae33dc655804919e1004e012801d0b5e000c0f38243008200b401c92570f3e0dfc009925b00a60974039817c80a70c1c817812c805b009400e85af0006091c0f3824300820c440168105016a46bc12e404b804a34a2021c029003a335c67b8cf30bea4cfc678402d805a33c4016804319ee00a400e8cd7009333d43bc80888087020c016c02d0006079c36f82470196007401480250036010c02493290432087c0f983e1009602f4048404b805200941348d288093010c00d80250002003c6858029004a012409b9017020d012601495fd0006090c12480250092012c79489f28087006c01280291a5634340a0820504d2014a00ec025039e006c0f081cf0236010c0208003048e02d400d801d2652024401483e103e6006c01291351a8d00760e7811b008600ec012801b003a24f201dc0010036009401c80410006091c05a80292bfa3c4c0a281de803b000c12381cf0236079c012801d0e2e54ac15e945b007603aa021c1cf0236000401280032ae100fe0128d42802b009c906400386e2000c00a80250086006c01495fd02b600fc02c825f0082015408481df03ae05cc037806100ea092c5eb8353037e1ed406c87d3128a250c035893e80eb009418882a5287501be00a80250086006c9cf80430036) (ReplayFast.packedGroup 5 0xc3728b7e803b069c02f89b50006084a005c003071e004c0068001001603f42a7801d012e089406e804f00060704739801f07ba2c4407d8b96803f000c06b8a58803b003400095fd071e034c001800d0a9e000401140178006004c00680012bfa153c00b8097043a015a00bc013002e000c06e838f001a00040de8003001a000400f95fc802f000c00680012bfa153c00b872d03bd005e0018031001a0004afe854f03be089406981468017004c005800f002e000c00680250a9e000400e802101a6008e44c902905390086001800d003f153c11281de803b000c00680250351005e012830b0a9a005404b800d000257f406982d5113200845e2401580060882007c00300120d42005c00b0006004c012805b1d3e0024006800f005a2d82007c0d50026016c74f80090d7d002e0098025001a00042d1801c8013004c00b81a1003e0ae400480fd001e1b9400a80d501ae008c0058998801f03f4011800b001a153c000800f178a000c06781c2801f0034000807c8013007c15c800d0a9e000419a8009001e0014388824900762f14069809700660d7c37387728077003406b800105aa008444c4009801a153c000800900762f1401e8003236900f60068009007600045e2803f007a047201fc0030bf23f5a01ec003001200ec1e6800301ba002401d800d00022f1401e83dd098e05342378b2e807b000c006854f01a6040a01dc00d000217f406b82d480130034000800901ae0a7444c4009838239cc006854f00022f1406980090065007e00680012bfa00d407e805f0b5a4dec00f803b1f9a000c11c403b881a043200fc0030076007c2fe8382803f0ae402f85ad006a03f407c8313038245441a98003004a16b400680010012007c078810d03f2097406e806d28f64334388852703d2514c11885d48077000c006854f02b900760c4882a802f004c00680012bfa000c00b800d0a9e00745338056806b018c086403380062dfc5cb9041134d0076001800d0342056c00b827d03bd005e00b8003001a000400e803b1915007601e803b06b600340bc801d1ee24da403f90e10ed21dc427486f71d0a3abc01a94dd027e057c251828b0c060b0c0c6401d801a00f401d801d06b6010418d84e9037e1c8ca6e860302f203dc01a86fb0dee1cd43b494d302be0cfc16f82890c6e1264284803e803b0f5c1ad800d007600f4020831b075e184c274840f02f21dac37c8e33067e300c01a803329a6057c23784990a1203d4111825f008604c41da801c8087000ca4c888a808305e41ad875f0ece1d943b586f91c661cac0e0833f006a057ca6e813f0c06126428480e1051618dc16184750ea6))) (q (ReplayFast.packedGroup 4 0x3c2c005800304f6027c00c85510056196c0f2800921ae3d348b283ad250a003a004c003013e004419883ad09f20022008c00b0006027c00c865b0aa20794015827b22ca107c080800f87164f942b3802f00724c6a004c003005609ec04f80190aa252d478184672392587a002c00f04f6001404e95fd001e3c2c008802b030e0024009944c801300440c5907f1e1610bc00440138ace09440b68128802349bc001801101ba4a6a008cf0b20fe43bc004c00301fa54cc994800900220d641ad813d04e5004600180fd03821dbc104833f067a10b41f08b91051a37fa004c00305d20192002d5fd001e52cc13d80050006009ca99907f03ce091c32f80a3029605a2002c009001e57f413d94b3000a434c0f580a304a60904154812e800b003cafe809d04f654cc00180fd20fe00141ad844d0411003eafe800f2bfa00043ed400f80060004671400d80360022005c1af0013003c009800b01d2004c004800b001a000401a81ba8017004c004800d006a00045e2800300260034004854f00020474afe84e501a6089400188a100522e32004c013001a0004004800f061600442a68015012e03a40cd4009802e0354001800b002e034c0048bf8802f002c00180090d7e2d82005c0030026005c005801d003e017c01089b52a4500864da88e0803f) (q (ReplayFast.packedGroup 2 0x1c1858f30800f000c00780090016439c01b809f04f6001c0b781710b9612dc9428330801f000c04f801906163cc4001809f0aa215942b380190012439c01b855b001e0f1c13d8007048e3b3c079400f800600642a8852b0a52019a005c003013e09ec0c3958d00160c1c17f90e7085e086a004c003013e) (ReplayFast.packedGroup 1 0xd039e0004001809e800304ec00295fd0002001c3ed80030002338c003c003013e5acc001809f0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35065 : (runProg 6 (evenMask 217) (s35065,get4 s35065 0) p35065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h74 h75 h77 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35065 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1185,Z6995,Z1185,Z1185⟩,⟨Z2023,(R Z7450 u77 77),Z2023,Z2023⟩,⟨Z2949,Z7828,Z2949,Z2949⟩⟩,⟨⟨Z295,Z5989,Z295,Z295⟩,⟨(R u75 Z1403 75),Z7082,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2226,(R (R Z7541 u54 54) u118 118),Z2226,Z2226⟩,Z3130⟩,⟨⟨(R Z617 u74 74),(R Z6783 u77 77),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1645 96),Z7168,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z7632,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3378⟩,⟨⟨Z1009,Z6881,Z1009,Z1009⟩,⟨Z1863,(R Z7266 u74 74),Z1863,Z1863⟩,⟨Z2671,Z7756,Z2671,Z2671⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4753,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1203 32),Z7013,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),(R Z7470 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u121 121),(R (R Z7847 u54 54) u118 118),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z335,(R (R (R Z6330 u54 54) u77 77) u118 118),Z335,Z335⟩,⟨(R u96 Z1452 96),Z7100,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z7566,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z747 u11 11),Z6805,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1749,(R (R Z7201 u74 74) u77 77),Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z7658,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3488⟩,⟨⟨Z1034,(R Z6907 u74 74),Z1034,Z1034⟩,⟨Z1911,(R Z7282 u74 74),Z1911,Z1911⟩,⟨(R u49 Z2700 49),Z7774,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3765⟩⟩,⟨⟨⟨Z181,Z5088,Z181,Z181⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z7030 u54 54) u118 118),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7486 u77 77),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R Z3025 u51 51)⟩,⟨⟨Z386,Z6724,Z386,Z386⟩,⟨(R u32 Z1521 32),Z7129,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,Z7594,Z2312,Z2312⟩,Z3248⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6826,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7222 u54 54) u74 74) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z7677,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3524⟩,⟨⟨Z1083,(R Z6940 u77 77),Z1083,Z1083⟩,⟨Z1955,(R Z7405 u77 77),Z1955,Z1955⟩,⟨(R Z2808 u51 51),Z7795,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3830⟩⟩,⟨⟨⟨Z247,Z5330,Z247,Z247⟩,⟨Z1369,(R Z7050 u74 74),Z1369,Z1369⟩,⟨Z2176,Z7505,Z2176,Z2176⟩,Z3093⟩,⟨⟨Z475,(R (R Z6749 u74 74) u77 77),Z475,Z475⟩,⟨(R u32 Z1579 32),Z7149,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2346 u77 77),Z7612,(R Z2346 u77 77),(R Z2346 u77 77)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6859,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R Z7250 u74 74),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z7739,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩,⟨⟨(R Z1143 u118 118),Z6965,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1996,(R Z7422 u77 77),Z1996,Z1996⟩,⟨(R Z2864 u54 54),Z7812,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4484,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1189,Z6999,Z1189,Z1189⟩,⟨Z2027,(R Z7454 u77 77),Z2027,Z2027⟩,⟨(R Z2968 u50 50),Z7832,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z299,Z6075,Z299,Z299⟩,⟨(R u32 Z1414 32),Z7087,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2230 75),Z7545,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3145⟩,⟨⟨(R u9 Z625 9),(R (R (R Z6788 u54 54) u77 77) u118 118),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1658 96),Z7172,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z7646,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3388⟩,⟨⟨Z1018,(R Z6886 u77 77),Z1018,Z1018⟩,⟨Z1868,(R Z7270 u74 74),Z1868,Z1868⟩,⟨Z2675,(R (R Z7760 u54 54) u118 118),Z2675,Z2675⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4803,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1221 32),(R (R Z7017 u54 54) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R (R (R Z7474 u54 54) u77 77) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3002,Z7852,Z3002,Z3002⟩⟩,⟨⟨Z349,Z6465,Z349,Z349⟩,⟨Z1466,Z7106,Z1466,Z1466⟩,⟨(R u112 Z2273 112),Z7571,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z774 u77 77),Z6811,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1758,(R Z7207 u74 74),Z1758,Z1758⟩,⟨(R u112 Z2473 112),(R (R Z7662 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3495⟩,⟨⟨Z1039,(R Z6911 u74 74),Z1039,Z1039⟩,⟨Z1920,(R (R (R Z7286 u54 54) u74 74) u118 118),Z1920,Z1920⟩,⟨(R u113 Z2724 113),Z7778,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3773⟩⟩,⟨⟨⟨Z188,Z5140,Z188,Z188⟩,⟨Z1307,Z7034,Z1307,Z1307⟩,⟨Z2144,Z7491,Z2144,Z2144⟩,(R Z3046 u121 121)⟩,⟨⟨Z400,Z6729,Z400,Z400⟩,⟨(R u96 Z1548 96),Z7133,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z7598,Z2318,Z2318⟩,Z3255⟩,⟨⟨Z924,Z6842,Z924,Z924⟩,⟨Z1812,(R Z7228 u74 74),Z1812,Z1812⟩,⟨(R u113 Z2551 113),(R (R Z7681 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3533⟩,⟨⟨(R Z1093 u81 81),(R Z6944 u77 77),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1968,(R Z7409 u77 77),Z1968,Z1968⟩,⟨Z2815,Z7799,Z2815,Z2815⟩,Z3848⟩⟩,⟨⟨⟨Z267,Z5416,Z267,Z267⟩,⟨(R u89 Z1388 89),(R Z7069 u77 77),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2186 u74 74),Z7509,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3103⟩,⟨⟨(R u75 Z558 75),(R Z6754 u74 74),(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1601 96),(R (R Z7153 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z7616,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3320⟩,⟨⟨(R Z983 u81 81),Z6863,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1846,(R Z7254 u74 74),Z1846,Z1846⟩,⟨Z2626,(R (R Z7743 u54 54) u118 118),Z2626,Z2626⟩,Z3642⟩,⟨⟨(R Z1147 u118 118),Z6969,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2009,(R Z7428 u77 77),Z2009,Z2009⟩,⟨Z2885,Z7816,Z2885,Z2885⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R (R Z7004 u54 54) u118 118),Z1193,Z1193⟩,⟨(R u48 Z2041 48),(R Z7458 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2987,(R (R Z7836 u54 54) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z310,(R (R (R Z6214 u54 54) u74 74) u118 118),Z310,Z310⟩,⟨(R u32 Z1430 32),Z7091,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2234 75),Z7555,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R Z3152 u121 121)⟩,⟨⟨Z676,(R Z6792 u77 77),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7192 u74 74) u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),Z7650,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3432⟩,⟨⟨Z1023,(R (R Z6896 u54 54) u118 118),Z1023,Z1023⟩,⟨Z1873,(R Z7274 u74 74),Z1873,Z1873⟩,⟨Z2679,Z7764,Z2679,Z2679⟩,Z3741⟩⟩,⟨⟨⟨Z141,Z4869,Z141,Z141⟩,⟨(R u96 Z1236 96),Z7021,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u9 Z2093 9),(R Z7478 u77 77),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3009⟩,⟨⟨Z353,(R (R Z6681 u54 54) u118 118),Z353,Z353⟩,⟨(R u89 Z1499 89),Z7111,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2280 112),Z7576,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3222⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6817,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1762,(R Z7212 u74 74),Z1762,Z1762⟩,⟨(R u112 Z2481 112),Z7666,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3501⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6915 u74 74),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1925,(R Z7290 u74 74),Z1925,Z1925⟩,⟨Z2787,(R (R Z7782 u54 54) u118 118),Z2787,Z2787⟩,Z3799⟩⟩,⟨⟨⟨Z192,Z5194,Z192,Z192⟩,⟨(R u89 Z1337 89),(R Z7041 u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2151,(R (R Z7496 u54 54) u118 118),Z2151,Z2151⟩,(R Z3051 u121 121)⟩,⟨⟨Z405,Z6736,Z405,Z405⟩,⟨(R u96 Z1558 96),Z7138,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,Z7603,Z2332,Z2332⟩,Z3260⟩,⟨⟨(R Z932 u81 81),Z6846,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1817,(R Z7232 u74 74),Z1817,Z1817⟩,⟨(R u113 Z2558 113),Z7685,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨Z1101,(R (R Z6954 u54 54) u118 118),Z1101,Z1101⟩,⟨(R Z1974 u118 118),(R Z7414 u77 77),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2831,(R (R Z7803 u54 54) u118 118),Z2831,Z2831⟩,Z3854⟩⟩,⟨⟨⟨Z276,Z5550,Z276,Z276⟩,⟨Z1395,(R Z7074 u77 77),Z1395,Z1395⟩,⟨Z2197,Z7525,Z2197,Z2197⟩,Z3107⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R Z6758 u74 74),(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1605 96),Z7157,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z7623 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3335⟩,⟨⟨(R Z988 u81 81),Z6867,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1851,(R Z7258 u74 74),Z1851,Z1851⟩,⟨(R (R Z2650 u50 50) u51 51),Z7747,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3651⟩,⟨⟨Z1164,Z6975,Z1164,Z1164⟩,⟨Z2015,(R Z7432 u77 77),Z2015,Z2015⟩,⟨(R Z2892 u118 118),Z7820,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4640,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,Z7008,Z1197,Z1197⟩,⟨(R u112 Z2061 112),(R Z7465 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2992,(R (R Z7843 u54 54) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z329,(R Z6301 u77 77),Z329,Z329⟩,⟨(R u96 Z1445 96),Z7095,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z7562,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3157 u121 121)⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z6798,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R (R (R Z7197 u54 54) u74 74) u77 77) u118 118),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2432 112),Z7654,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3439⟩,⟨⟨Z1028,(R (R Z6902 u74 74) u77 77),Z1028,Z1028⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7278 u54 54) u74 74) u118 118),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2693 49),Z7769,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3761⟩⟩,⟨⟨⟨Z174,Z5059,Z174,Z174⟩,⟨(R u96 Z1244 96),Z7026,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2102 9),(R (R (R Z7482 u54 54) u77 77) u118 118),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3018⟩,⟨⟨Z379,Z6718,Z379,Z379⟩,⟨Z1507,Z7115,Z1507,Z1507⟩,⟨(R u112 Z2287 112),Z7590,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3226⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6822,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7217 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z7671,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3512⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6934 u77 77),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1942,(R Z7399 u77 77),Z1942,Z1942⟩,⟨Z2796,(R (R Z7790 u54 54) u118 118),Z2796,Z2796⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5227,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R Z7046 u74 74),Z1348,Z1348⟩,⟨Z2165,Z7500,Z2165,Z2165⟩,Z3080⟩,⟨⟨(R u9 Z460 9),Z6742,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1572,Z7143,Z1572,Z1572⟩,⟨Z2342,Z7608,Z2342,Z2342⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z941,Z6854,Z941,Z941⟩,⟨Z1821,(R Z7236 u74 74),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z7734,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩,⟨⟨Z1126,Z6958,Z1126,Z1126⟩,⟨Z1988,(R (R (R Z7418 u54 54) u77 77) u118 118),Z1988,Z1988⟩,⟨Z2837,Z7807,Z2837,Z2837⟩,Z3866⟩⟩,⟨⟨⟨Z287,Z5764,Z287,Z287⟩,⟨(R u89 Z1399 89),(R Z7078 u77 77),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2218,Z7529,Z2218,Z2218⟩,Z3121⟩,⟨⟨(R Z590 u11 11),(R Z6762 u74 74),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1633 32),(R (R Z7164 u54 54) u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z7628,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3352⟩,⟨⟨Z992,(R (R Z6874 u54 54) u118 118),Z992,Z992⟩,⟨Z1856,(R Z7262 u74 74),Z1856,Z1856⟩,⟨Z2663,Z7751,Z2663,Z2663⟩,Z3668⟩,⟨⟨Z1178,Z6980,Z1178,Z1178⟩,⟨Z2019,(R Z7446 u77 77),Z2019,Z2019⟩,⟨(R u49 Z2904 49),(R (R Z7824 u54 54) u118 118),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4392,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,(R (R Z6996 u54 54) u118 118),Z1186,Z1186⟩,⟨Z2024,(R Z7451 u77 77),Z2024,Z2024⟩,⟨Z2956,Z7829,Z2956,Z2956⟩⟩,⟨⟨Z296,Z5991,Z296,Z296⟩,⟨Z1404,Z7083,Z1404,Z1404⟩,⟨Z2227,Z7542,Z2227,Z2227⟩,Z3131⟩,⟨⟨(R u9 Z619 9),(R Z6784 u77 77),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1648 96),Z7169,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),Z7643,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3380⟩,⟨⟨Z1010,Z6882,Z1010,Z1010⟩,⟨Z1865,(R (R (R Z7267 u54 54) u74 74) u118 118),Z1865,Z1865⟩,⟨Z2672,Z7757,Z2672,Z2672⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1209 32),Z7014,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R Z7471 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u121 121),(R (R Z7848 u54 54) u118 118),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z346,(R (R (R Z6332 u54 54) u77 77) u118 118),Z346,Z346⟩,⟨(R u96 Z1456 96),(R (R Z7102 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z7568,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3191⟩,⟨⟨(R u75 Z767 75),Z6808,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1750,(R Z7202 u74 74),Z1750,Z1750⟩,⟨(R u112 Z2437 112),Z7659,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3489⟩,⟨⟨Z1036,(R Z6908 u74 74),Z1036,Z1036⟩,⟨Z1912,(R (R (R Z7283 u54 54) u74 74) u118 118),Z1912,Z1912⟩,⟨(R u113 Z2718 113),Z7775,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3767⟩⟩,⟨⟨⟨Z184,Z5092,Z184,Z184⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7031,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7487 u77 77),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3035⟩,⟨⟨Z391,(R (R Z6726 u54 54) u118 118),Z391,Z391⟩,⟨(R u32 Z1530 32),Z7130,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,Z7595,Z2313,Z2313⟩,Z3251⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6827,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1796,(R Z7223 u74 74),Z1796,Z1796⟩,⟨(R u113 Z2516 113),(R (R Z7678 u54 54) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3525⟩,⟨⟨(R Z1089 u81 81),(R (R (R Z6941 u54 54) u77 77) u118 118),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1957,(R (R (R Z7406 u54 54) u77 77) u118 118),Z1957,Z1957⟩,⟨(R Z2809 u51 51),Z7796,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3831⟩⟩,⟨⟨⟨Z261,Z5391,Z261,Z261⟩,⟨Z1378,(R Z7051 u74 74),Z1378,Z1378⟩,⟨Z2179,Z7506,Z2179,Z2179⟩,Z3099⟩,⟨⟨(R u75 Z545 75),(R Z6750 u74 74),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1582 32),Z7150,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2347 u77 77),(R (R Z7613 u54 54) u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z967,Z6860,Z967,Z967⟩,⟨Z1832,(R Z7251 u74 74),Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z7740,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3637⟩,⟨⟨(R Z1144 u118 118),(R (R Z6966 u54 54) u118 118),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2004,(R Z7424 u77 77),Z2004,Z2004⟩,⟨Z2872,Z7813,Z2872,Z2872⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,Z7000,Z1190,Z1190⟩,⟨Z2028,(R Z7455 u77 77),Z2028,Z2028⟩,⟨(R Z2970 u50 50),(R (R Z7833 u54 54) u118 118),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z300,Z6143,Z300,Z300⟩,⟨(R u32 Z1419 32),Z7088,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2231 75),(R (R Z7547 u54 54) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3146⟩,⟨⟨(R u9 Z630 9),(R Z6789 u77 77),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7188 u74 74) u77 77),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),(R (R Z7647 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3393⟩,⟨⟨Z1019,Z6889,Z1019,Z1019⟩,⟨Z1869,(R Z7271 u74 74),Z1869,Z1869⟩,⟨Z2676,(R (R Z7761 u54 54) u118 118),Z2676,Z2676⟩,Z3719⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4806,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1229 96),Z7018,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R Z7475 u77 77),Z2083,Z2083⟩,Z3003⟩,⟨⟨Z350,Z6467,Z350,Z350⟩,⟨Z1486,Z7108,Z1486,Z1486⟩,⟨(R u112 Z2274 112),(R (R Z7573 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6812,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1759,(R Z7208 u74 74),Z1759,Z1759⟩,⟨(R u112 Z2474 112),Z7663,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3496⟩,⟨⟨Z1040,(R (R (R Z6912 u54 54) u74 74) u118 118),Z1040,Z1040⟩,⟨Z1922,(R Z7287 u74 74),Z1922,Z1922⟩,⟨(R u113 Z2725 113),Z7779,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3774⟩⟩,⟨⟨⟨Z189,Z5148,Z189,Z189⟩,⟨Z1327,Z7035,Z1327,Z1327⟩,⟨Z2145,Z7492,Z2145,Z2145⟩,(R Z3047 u121 121)⟩,⟨⟨Z401,(R Z6731 u74 74),Z401,Z401⟩,⟨(R u96 Z1549 96),Z7134,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,Z7599,Z2326,Z2326⟩,Z3257⟩,⟨⟨Z927,(R (R Z6843 u54 54) u118 118),Z927,Z927⟩,⟨Z1813,(R Z7229 u74 74),Z1813,Z1813⟩,⟨(R u113 Z2552 113),Z7682,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩,⟨⟨(R Z1094 u81 81),(R Z6945 u77 77),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1971 u118 118),(R Z7410 u77 77),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2823,Z7800,Z2823,Z2823⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5426,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z7070 u77 77),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R Z2187 u74 74),Z7510,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3104⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R Z6755 u74 74),(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1602 96),Z7154,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z7617,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3322⟩,⟨⟨(R Z984 u81 81),(R (R Z6864 u54 54) u118 118),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1847,(R Z7255 u74 74),Z1847,Z1847⟩,⟨Z2628,Z7744,Z2628,Z2628⟩,Z3644⟩,⟨⟨Z1148,Z6970,Z1148,Z1148⟩,⟨Z2010,(R (R (R Z7429 u54 54) u77 77) u118 118),Z2010,Z2010⟩,⟨(R Z2888 u118 118),Z7817,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4624,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,Z7005,Z1194,Z1194⟩,⟨(R u48 Z2047 48),(R Z7459 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,Z7839,Z2988,Z2988⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R Z6216 u54 54) u74 74) u118 118),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z7092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2235 75),(R (R Z7559 u54 54) u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R Z3153 u121 121)⟩,⟨⟨Z679,Z6793,Z679,Z679⟩,⟨Z1712,(R (R Z7193 u74 74) u77 77),Z1712,Z1712⟩,⟨(R u112 Z2429 112),Z7651,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3433⟩,⟨⟨Z1024,Z6897,Z1024,Z1024⟩,⟨Z1874,(R Z7275 u74 74),Z1874,Z1874⟩,⟨Z2680,Z7765,Z2680,Z2680⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4879,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R (R Z7022 u54 54) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2095,(R (R (R Z7479 u54 54) u77 77) u118 118),Z2095,Z2095⟩,Z3011⟩,⟨⟨Z354,Z6713,Z354,Z354⟩,⟨Z1501,Z7112,Z1501,Z1501⟩,⟨(R u112 Z2281 112),Z7577,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3223⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6819,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1763,(R Z7213 u74 74),Z1763,Z1763⟩,⟨(R u112 Z2487 112),Z7667,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3503⟩,⟨⟨(R Z1064 u17 17),(R Z6916 u74 74),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1929,(R Z7291 u74 74),Z1929,Z1929⟩,⟨Z2789,(R (R Z7787 u54 54) u118 118),Z2789,Z2789⟩,Z3800⟩⟩,⟨⟨⟨Z193,Z5198,Z193,Z193⟩,⟨(R u89 Z1338 89),(R Z7043 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2156,Z7497,Z2156,Z2156⟩,Z3052⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6739,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1559 96),Z7139,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z7605,Z2333,Z2333⟩,Z3261⟩,⟨⟨(R Z933 u81 81),Z6847,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,(R (R (R Z7233 u54 54) u74 74) u118 118),Z1818,Z1818⟩,⟨(R Z2574 u118 118),Z7686,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3613⟩,⟨⟨(R Z1121 u54 54),Z6955,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1975 u118 118),(R Z7415 u77 77),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2834,Z7804,Z2834,Z2834⟩,Z3855⟩⟩,⟨⟨⟨Z283,Z5564,Z283,Z283⟩,⟨(R u75 Z1396 75),(R Z7075 u77 77),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2203,(R (R Z7526 u54 54) u118 118),Z2203,Z2203⟩,Z3109⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1606 96),(R (R Z7158 u54 54) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z7624 u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3337⟩,⟨⟨Z989,Z6868,Z989,Z989⟩,⟨Z1852,(R Z7259 u74 74),Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),Z7748,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3661⟩,⟨⟨Z1167,(R (R Z6977 u54 54) u118 118),Z1167,Z1167⟩,⟨Z2016,(R Z7433 u77 77),Z2016,Z2016⟩,⟨(R u49 Z2895 49),Z7821,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4648,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1198,Z7009,Z1198,Z1198⟩,⟨(R u112 Z2064 112),(R Z7467 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2993 u121 121),(R (R Z7844 u54 54) u118 118),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z330,(R Z6303 u77 77),Z330,Z330⟩,⟨(R u96 Z1446 96),Z7097,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z7563,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3158⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6802,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7198 u74 74) u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R Z7655 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3452⟩,⟨⟨Z1029,(R Z6903 u74 74),Z1029,Z1029⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7279 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2694 49),Z7770,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3762⟩⟩,⟨⟨⟨Z178,Z5062,Z178,Z178⟩,⟨(R u96 Z1245 96),(R (R Z7027 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2104 u33 33),(R Z7483 u77 77),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3020 u51 51)⟩,⟨⟨Z380,Z6721,Z380,Z380⟩,⟨(R u89 Z1510 89),Z7116,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2295,Z7591,Z2295,Z2295⟩,Z3234⟩,⟨⟨Z883,Z6823,Z883,Z883⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7218 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2507 113),Z7672,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩,⟨⟨Z1070,(R Z6936 u77 77),Z1070,Z1070⟩,⟨(R Z1950 u54 54),(R Z7401 u77 77),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2797,Z7792,Z2797,Z2797⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5234,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1351,(R Z7047 u74 74),Z1351,Z1351⟩,⟨Z2167,Z7502,Z2167,Z2167⟩,Z3086⟩,⟨⟨(R u9 Z463 9),(R (R Z6743 u54 54) u118 118),(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1574 32),Z7144,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2343 u77 77),Z7609,(R Z2343 u77 77),(R Z2343 u77 77)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6855,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1822,(R Z7237 u74 74),Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z7736 u54 54) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3619⟩,⟨⟨Z1127,Z6959,Z1127,Z1127⟩,⟨Z1989,(R Z7419 u77 77),Z1989,Z1989⟩,⟨Z2838,(R (R Z7808 u54 54) u118 118),Z2838,Z2838⟩,Z3868⟩⟩,⟨⟨⟨Z289,Z5767,Z289,Z289⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z7079 u77 77),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u75 Z2219 75),Z7530,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3124⟩,⟨⟨Z591,(R Z6763 u74 74),Z591,Z591⟩,⟨(R u32 Z1642 32),(R (R Z7165 u54 54) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z7629,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3357⟩,⟨⟨Z993,(R (R Z6876 u54 54) u118 118),Z993,Z993⟩,⟨Z1857,(R Z7263 u74 74),Z1857,Z1857⟩,⟨Z2666,Z7752,Z2666,Z2666⟩,Z3670⟩,⟨⟨Z1180,Z6981,Z1180,Z1180⟩,⟨Z2020,(R Z7447 u77 77),Z2020,Z2020⟩,⟨(R u49 Z2907 49),(R (R Z7825 u54 54) u118 118),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4396,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,Z6997,Z1187,Z1187⟩,⟨Z2025,(R Z7452 u77 77),Z2025,Z2025⟩,⟨Z2958,Z7830,Z2958,Z2958⟩⟩,⟨⟨Z297,(R (R Z6009 u54 54) u118 118),Z297,Z297⟩,⟨(R u75 Z1405 75),Z7085,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2228 75),Z7543,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3133⟩,⟨⟨Z622,(R Z6786 u77 77),Z622,Z622⟩,⟨(R u96 Z1649 96),Z7170,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z7644,Z2401,Z2401⟩,Z3384⟩,⟨⟨Z1016,Z6883,Z1016,Z1016⟩,⟨Z1866,(R Z7268 u74 74),Z1866,Z1866⟩,⟨Z2673,Z7758,Z2673,Z2673⟩,Z3710⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4761,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1210 32),Z7015,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),(R Z7472 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z7850,Z2999,Z2999⟩⟩,⟨⟨Z347,(R Z6337 u77 77),Z347,Z347⟩,⟨(R u96 Z1457 96),Z7103,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z7569,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3203⟩,⟨⟨(R u75 Z768 75),Z6809,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1755,(R Z7205 u74 74),Z1755,Z1755⟩,⟨(R u48 Z2471 48),Z7660,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3491⟩,⟨⟨Z1037,(R Z6909 u74 74),Z1037,Z1037⟩,⟨Z1918,(R (R (R Z7284 u54 54) u74 74) u118 118),Z1918,Z1918⟩,⟨(R u113 Z2719 113),Z7776,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩⟩,⟨⟨⟨Z185,Z5095,Z185,Z185⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z7032,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7488 u77 77),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3043⟩,⟨⟨Z392,Z6727,Z392,Z392⟩,⟨(R u96 Z1546 96),Z7131,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,Z7596,Z2314,Z2314⟩,Z3252⟩,⟨⟨Z920,Z6828,Z920,Z920⟩,⟨Z1797,(R Z7224 u74 74),Z1797,Z1797⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7679 u54 54) u118 118),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3527⟩,⟨⟨(R Z1090 u81 81),(R Z6942 u77 77),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1959,(R Z7407 u77 77),Z1959,Z1959⟩,⟨(R Z2810 u51 51),Z7797,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3842⟩⟩,⟨⟨⟨Z262,Z5403,Z262,Z262⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z7052 u74 74),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R Z2184 u74 74),(R (R Z7507 u54 54) u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3100⟩,⟨⟨(R u75 Z548 75),(R Z6751 u74 74),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1599 96),Z7151,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),Z7614,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z971,Z6861,Z971,Z971⟩,⟨Z1834,(R (R (R Z7252 u54 54) u74 74) u118 118),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7741,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨(R Z1145 u118 118),Z6967,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2006,(R Z7425 u77 77),Z2006,Z2006⟩,⟨Z2873,Z7814,Z2873,Z2873⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4560,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1191,Z7001,Z1191,Z1191⟩,⟨Z2029,(R (R (R Z7456 u54 54) u77 77) u118 118),Z2029,Z2029⟩,⟨(R Z2971 u50 50),(R (R Z7834 u54 54) u118 118),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z308,(R Z6185 u74 74),Z308,Z308⟩,⟨(R u32 Z1420 32),Z7089,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,Z7553,Z2232,Z2232⟩,Z3147⟩,⟨⟨(R u9 Z631 9),(R Z6790 u77 77),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7189 u74 74) u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),Z7648,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3395⟩,⟨⟨Z1021,Z6894,Z1021,Z1021⟩,⟨Z1870,(R Z7272 u74 74),Z1870,Z1870⟩,⟨Z2677,(R (R Z7762 u54 54) u118 118),Z2677,Z2677⟩,Z3722⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4825,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1232 96),Z7019,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u9 Z2087 9),(R Z7476 u77 77),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3005⟩,⟨⟨Z351,(R (R Z6633 u54 54) u118 118),Z351,Z351⟩,⟨(R Z1489 u25 25),Z7109,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2275 112),Z7574,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6813 u54 54) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1760,(R Z7209 u74 74),Z1760,Z1760⟩,⟨(R u112 Z2477 112),Z7664,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3498⟩,⟨⟨Z1041,(R Z6913 u74 74),Z1041,Z1041⟩,⟨Z1923,(R Z7288 u74 74),Z1923,Z1923⟩,⟨(R u113 Z2726 113),Z7780,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩,⟨⟨⟨Z190,Z5154,Z190,Z190⟩,⟨(R Z1330 u25 25),Z7036,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2146,Z7493,Z2146,Z2146⟩,(R Z3048 u121 121)⟩,⟨⟨Z403,(R Z6733 u77 77),Z403,Z403⟩,⟨(R u96 Z1556 96),Z7135,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R (R Z7600 u54 54) u118 118),Z2327,Z2327⟩,Z3258⟩,⟨⟨(R Z930 u81 81),Z6844,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1814,(R Z7230 u74 74),Z1814,Z1814⟩,⟨(R u113 Z2556 113),Z7683,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩,⟨⟨Z1095,Z6947,Z1095,Z1095⟩,⟨Z1972,(R Z7411 u77 77),Z1972,Z1972⟩,⟨Z2827,Z7801,Z2827,Z2827⟩,Z3850⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5543,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1390 89),(R Z7072 u77 77),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2188 u74 74),Z7511,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3105⟩,⟨⟨(R u75 (R Z560 u73 73) 75),(R Z6756 u74 74),(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1603 96),Z7155,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R (R Z7618 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3326⟩,⟨⟨(R Z985 u81 81),Z6865,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1848,(R Z7256 u74 74),Z1848,Z1848⟩,⟨Z2646,Z7745,Z2646,Z2646⟩,Z3645⟩,⟨⟨Z1160,Z6972,Z1160,Z1160⟩,⟨Z2013,(R Z7430 u77 77),Z2013,Z2013⟩,⟨(R Z2890 u118 118),(R (R Z7818 u54 54) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4628,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,Z7006,Z1195,Z1195⟩,⟨(R u48 Z2050 48),(R Z7460 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2990,Z7841,Z2990,Z2990⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z6225 u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z7093,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R (R Z7560 u54 54) u118 118),Z2236,Z2236⟩,(R Z3154 u121 121)⟩,⟨⟨Z697,Z6794,Z697,Z697⟩,⟨Z1723,(R (R Z7195 u74 74) u77 77),Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z7652,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3434⟩,⟨⟨Z1025,Z6899,Z1025,Z1025⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7276 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2681,Z7767,Z2681,Z2681⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4880,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z7024,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u9 Z2096 9),(R (R (R Z7480 u54 54) u77 77) u118 118),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3012⟩,⟨⟨Z377,(R Z6714 u74 74),Z377,Z377⟩,⟨(R u89 Z1503 89),(R (R Z7113 u54 54) u118 118),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2285 112),Z7588,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3224⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6820,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,(R Z7214 u74 74),Z1765,Z1765⟩,⟨(R u49 Z2499 49),(R (R Z7668 u54 54) u118 118),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3505⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6932 u77 77),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1931,(R Z7292 u74 74),Z1931,Z1931⟩,⟨Z2790,(R (R Z7788 u54 54) u118 118),Z2790,Z2790⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1340 89),(R Z7044 u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2159,Z7498,Z2159,Z2159⟩,Z3054⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6740,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1560 96),(R (R Z7140 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z7606,Z2335,Z2335⟩,Z3262⟩,⟨⟨(R Z934 u81 81),Z6849,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1819,(R Z7234 u74 74),Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z7687,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨Z1122,Z6956,Z1122,Z1122⟩,⟨(R Z1976 u118 118),(R Z7416 u77 77),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2835,Z7805,Z2835,Z2835⟩,Z3859⟩⟩,⟨⟨⟨Z285,Z5565,Z285,Z285⟩,⟨(R u89 Z1397 89),(R Z7076 u77 77),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2212 u11 11),Z7527,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3117⟩,⟨⟨Z565,(R Z6760 u74 74),Z565,Z565⟩,⟨(R u96 Z1607 96),Z7162,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R (R Z7625 u54 54) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3339⟩,⟨⟨Z990,(R (R Z6869 u54 54) u118 118),Z990,Z990⟩,⟨Z1853,(R (R (R Z7260 u54 54) u74 74) u118 118),Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7749 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3663⟩,⟨⟨Z1175,Z6978,Z1175,Z1175⟩,⟨Z2017,(R Z7444 u77 77),Z2017,Z2017⟩,⟨(R u49 Z2898 49),Z7822,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R (R Z7011 u54 54) u118 118),Z1199,Z1199⟩,⟨(R u112 Z2065 112),(R Z7468 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2994 u121 121),(R (R Z7845 u54 54) u118 118),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z333,(R Z6321 u77 77),Z333,Z333⟩,⟨(R u96 Z1450 96),Z7098,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z7564,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3164⟩,⟨⟨(R Z723 u74 74),Z6803,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7199 u74 74) u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z7656,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3465⟩,⟨⟨Z1030,(R Z6904 u74 74),Z1030,Z1030⟩,⟨Z1899,(R Z7280 u74 74),Z1899,Z1899⟩,⟨(R u49 Z2698 49),(R (R Z7771 u54 54) u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3763⟩⟩,⟨⟨⟨Z179,Z5065,Z179,Z179⟩,⟨(R u96 Z1247 96),(R (R Z7028 u54 54) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R Z7484 u77 77),Z2110,Z2110⟩,(R Z3021 u51 51)⟩,⟨⟨Z382,Z6722,Z382,Z382⟩,⟨(R Z1516 u77 77),Z7117,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2303,(R (R Z7592 u54 54) u118 118),Z2303,Z2303⟩,Z3235⟩,⟨⟨Z894,(R (R Z6824 u54 54) u118 118),Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7220 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2509 113),(R (R Z7673 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩,⟨⟨Z1071,(R Z6937 u77 77),Z1071,Z1071⟩,⟨Z1951,(R Z7402 u77 77),Z1951,Z1951⟩,⟨Z2803,Z7793,Z2803,Z2803⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5260,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1359 u74 74),(R (R (R Z7048 u54 54) u74 74) u118 118),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2168,Z7503,Z2168,Z2168⟩,Z3087⟩,⟨⟨(R u9 Z466 9),Z6744,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1575 32),Z7146,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2344 u77 77),Z7610,(R Z2344 u77 77),(R Z2344 u77 77)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6856,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1824,(R Z7248 u74 74),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z7737,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩,⟨⟨Z1133,Z6962,Z1133,Z1133⟩,⟨Z1990,(R Z7420 u77 77),Z1990,Z1990⟩,⟨Z2839,(R (R Z7810 u54 54) u118 118),Z2839,Z2839⟩,Z3869⟩⟩,⟨⟨⟨Z292,Z5785,Z292,Z292⟩,⟨(R u89 Z1401 89),(R Z7080 u77 77),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2223,(R (R Z7534 u54 54) u118 118),Z2223,Z2223⟩,Z3126⟩,⟨⟨(R u75 Z599 75),(R Z6780 u77 77),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1643 96),(R (R Z7166 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z7630,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3359⟩,⟨⟨Z999,(R (R Z6877 u54 54) u118 118),Z999,Z999⟩,⟨Z1858,(R Z7264 u74 74),Z1858,Z1858⟩,⟨Z2668,Z7753,Z2668,Z2668⟩,Z3675⟩,⟨⟨Z1181,Z6992,Z1181,Z1181⟩,⟨Z2021,(R (R (R Z7448 u54 54) u77 77) u118 118),Z2021,Z2021⟩,⟨(R u49 Z2910 49),(R (R Z7826 u54 54) u118 118),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4404,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1188,Z6998,Z1188,Z1188⟩,⟨Z2026,(R Z7453 u77 77),Z2026,Z2026⟩,⟨Z2962,Z7831,Z2962,Z2962⟩⟩,⟨⟨Z298,Z6073,Z298,Z298⟩,⟨(R u75 Z1406 75),Z7086,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2229,Z7544,Z2229,Z2229⟩,Z3141⟩,⟨⟨(R u9 Z624 9),(R Z6787 u77 77),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1652 96),Z7171,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z7645,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3385⟩,⟨⟨Z1017,(R Z6884 u74 74),Z1017,Z1017⟩,⟨Z1867,(R Z7269 u74 74),Z1867,Z1867⟩,⟨Z2674,(R (R Z7759 u54 54) u118 118),Z2674,Z2674⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1215 32),Z7016,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),(R Z7473 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3000,Z7851,Z3000,Z3000⟩⟩,⟨⟨Z348,(R Z6339 u77 77),Z348,Z348⟩,⟨(R u96 Z1458 96),Z7105,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z7570,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u75 Z769 75),Z6810,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1756,(R Z7206 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2472 112),Z7661,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3493⟩,⟨⟨Z1038,(R Z6910 u74 74),Z1038,Z1038⟩,⟨Z1919,(R (R (R Z7285 u54 54) u74 74) u118 118),Z1919,Z1919⟩,⟨(R u113 Z2720 113),(R (R Z7777 u54 54) u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3771⟩⟩,⟨⟨⟨Z187,Z5128,Z187,Z187⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7033,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,Z7489,Z2136,Z2136⟩,Z3044⟩,⟨⟨Z395,Z6728,Z395,Z395⟩,⟨(R u96 Z1547 96),(R (R Z7132 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,Z7597,Z2315,Z2315⟩,Z3254⟩,⟨⟨Z923,Z6841,Z923,Z923⟩,⟨Z1808,(R Z7225 u74 74),Z1808,Z1808⟩,⟨(R u113 Z2550 113),(R (R Z7680 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩,⟨⟨(R Z1091 u81 81),(R Z6943 u77 77),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1963,(R Z7408 u77 77),Z1963,Z1963⟩,⟨(R Z2813 u51 51),(R (R Z7798 u54 54) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3847⟩⟩,⟨⟨⟨Z263,Z5409,Z263,Z263⟩,⟨(R Z1385 u11 11),(R Z7068 u77 77),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2185 u74 74),Z7508,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3101⟩,⟨⟨(R u75 Z557 75),(R Z6752 u74 74),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1600 96),Z7152,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z7615,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3318⟩,⟨⟨Z980,Z6862,Z980,Z980⟩,⟨Z1845,(R Z7253 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7742,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨(R Z1146 u118 118),Z6968,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2007,(R Z7427 u77 77),Z2007,Z2007⟩,⟨Z2876,Z7815,Z2876,Z2876⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4592,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,Z7002,Z1192,Z1192⟩,⟨(R u48 Z2032 48),(R Z7457 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2986,(R (R Z7835 u54 54) u118 118),Z2986,Z2986⟩⟩,⟨⟨Z309,(R (R (R Z6213 u54 54) u74 74) u118 118),Z309,Z309⟩,⟨(R u32 Z1425 32),(R (R Z7090 u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2233 75),Z7554,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3151⟩,⟨⟨(R u9 Z637 9),(R Z6791 u77 77),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7190 u74 74) u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),Z7649,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3397⟩,⟨⟨Z1022,Z6895,Z1022,Z1022⟩,⟨Z1871,(R (R (R Z7273 u54 54) u74 74) u118 118),Z1871,Z1871⟩,⟨Z2678,Z7763,Z2678,Z2678⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1235 96),Z7020,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2090 9),(R Z7477 u77 77),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3006⟩,⟨⟨Z352,(R (R Z6635 u54 54) u118 118),Z352,Z352⟩,⟨(R u89 Z1497 89),Z7110,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2279 112),Z7575,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3211⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6816,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1761,(R (R (R Z7210 u54 54) u74 74) u118 118),Z1761,Z1761⟩,⟨(R u112 Z2478 112),Z7665,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3500⟩,⟨⟨Z1042,(R Z6914 u74 74),Z1042,Z1042⟩,⟨Z1924,(R Z7289 u74 74),Z1924,Z1924⟩,⟨(R Z2731 u118 118),Z7781,(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3794⟩⟩,⟨⟨⟨Z191,Z5158,Z191,Z191⟩,⟨(R u89 Z1335 89),(R (R Z7038 u74 74) u77 77),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2150,Z7494,Z2150,Z2150⟩,(R Z3049 u121 121)⟩,⟨⟨Z404,Z6734,Z404,Z404⟩,⟨(R u96 Z1557 96),Z7136,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,Z7601,Z2329,Z2329⟩,Z3259⟩,⟨⟨(R Z931 u81 81),Z6845,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1815,(R Z7231 u74 74),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z7684,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3579⟩,⟨⟨Z1100,Z6953,Z1100,Z1100⟩,⟨(R Z1973 u118 118),(R Z7413 u77 77),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2830,Z7802,Z2830,Z2830⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5547,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u75 Z1394 75),(R Z7073 u77 77),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2189,Z7524,Z2189,Z2189⟩,Z3106⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6757 u74 74),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1604 96),Z7156,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z7621,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3328⟩,⟨⟨(R Z986 u81 81),Z6866,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1850,(R Z7257 u74 74),Z1850,Z1850⟩,⟨(R (R Z2649 u50 50) u51 51),Z7746,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3649⟩,⟨⟨Z1161,Z6973,Z1161,Z1161⟩,⟨Z2014,(R Z7431 u77 77),Z2014,Z2014⟩,⟨Z2891,Z7819,Z2891,Z2891⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,Z7007,Z1196,Z1196⟩,⟨(R u112 Z2058 112),(R (R (R Z7463 u54 54) u77 77) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,Z7842,Z2991,Z2991⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6227 u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z7094,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z7561,Z2242,Z2242⟩,(R Z3156 u121 121)⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z6796,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7196 u74 74) u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7653,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3436⟩,⟨⟨Z1027,Z6900,Z1027,Z1027⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7277 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),Z7768,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3760⟩⟩,⟨⟨⟨Z173,Z5012,Z173,Z173⟩,⟨(R u96 Z1242 96),Z7025,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2099 9),(R (R (R Z7481 u54 54) u77 77) u118 118),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3015⟩,⟨⟨Z378,(R Z6716 u77 77),Z378,Z378⟩,⟨(R u89 Z1505 89),Z7114,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2286 112),Z7589,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3225⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6821,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,(R Z7215 u74 74),Z1770,Z1770⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7669,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3506⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6933 u77 77),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1937,(R Z7398 u77 77),Z1937,Z1937⟩,⟨Z2795,(R (R Z7789 u54 54) u118 118),Z2795,Z2795⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5208,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1342 89),(R Z7045 u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2164,Z7499,Z2164,Z2164⟩,Z3078⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6741,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1561 96),Z7142,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,(R (R Z7607 u54 54) u118 118),Z2338,Z2338⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z936,(R (R Z6851 u54 54) u118 118),Z936,Z936⟩,⟨Z1820,(R Z7235 u74 74),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z7733,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩,⟨⟨Z1124,Z6957,Z1124,Z1124⟩,⟨Z1977,(R Z7417 u77 77),Z1977,Z1977⟩,⟨Z2836,Z7806,Z2836,Z2836⟩,Z3861⟩⟩,⟨⟨⟨Z286,Z5706,Z286,Z286⟩,⟨(R u89 (R u75 Z1398 75) 89),(R (R (R Z7077 u54 54) u77 77) u118 118),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2217,Z7528,Z2217,Z2217⟩,Z3118⟩,⟨⟨(R Z588 u11 11),(R Z6761 u74 74),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1608 96),(R (R Z7163 u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R (R Z7626 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3351⟩,⟨⟨Z991,Z6873,Z991,Z991⟩,⟨Z1854,(R Z7261 u74 74),Z1854,Z1854⟩,⟨Z2662,Z7750,Z2662,Z2662⟩,Z3665⟩,⟨⟨Z1177,Z6979,Z1177,Z1177⟩,⟨Z2018,(R Z7445 u77 77),Z2018,Z2018⟩,⟨(R u49 Z2901 49),(R (R Z7823 u54 54) u118 118),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4664,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1200,Z7012,Z1200,Z1200⟩,⟨(R u112 Z2067 112),(R (R (R Z7469 u54 54) u77 77) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2995 u121 121),(R (R Z7846 u54 54) u118 118),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z334,(R Z6323 u77 77),Z334,Z334⟩,⟨(R u96 Z1451 96),Z7099,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z7565,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3165⟩,⟨⟨Z724,Z6804,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7200 u74 74) u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z7657,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3467⟩,⟨⟨Z1031,(R Z6905 u74 74),Z1031,Z1031⟩,⟨Z1905,(R Z7281 u74 74),Z1905,Z1905⟩,⟨(R u49 Z2699 49),Z7772,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3764⟩⟩,⟨⟨⟨Z180,Z5078,Z180,Z180⟩,⟨(R u89 Z1281 89),(R (R Z7029 u54 54) u118 118),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2130 u121 121),(R Z7485 u77 77),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R Z3023 u51 51)⟩,⟨⟨Z383,Z6723,Z383,Z383⟩,⟨Z1519,Z7128,Z1519,Z1519⟩,⟨Z2309,Z7593,Z2309,Z2309⟩,Z3236⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6825,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7221 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z7674,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3521⟩,⟨⟨Z1082,(R Z6939 u77 77),Z1082,Z1082⟩,⟨Z1954,(R Z7404 u77 77),Z1954,Z1954⟩,⟨Z2807,Z7794,Z2807,Z2807⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5313,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R Z7049 u74 74),Z1360,Z1360⟩,⟨Z2170,Z7504,Z2170,Z2170⟩,Z3092⟩,⟨⟨(R u9 Z469 9),Z6747,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1577 32),Z7148,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2345 u77 77),Z7611,(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6858 u54 54) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1826,(R Z7249 u74 74),Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z7738,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩,⟨⟨Z1138,Z6963,Z1138,Z1138⟩,⟨Z1993,(R Z7421 u77 77),Z1993,Z1993⟩,⟨Z2840,(R (R Z7811 u54 54) u118 118),Z2840,Z2840⟩,Z3870⟩⟩,⟨⟨⟨Z294,Z5831,Z294,Z294⟩,⟨(R u89 (R u75 Z1402 75) 89),(R Z7081 u77 77),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u75 Z2224 75),Z7540,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3127⟩,⟨⟨(R u75 Z600 75),(R Z6781 u77 77),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1644 96),Z7167,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z7631,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3375⟩,⟨⟨Z1005,Z6880,Z1005,Z1005⟩,⟨Z1860,(R Z7265 u74 74),Z1860,Z1860⟩,⟨Z2669,Z7755,Z2669,Z2669⟩,Z3703⟩,⟨⟨Z1184,Z6994,Z1184,Z1184⟩,⟨Z2022,(R Z7449 u77 77),Z2022,Z2022⟩,⟨Z2946,Z7827,Z2946,Z2946⟩,Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35065 ok35065)
